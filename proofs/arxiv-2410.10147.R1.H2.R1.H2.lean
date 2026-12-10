import OMAReductions.R_arxiv_2410_10147_R1_H2_R1
import Mathlib

/-! Proof of the one-sided noisy-probability criterion for Yu's order-half
conjecture. Credit: @ZedingZhang. The Fourier infrastructure in YuNoiseVariance
is taken from @IvanWest33's merged reduction arxiv-2410.10147.R1 (PR 175417).
The square-root estimate holds on the full half-line above the lower
dictator endpoint and uses just two moments of the noisy probability. -/

/- A perfect matching across the cut of a balanced Boolean function controls
its noisy conditional probability pointwise, uniformly in dimension. -/
namespace YuCutMatching
open Finset OMA.S_arxiv_2410_10147
noncomputable section

def factor (ρ : ℝ) (x y : Bool) : ℝ :=
  if y=x then (1+ρ)/2 else (1-ρ)/2

def K {n : ℕ} (ρ : ℝ) (x y : Cube n) : ℝ := ∏ i, factor ρ (x i) (y i)

lemma total {n : ℕ} (ρ : ℝ) (x : Cube n) : ∑ y, K ρ x y = 1 := by
  unfold K
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => factor ρ (x i) b)]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> simp [factor] <;> ring


end
end YuCutMatching


/- A chord of the square root gives the exact asymmetric stability comparison
whenever the noisy probabilities are in the dictator interval. -/
namespace YuCutAverages
open Finset YuCutMatching OMA.S_arxiv_2410_10147
noncomputable section

lemma scale_card (n : ℕ) :
    (2:ℝ)^(-(n:ℤ)) * (Fintype.card (Cube n):ℝ)=1 := by
  simp [Cube, zpow_neg, zpow_natCast]

lemma sum_noise {n : ℕ} (ρ : ℝ) (f : Cube n → Bool) :
    ∑ x, noise ρ f x = ((univ.filter fun y => f y=true).card : ℝ) := by
  change (∑ x, ∑ y, (if f y then (1:ℝ) else 0)*K ρ x y) = _
  rw [sum_comm, ← sum_boole]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum]
  have symm (x : Cube n) : K ρ x y = K ρ y x := by
    apply prod_congr rfl
    intro i _
    cases x i <;> cases y i <;> simp [factor]
  simp_rw [symm]
  rw [total,mul_one]

lemma coordinate_marginal {n : ℕ} (ρ : ℝ) (x : Cube n) (k : Fin n) (g : Bool → ℝ) :
    ∑ y, g (y k)*K ρ x y = ∑ b : Bool, g b*factor ρ (x k) b := by
  classical
  let F (i : Fin n) (b : Bool) := (if i=k then g b else 1) * factor ρ (x i) b
  have term (y : Cube n) : ∏ i, F i (y i) = g (y k)*K ρ x y := by
    simp only [F,prod_mul_distrib]
    simp [K]
  simp_rw [← term]
  rw [← Fintype.prod_sum F]
  calc
    ∏ i, ∑ b, F i b = ∏ i : Fin n, (if i=k then ∑ b, g b*factor ρ (x k) b else 1) := by
      apply prod_congr rfl
      intro i _
      by_cases h : i=k
      · subst i
        simp [F]
      · simp only [F,if_neg h,one_mul]
        cases x i <;> simp [factor] <;> ring
    _ = _ := by simp

lemma dictator_noise {n : ℕ} (ρ : ℝ) (k : Fin n) (s : Bool) (x : Cube n) :
    noise ρ (fun y => y k == s) x = if x k=s then (1+ρ)/2 else (1-ρ)/2 := by
  change (∑ y, (if y k == s then (1:ℝ) else 0)*K ρ x y) = _
  rw [coordinate_marginal ρ x k (fun b => if b == s then (1:ℝ) else 0)]
  cases x k <;> cases s <;> simp [factor]

private lemma coordinate_avg {n : ℕ} (k : Fin n) (g : Bool → ℝ) :
    (2:ℝ)^(-(n:ℤ)) * ∑ y : Cube n, g (y k) = (g false+g true)/2 := by
  have mass (y : Cube n) : K 0 (fun _ => false) y = (2:ℝ)^(-(n:ℤ)) := by
    simp [K,factor,zpow_neg,zpow_natCast,one_div]
  have h := coordinate_marginal 0 (fun _ => false) k g
  simp_rw [mass] at h
  rw [← sum_mul,mul_comm] at h
  calc
    _ = g true * (2:ℝ)⁻¹ + g false * (2:ℝ)⁻¹ := by simpa [factor] using h
    _ = _ := by ring

theorem dictator_stability {n : ℕ} (ρ : ℝ) (k : Fin n) (s : Bool) :
    stab ρ (fun x => x k == s) = 1 - (Real.sqrt ((1+ρ)/2) + Real.sqrt ((1-ρ)/2)) := by
  unfold stab
  let g := fun b : Bool => Φ (if b=s then (1+ρ)/2 else (1-ρ)/2)
  simp_rw [dictator_noise]
  change _ * ∑ x : Cube n, g (x k) = _
  rw [coordinate_avg]
  cases s <;> simp [g,Φ] <;> ring


end
end YuCutAverages


/- A lower quadratic bound for the square root. The two reference values
are a² and b². Only the lower endpoint constrains the observed values. -/
namespace YuOneSidedMoment
open Finset

theorem remainder (a b t : ℝ) :
    2*b*(a+b)^2*(t-b) - (a+b)^2*(t^2-b^2) + (t^2-b^2)^2 =
    (t-b)^2*(t-a)*(t+a+2*b) := by ring

theorem one_sided_sum {X : Type*} [Fintype X] (t : X → ℝ) (a b : ℝ)
    (ha : 0≤a) (hb : 0<b) (lower : ∀ x, a≤t x)
    (mean : 2*∑ x, (t x)^2 = (Fintype.card X:ℝ)*(a^2+b^2))
    (spread : 2*∑ x, ((t x)^2-b^2)^2 ≤ (Fintype.card X:ℝ)*(a^2-b^2)^2) :
    (Fintype.card X:ℝ)*(a+b) ≤ 2*∑ x, t x := by
  classical
  let D := 2*b*(a+b)^2
  let S := (a+b)^2
  have hD : 0 < D := by dsimp [D]; positivity
  have point (x : X) : D*b + S*((t x)^2-b^2) - ((t x)^2-b^2)^2 ≤ D*(t x) := by
    have h₁ := mul_nonneg (sq_nonneg (t x-b)) (sub_nonneg.mpr (lower x))
    have h₂ := mul_nonneg h₁ (show 0≤t x+a+2*b by linarith [lower x])
    dsimp [D,S]
    linarith [remainder a b (t x)]
  have sum := sum_le_sum (s:=univ) (fun x _ => point x)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at sum
  have m : S*(2*∑ x, (t x)^2) = S*((Fintype.card X:ℝ)*(a^2+b^2)) :=
    congrArg (fun w => S*w) mean
  have identity : D*((Fintype.card X:ℝ)*(a+b)) =
      2*((Fintype.card X:ℝ)*(D*b)) + S*((Fintype.card X:ℝ)*(a^2+b^2) -
      2*(Fintype.card X:ℝ)*b^2) - (Fintype.card X:ℝ)*(a^2-b^2)^2 := by
    dsimp [D,S]
    ring
  apply (mul_le_mul_iff_right₀ hD).mp
  nlinarith only [sum,m,spread,identity]


end YuOneSidedMoment


/- A second-moment estimate for a balanced Boolean function. The Fourier
infrastructure preceding centered_contraction is reproduced from the
merged reduction arxiv-2410.10147.R1 by @IvanWest33, PR 175417.
https://github.com/lefttosolve2/open-math-agents/pull/175417
Only the declarations needed for this estimate are included. -/
namespace YuNoiseVariance
open OMA.S_arxiv_2410_10147
open scoped BigOperators
private noncomputable def avg {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, g x

private lemma two_zpow_neg_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by
  positivity

private lemma two_zpow_neg_mul_card (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) * (Fintype.card (Cube n) : ℝ) = 1 := by
  simp only [Cube, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

private lemma avg_sub {n : ℕ} (g h : Cube n → ℝ) :
    avg (fun x => g x - h x) = avg g - avg h := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Cube n => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
  have h := two_zpow_neg_mul_card n
  rw [mul_comm] at h
  calc (Fintype.card (Cube n) : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * c)
      = ((Fintype.card (Cube n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) * c := by ring
    _ = 1 * c := by rw [h]
    _ = c := one_mul c

private noncomputable def kernel {n : ℕ} (ρ : ℝ) (x y : Cube n) : ℝ :=
  ∏ i : Fin n, if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2

private noncomputable def T {n : ℕ} (ρ : ℝ) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ y : Cube n, g y * kernel ρ x y

private lemma noise_eq_T {n : ℕ} (ρ : ℝ) (f : Cube n → Bool) (x : Cube n) :
    noise ρ f x = T ρ (fun y => if f y then (1 : ℝ) else 0) x := rfl

private lemma sum_kernel_eq_one {n : ℕ} (ρ : ℝ) (x : Cube n) :
    ∑ y : Cube n, kernel ρ x y = 1 := by
  simp only [kernel]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  cases hxi : x i <;> simp <;> ring

private lemma T_sub {n : ℕ} (ρ : ℝ) (g h : Cube n → ℝ) (x : Cube n) :
    T ρ (fun y => g y - h y) x = T ρ g x - T ρ h x := by
  simp only [T, sub_mul, Finset.sum_sub_distrib]

private lemma T_const_mul {n : ℕ} (ρ c : ℝ) (g : Cube n → ℝ) (x : Cube n) :
    T ρ (fun y => c * g y) x = c * T ρ g x := by
  simp only [T, mul_assoc, ← Finset.mul_sum]

private lemma T_const {n : ℕ} (ρ c : ℝ) (x : Cube n) :
    T ρ (fun _ => c) x = c := by
  simp only [T, ← Finset.mul_sum, sum_kernel_eq_one, mul_one]

private lemma T_sum {n : ℕ} {ι : Type*} (s : Finset ι) (ρ : ℝ)
    (F : ι → Cube n → ℝ) (x : Cube n) :
    T ρ (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, T ρ (F a) x := by
  simp only [T, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma balanced_avg_indicator {n : ℕ} {f : Cube n → Bool} (hf : Balanced f) :
    avg (fun x : Cube n => if f x then (1 : ℝ) else 0) = 1 / 2 := by
  unfold avg
  have hsum : (∑ x : Cube n, if f x then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  have hbal : (2 : ℝ) * ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) =
      (2 : ℝ) ^ n := by
    exact_mod_cast hf
  have hcast : ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) =
      (2 : ℝ) ^ n / 2 := by linarith
  rw [hcast, zpow_neg, zpow_natCast]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos]

private def bit (b : Bool) : ℝ := if b then 1 else -1

private lemma bit_mul_bit_self (b : Bool) : bit b * bit b = 1 := by
  cases b <;> norm_num [bit]

private def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, bit (x i)

private noncomputable def fhat {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * chi S x)

private lemma chi_empty {n : ℕ} (x : Cube n) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

private lemma chi_mul {n : ℕ} (S U : Finset (Fin n)) (x : Cube n) :
    chi S x * chi U x = chi (symmDiff S U) x := by
  unfold chi
  have hS : S = (S \ U) ∪ (S ∩ U) := (Finset.sdiff_union_inter S U).symm
  have hU : U = (U \ S) ∪ (S ∩ U) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter U S).symm
  have h1 : Disjoint (S \ U) (S ∩ U) := Finset.disjoint_sdiff_inter S U
  have h2 : Disjoint (U \ S) (S ∩ U) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter U S
  have h3 : Disjoint (S \ U) (U \ S) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hprodS : (∏ i ∈ S, bit (x i)) = (∏ i ∈ S \ U, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i)) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union h1
  have hprodU : (∏ i ∈ U, bit (x i)) = (∏ i ∈ U \ S, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i)) := by
    conv_lhs => rw [hU]
    exact Finset.prod_union h2
  rw [hprodS, hprodU]
  have hsq : (∏ i ∈ S ∩ U, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => bit_mul_bit_self (x i)
  calc ((∏ i ∈ S \ U, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i))) *
        ((∏ i ∈ U \ S, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i)))
      = (∏ i ∈ S \ U, bit (x i)) * (∏ i ∈ U \ S, bit (x i)) *
        ((∏ i ∈ S ∩ U, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i))) := by ring
    _ = (∏ i ∈ S \ U, bit (x i)) * (∏ i ∈ U \ S, bit (x i)) := by rw [hsq, mul_one]
    _ = ∏ i ∈ (S \ U) ∪ (U \ S), bit (x i) := (Finset.prod_union h3).symm
    _ = ∏ i ∈ symmDiff S U, bit (x i) := by rw [Finset.symmDiff_def]

private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) :
    avg (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte]
    have h1 : chi (∅ : Finset (Fin n)) = fun _ => 1 := funext chi_empty
    rw [h1, avg_const]
  · simp only [hS, ↓reduceIte]
    unfold avg
    have hsum : (∑ x : Cube n, chi S x) = 0 := by
      have hrew : ∀ x : Cube n, chi S x = ∏ i : Fin n, (if i ∈ S then bit (x i) else 1) := by
        intro x; unfold chi; rw [Finset.prod_ite_mem, Finset.univ_inter]
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if i ∈ S then bit b else 1)]
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀, bit]
    rw [hsum, mul_zero]

private lemma avg_chi_mul {n : ℕ} (S U : Finset (Fin n)) :
    avg (fun x => chi S x * chi U x) = if S = U then 1 else 0 := by
  have h1 : (fun x : Cube n => chi S x * chi U x) = chi (symmDiff S U) := funext (chi_mul S U)
  rw [h1, avg_chi]
  by_cases h : S = U
  · subst h; simp
  · have hne : symmDiff S U ≠ ∅ := by
      intro heq
      have : symmDiff S U = ⊥ := heq
      exact h (symmDiff_eq_bot.mp this)
    simp [h, hne]

private lemma sum_chi_mul_chi {n : ℕ} (x y : Cube n) :
    (∑ S : Finset (Fin n), chi S y * chi S x) = if y = x then (2 : ℝ) ^ n else 0 := by
  have hprod : ∀ S : Finset (Fin n), chi S y * chi S x =
      ∏ i ∈ S, (bit (y i) * bit (x i)) := fun S => by
    unfold chi; rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hpow : (∑ S : Finset (Fin n), ∏ i ∈ S, (bit (y i) * bit (x i))) =
      ∏ i : Fin n, (bit (y i) * bit (x i) + 1) := by
    rw [Finset.prod_add_one (f := fun i : Fin n => bit (y i) * bit (x i))]
    rfl
  rw [hpow]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin n, bit (y i) * bit (y i) + (1 : ℝ) = 2 := fun i => by
      rw [bit_mul_bit_self]; norm_num
    simp_rw [hterm]
    simp
  · simp only [hyx, ↓reduceIte]
    have hne : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hyx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hyi : y i₀ <;> cases hxi : x i₀ <;> simp_all [bit]

private lemma fourier_expansion {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    g x = ∑ S : Finset (Fin n), fhat g S * chi S x := by
  unfold fhat avg
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ y : Cube n,
      (∑ S : Finset (Fin n), g y * chi S y * chi S x) =
      g y * (if y = x then (2 : ℝ) ^ n else 0) := fun y => by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_chi_mul_chi]
  simp_rw [h1]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [zpow_neg, zpow_natCast]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos]

private lemma fhat_linear_comb {n : ℕ} (c : Finset (Fin n) → ℝ) (U : Finset (Fin n)) :
    fhat (fun x => ∑ S : Finset (Fin n), c S * chi S x) U = c U := by
  unfold fhat
  have h1 : (fun x : Cube n => (∑ S : Finset (Fin n), c S * chi S x) * chi U x) =
      fun x => ∑ S : Finset (Fin n), c S * (chi S x * chi U x) := by
    ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by ring
  rw [h1]
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]
  have h2 : ∀ S : Finset (Fin n),
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, c S * (chi S x * chi U x) =
      c S * (if S = U then 1 else 0) := fun S => by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
    exact congrArg (c S * ·) (avg_chi_mul S U)
  simp_rw [h2]
  simp

private lemma avg_mul_eq_sum_fhat {n : ℕ} (g h : Cube n → ℝ) :
    avg (fun x => g x * h x) = ∑ S : Finset (Fin n), fhat g S * fhat h S := by
  have hrew : (fun x : Cube n => g x * h x) =
      fun x => ∑ S : Finset (Fin n), fhat g S * (h x * chi S x) := by
    ext x
    conv_lhs => rw [fourier_expansion g x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hrew]
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
  rfl

private lemma parseval {n : ℕ} (g : Cube n → ℝ) :
    avg (fun x => (g x) ^ 2) = ∑ S : Finset (Fin n), (fhat g S) ^ 2 := by
  have h := avg_mul_eq_sum_fhat g g
  simp_rw [sq] at h ⊢
  exact h

private lemma T_chi {n : ℕ} (ρ : ℝ) (S : Finset (Fin n)) (x : Cube n) :
    T ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold T chi kernel
  have hrew : ∀ y : Cube n,
      (∏ i ∈ S, bit (y i)) * (∏ i : Fin n, if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2) =
      ∏ i : Fin n, (if i ∈ S then bit (y i) else 1) *
        (if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2) := fun y => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if i ∈ S then bit b else 1) * (if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2))]
  have hfac : ∀ i : Fin n,
      (∑ b : Bool, (if i ∈ S then bit b else 1) *
        (if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2)) =
      if i ∈ S then ρ * bit (x i) else 1 := fun i => by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Fintype.sum_bool]
      cases hxi : x i <;> simp [bit] <;> ring
    · simp only [hi, ↓reduceIte, one_mul, Fintype.sum_bool]
      cases hxi : x i <;> simp <;> ring
  simp_rw [hfac]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const]

private lemma T_fourier {n : ℕ} (ρ : ℝ) (g : Cube n → ℝ) (x : Cube n) :
    T ρ g x = ∑ S : Finset (Fin n), ρ ^ S.card * fhat g S * chi S x := by
  have h1 : g = fun y => ∑ S : Finset (Fin n), fhat g S * chi S y :=
    funext (fourier_expansion g)
  conv_lhs => rw [h1]
  rw [T_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [T_const_mul, T_chi]
  ring

private lemma fhat_T {n : ℕ} (ρ : ℝ) (g : Cube n → ℝ) (S : Finset (Fin n)) :
    fhat (T ρ g) S = ρ ^ S.card * fhat g S := by
  have h1 : T ρ g = fun x => ∑ U : Finset (Fin n), (ρ ^ U.card * fhat g U) * chi U x :=
    funext (T_fourier ρ g)
  rw [h1, fhat_linear_comb]

private theorem centered_contraction {n : ℕ} {ρ : ℝ} (lo : 0≤ρ) (hi : ρ≤1)
    (g : Cube n → ℝ) (center : avg g=0) :
    avg (fun x => (T ρ g x)^2) ≤ ρ^2*avg (fun x => (g x)^2) := by
  rw [parseval,parseval,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  rw [fhat_T,mul_pow]
  by_cases empty : S=∅
  · subst S
    have h0 : fhat g ∅=0 := by simpa [fhat,chi_empty] using center
    simp [h0]
  · have hc : 1≤S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    have loss : ρ^S.card ≤ ρ := by
      simpa only [pow_one] using pow_le_pow_of_le_one lo hi hc
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg lo _) loss 2) (sq_nonneg _)

theorem variance {n : ℕ} {ρ : ℝ} (lo : 0≤ρ) (hi : ρ≤1)
    (f : Cube n → Bool) (hf : Balanced f) :
    ∑ x, (noise ρ f x-1/2)^2 ≤ (Fintype.card (Cube n):ℝ)*ρ^2/4 := by
  let g := fun x : Cube n => (if f x then (1:ℝ) else 0)-1/2
  have center : avg g=0 := by
    dsimp only [g]
    rw [avg_sub,balanced_avg_indicator hf,avg_const]
    ring
  have sq : (fun x => (g x)^2) = fun _ : Cube n => (1/4 : ℝ) := by
    ext x
    cases h : f x <;> norm_num [g,h]
  have noisy (x : Cube n) : T ρ g x=noise ρ f x-1/2 := by
    dsimp only [g]
    rw [T_sub,T_const,noise_eq_T]
  have power := centered_contraction lo hi g center
  simp_rw [noisy] at power
  rw [sq,avg_const] at power
  unfold avg at power
  apply (mul_le_mul_iff_right₀ (two_zpow_neg_pos n)).mp
  have norm := two_zpow_neg_mul_card n
  have eq : (2:ℝ)^(-(n:ℤ))*((Fintype.card (Cube n):ℝ)*ρ^2/4)=ρ^2*(1/4) := by
    calc _ = ((2:ℝ)^(-(n:ℤ))*(Fintype.card (Cube n):ℝ))*ρ^2/4 := by ring
         _ = _ := by rw [norm]; ring
  rw [eq]
  exact power

end YuNoiseVariance


/- The asymmetric square-root stability bound whenever no noisy
conditional probability falls below the lower dictator endpoint. -/
namespace YuFloor
open Finset OMA.S_arxiv_2410_10147 YuCutAverages

theorem floor_dictator {n : ℕ} {ρ : ℝ} (lo : 0≤ρ) (hi : ρ≤1) (f : Cube n → Bool)
    (balanced : OMA.S_arxiv_2410_10147.Balanced f) (floor : ∀ x, (1-ρ)/2≤noise ρ f x)
    (k : Fin n) (s : Bool) : stab ρ f ≤ stab ρ (fun x => x k == s) := by
  classical
  let u := noise ρ f
  let L := (1-ρ)/2
  let H := (1+ρ)/2
  let N : ℝ := Fintype.card (Cube n)
  have hL : 0≤L := by dsimp [L]; linarith
  have hH : 0<H := by dsimp [H]; linarith
  have hu (x : Cube n) : 0≤u x := hL.trans (floor x)
  have mass : 2*∑ x, u x=N := by
    dsimp only [u,N]
    rw [sum_noise]
    have c : 2*(univ.filter fun x => f x=true).card = Fintype.card (Cube n) := by
      simpa [OMA.S_arxiv_2410_10147.Balanced,Cube] using balanced
    exact_mod_cast c
  have centered : ∑ x, (u x-1/2)=0 := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    dsimp only [N] at mass
    linarith
  have expand : ∑ x, (u x-H)^2 = ∑ x, (u x-1/2)^2 + N*(ρ^2/4) := by
    have point (x : Cube n) : (u x-H)^2=(u x-1/2)^2-ρ*(u x-1/2)+ρ^2/4 := by
      dsimp [H]
      ring
    simp_rw [point]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,centered,mul_zero,sub_zero]
    simp [N]
  have var := YuNoiseVariance.variance lo hi f balanced
  change ∑ x, (u x-1/2)^2 ≤ N*ρ^2/4 at var
  have spread : 2*∑ x, (u x-H)^2 ≤ N*(L-H)^2 := by
    rw [expand]
    dsimp [L,H]
    nlinarith only [var]
  let a := Real.sqrt L
  let b := Real.sqrt H
  have a2 : a^2=L := Real.sq_sqrt hL
  have b2 : b^2=H := Real.sq_sqrt hH.le
  have u2 (x : Cube n) : (Real.sqrt (u x))^2=u x := Real.sq_sqrt (hu x)
  have mean' : 2*∑ x, (Real.sqrt (u x))^2=N*(a^2+b^2) := by
    simp_rw [u2]
    rw [a2,b2,mass]
    dsimp [L,H]
    ring
  have spread' : 2*∑ x, ((Real.sqrt (u x))^2-b^2)^2 ≤ N*(a^2-b^2)^2 := by
    simpa only [u2,b2,a2] using spread
  have lower := YuOneSidedMoment.one_sided_sum (fun x => Real.sqrt (u x)) a b
    (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hH) (fun x => Real.sqrt_le_sqrt (floor x)) mean' spread'
  change N*(a+b) ≤ 2*∑ x, Real.sqrt (u x) at lower
  have terms : 2*∑ x, u x - 2*∑ x, Real.sqrt (u x) ≤ N*(1-(b+a)) := by
    nlinarith only [lower,mass]
  rw [dictator_stability]
  unfold stab
  simp only [Φ,sum_sub_distrib,← mul_sum]
  exact (mul_le_mul_of_nonneg_left terms (show 0≤(2:ℝ)^(-(n:ℤ)) by positivity)).trans_eq
    (by change (2:ℝ)^(-(n:ℤ))*(N*(1-(b+a)))=1-(b+a)
        rw [← mul_assoc,scale_card,one_mul])

end YuFloor

theorem OMA.solution : OMA.R_arxiv_2410_10147_R1_H2_R1.H2 := by
  intro n ρ _hpos hlo hhi f balanced lower k s
  exact YuFloor.floor_dictator (by linarith) hhi.le f balanced lower k s
