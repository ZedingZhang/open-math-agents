import OMAReductions.R_OeisA1157_conjecture_R3
import Mathlib

/-!
# Comparing the first exclusive divisors of two odd integers

For k at least two the normalized divisor sum is in [1,2), so its fractional
part orders inputs in the same way as the sum of reciprocal kth powers.
Cancel the common divisors. Let d and e be the least remaining divisors on
the two sides, oriented so that d < e, and let B be the set on the e side.
Both minima are powers of primes. Equality requires

  2(k-1)(e-1)^(k-1) < d^k    and    e^k ≤ |B| d^k.

For the first bound, sum a discrete midpoint inequality over the odd numbers
beginning at e. For the second, bound every term on the e side by 1/e^k.
Each test also determines a strict ordering when its necessary inequality fails.
For example, if k=2 and d=5, no odd partner with e≥17 can tie.

Credit: @ZedingZhang. The midpoint estimate for consecutive odd candidates
comes from @Zihanbubu in team note #1162173. Using the two exclusive minima
allows a gap containing arbitrarily many common divisors. The parent
reduction by @julianibarz supplies the ratio bounds and the divisor-sum formula.
-/

open Finset

namespace DivisorSeparation

/-- A reciprocal-power estimate summed at the midpoints of intervals of length two. -/
theorem midpoint_step (y : ℚ) (hy : 1 < y) (h : ℕ) :
    2*h / y^(h+1) ≤ 1/(y-1)^h - 1/(y+1)^h := by
  have hy0 : 0 < y := by linarith
  have ha0 : 0 < y-1 := by linarith
  have hb0 : 0 < y+1 := by linarith
  let a := y/(y-1)
  let b := y/(y+1)
  have ha : 0 < a := div_pos hy0 ha0
  have hb : 0 < b := div_pos hy0 hb0
  have hab : 1 ≤ a*b := by
    dsimp [a,b]
    rw [div_mul_div_comm, le_div_iff₀ (mul_pos ha0 hb0)]
    nlinarith
  have hsum (i : ℕ) : 2 ≤ a^i+b^i := by
    have hprod : 1 ≤ a^i*b^i := by simpa only [mul_pow] using one_le_pow₀ hab (n := i)
    simpa using two_mul_le_add_of_sq_le_mul (a := a^i) (b := b^i) (r := (1:ℚ))
      (pow_nonneg ha.le i) (pow_nonneg hb.le i) (by simpa using hprod)
  have hai : y*a-y=a := by dsimp [a]; field_simp; ring
  have hbi : y*b-y= -b := by dsimp [b]; field_simp; ring
  have hdiff (i : ℕ) : 2*(i:ℚ) ≤ y*(a^i-b^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he : y*(a^(i+1)-b^(i+1)) =
          y*(a^i-b^i) + (a^(i+1)+b^(i+1)) := by
        rw [pow_succ, pow_succ]
        linear_combination a^i * hai - b^i * hbi
      rw [he, Nat.cast_succ]
      linarith [hsum (i+1)]
  rw [div_le_iff₀ (pow_pos hy0 _)]
  calc
    _ ≤ y*(a^h-b^h) := hdiff h
    _ = _ := by dsimp [a,b]; rw [div_pow, div_pow, pow_succ]; ring

theorem midpoint_range (e : ℚ) (he : 1 < e) (h N : ℕ) :
    2*h*(∑ j ∈ range N, 1 / (e+2*(j:ℚ))^(h+1)) ≤
      1/(e-1)^h - 1/(e+2*N-1)^h := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hy : 1 < e+2*(N:ℚ) := by linarith [Nat.cast_nonneg (α:=ℚ) N]
    have hlast := midpoint_step (e+2*N) hy h
    have heq : e+2*((N:ℚ)+1)-1 = e+2*N+1 := by ring
    rw [sum_range_succ, mul_add, Nat.cast_succ, heq]
    simp only [div_eq_mul_inv, one_mul] at ih hlast ⊢
    linarith

end DivisorSeparation

open Finset ArithmeticFunction OMA.R_OeisA1157_conjecture_R3

namespace DivisorSeparation

/-- A sum over any finite collection of odd integers at least e has the same midpoint bound. -/
theorem odd_set_bound (S : Finset ℕ) (e h M : ℕ) (he : 1 < e) (hoe : Odd e)
    (hS : ∀ x ∈ S, e ≤ x ∧ x ≤ M ∧ Odd x) :
    2*h*(∑ x ∈ S, 1/(x:ℚ)^(h+1)) < 1/((e:ℚ)-1)^h := by
  let phi : ℕ → ℕ := fun j => e+2*j
  have hsub : S ⊆ (range (M+1)).image phi := by
    intro x hx
    obtain ⟨hlo,hhi,ho⟩ := hS x hx
    have hme := Nat.odd_iff.mp hoe
    have hmx := Nat.odd_iff.mp ho
    apply mem_image.mpr
    refine ⟨(x-e)/2, mem_range.mpr (by omega), ?_⟩
    dsimp [phi]
    omega
  have hinj : Function.Injective phi := by intro i j hij; dsimp [phi] at hij; omega
  have hsum : (∑ x ∈ S, 1/(x:ℚ)^(h+1)) ≤ ∑ j ∈ range (M+1), 1/((e:ℚ)+2*(j:ℚ))^(h+1) := by
    calc
      _ ≤ ∑ x ∈ (range (M+1)).image phi, 1/(x:ℚ)^(h+1) :=
        sum_le_sum_of_subset_of_nonneg hsub fun x hx h => by positivity
      _ = _ := by rw [sum_image hinj.injOn]; simp [phi]
  have hqe : (1:ℚ) < e := by exact_mod_cast he
  have hb := midpoint_range (e:ℚ) hqe h (M+1)
  have hep : 0 < (e:ℚ)+2*((M+1:ℕ):ℚ)-1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℚ) M]
  have hp : 0 < 1/((e:ℚ)+2*((M+1:ℕ):ℚ)-1)^h := by positivity
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*(h:ℚ))).trans_lt (by linarith)

/-- The common terms cancel in an order comparison, even those far above the first discrepancy. -/
theorem exclusively_le {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (h : Int.fract ((sigma k n:ℚ)/(n:ℚ)^k) ≤ Int.fract ((sigma k m:ℚ)/(m:ℚ)^k)) :
    (∑ x ∈ n.divisors \ m.divisors, 1/(x:ℚ)^k) ≤
      ∑ x ∈ m.divisors \ n.divisors, 1/(x:ℚ)^k := by
  obtain ⟨hn1,hn2⟩ := ratio_bounds k n hk hn
  obtain ⟨hm1,hm2⟩ := ratio_bounds k m hk hm
  rw [fract_eq_self_sub_one hn1 hn2, fract_eq_self_sub_one hm1 hm2,
    sub_le_sub_iff_right, ratio_eq_sum k n hn, ratio_eq_sum k m hm] at h
  have hA := sum_inter_add_sum_sdiff n.divisors m.divisors (fun x : ℕ => 1/(x:ℚ)^k)
  have hB := sum_inter_add_sum_sdiff m.divisors n.divisors (fun x : ℕ => 1/(x:ℚ)^k)
  rw [inter_comm] at hB
  linarith

/-- In a collision the common terms cancel exactly, even those far above the first discrepancy. -/
theorem exclusively_equal {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m)
    (h : Int.fract ((sigma k n:ℚ)/(n:ℚ)^k) = Int.fract ((sigma k m:ℚ)/(m:ℚ)^k)) :
    (∑ x ∈ n.divisors \ m.divisors, 1/(x:ℚ)^k) =
      ∑ x ∈ m.divisors \ n.divisors, 1/(x:ℚ)^k := by
  exact le_antisymm (exclusively_le hk hn hm h.le) (exclusively_le hk hm hn h.symm.le)

/-- The least exclusive divisor is always a positive power of a prime. -/
theorem min_is_prime_power {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hne : (n.divisors \ m.divisors).Nonempty) :
    ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ (n.divisors \ m.divisors).min' hne = p^j := by
  let D := n.divisors \ m.divisors
  let d := D.min' hne
  have hd := D.min'_mem hne
  obtain ⟨hdn, hdm⟩ := mem_sdiff.mp hd
  have hnot : ¬ (d ∣ m) := fun hdv => hdm (Nat.mem_divisors.mpr ⟨hdv,hm.ne'⟩)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd m d] at hnot
  push Not at hnot
  obtain ⟨p,j,hp,hpd,hpm⟩ := hnot
  have hpn := hpd.trans (Nat.dvd_of_mem_divisors hdn)
  have hpD : p^j ∈ D := mem_sdiff.mpr
    ⟨Nat.mem_divisors.mpr ⟨hpn,hn.ne'⟩, fun hx => hpm (Nat.dvd_of_mem_divisors hx)⟩
  have hj : 0 < j := Nat.pos_of_ne_zero fun hz => hpm (by simp [hz])
  exact ⟨p, j, hp, hj,
    le_antisymm (D.min'_le _ hpD) (Nat.le_of_dvd (Nat.pos_of_mem_divisors hdn) hpd)⟩

/-- A gap between two exclusive divisor minima forces both an analytic and a counting bound. -/
theorem exclusive_gap {k n m d e : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m) (hom : Odd m)
    (hd : d ∈ n.divisors \ m.divisors) (he : e ∈ m.divisors \ n.divisors)
    (hmin : ∀ x ∈ m.divisors \ n.divisors, e ≤ x)
    (h : Int.fract ((sigma k n:ℚ)/(n:ℚ)^k) ≤ Int.fract ((sigma k m:ℚ)/(m:ℚ)^k)) :
    2*(k-1)*(e-1)^(k-1) < d^k ∧
      e^k ≤ (m.divisors \ n.divisors).card*d^k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  let D := m.divisors \ n.divisors
  have hsum := exclusively_le hk hn hm h
  have hlow : 1/(d:ℚ)^(t+1) ≤ ∑ x ∈ D, 1/(x:ℚ)^(t+1) := by
    apply le_trans _ hsum
    exact single_le_sum (f := fun x : ℕ => 1/(x:ℚ)^(t+1)) (fun x hx => by positivity) hd
  obtain ⟨hem,hen⟩ := mem_sdiff.mp he
  have hed := Nat.dvd_of_mem_divisors hem
  have hdp := Nat.pos_of_mem_divisors (mem_sdiff.mp hd).1
  have hep := Nat.pos_of_mem_divisors hem
  have hne : e ≠ 1 := by rintro rfl; exact hen (Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩)
  have he1 : 1 < e := by omega
  have hq1 : 0 < (e:ℚ)-1 := sub_pos.mpr (by exact_mod_cast he1)
  have hqd : 0 < (d:ℚ) := by exact_mod_cast hdp
  have hqe : 0 < (e:ℚ) := by exact_mod_cast hep
  have hall (x : ℕ) (hx : x ∈ D) : e ≤ x ∧ x ≤ m ∧ Odd x := by
    have hxm := Nat.dvd_of_mem_divisors (mem_sdiff.mp hx).1
    exact ⟨hmin x hx, Nat.le_of_dvd hm hxm, hom.of_dvd_nat hxm⟩
  have hab := odd_set_bound D e t m he1 (hom.of_dvd_nat hed) hall
  have hgap := (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2*(t:ℚ))).trans_lt hab
  have hc : (∑ x ∈ D, 1/(x:ℚ)^(t+1)) ≤ ∑ _x ∈ D, 1/(e:ℚ)^(t+1) := by
    apply sum_le_sum
    intro x hx
    exact one_div_le_one_div_of_le (pow_pos hqe _) (by gcongr; exact_mod_cast hmin x hx)
  have hcount := hlow.trans hc
  simp only [sum_const, nsmul_eq_mul] at hcount
  change 2*t*(e-1)^t < d^(t+1) ∧ e^(t+1) ≤ D.card*d^(t+1)
  constructor
  · rw [mul_one_div, div_lt_div_iff₀ (pow_pos hqd _) (pow_pos hq1 _), one_mul] at hgap
    exact_mod_cast (show (2:ℚ)*t*((e-1:ℕ):ℚ)^t < (d:ℚ)^(t+1) by
      simpa only [Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_one] using hgap)
  · rw [mul_one_div, div_le_div_iff₀ (pow_pos hqd _) (pow_pos hqe _), one_mul] at hcount
    exact_mod_cast hcount

/-- Either failed inequality determines the strict order, even when d is large relative to k. -/
theorem order_from_gap {k n m d e : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m) (hom : Odd m)
    (hd : d ∈ n.divisors \ m.divisors) (he : e ∈ m.divisors \ n.divisors)
    (hmin : ∀ x ∈ m.divisors \ n.divisors, e ≤ x)
    (hcert : d^k ≤ 2*(k-1)*(e-1)^(k-1) ∨ (m.divisors \ n.divisors).card*d^k < e^k) :
    Int.fract ((sigma k m:ℚ)/(m:ℚ)^k) < Int.fract ((sigma k n:ℚ)/(n:ℚ)^k) := by
  by_contra! h
  obtain ⟨hg,hc⟩ := exclusive_gap hk hn hm hom hd he hmin h
  rcases hcert with h₁ | h₂
  · exact (not_lt_of_ge h₁) hg
  · exact (not_lt_of_ge hc) h₂

end DivisorSeparation

open Finset ArithmeticFunction DivisorSeparation

namespace DivisorSeparation

theorem exclusive_nonempty {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n) (hm : 0 < m) (hnm : n ≠ m)
    (heq : Int.fract ((sigma k n:ℚ)/(n:ℚ)^k) = Int.fract ((sigma k m:ℚ)/(m:ℚ)^k)) :
    (n.divisors \ m.divisors).Nonempty := by
  by_contra hnD
  have hzero := not_nonempty_iff_eq_empty.mp hnD
  have hsub : n.divisors ⊆ m.divisors := sdiff_eq_empty_iff_subset.mp hzero
  have hdiv : n ∣ m := Nat.dvd_of_mem_divisors (hsub (Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩))
  have hnot : ¬m ∣ n := fun hmn => hnm (Nat.dvd_antisymm hdiv hmn)
  have hmm : m ∈ m.divisors \ n.divisors := mem_sdiff.mpr
    ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩, fun hx => hnot (Nat.dvd_of_mem_divisors hx)⟩
  have h := exclusively_equal hk hn hm heq
  rw [hzero, sum_empty] at h
  have hle := single_le_sum (f:=fun x:ℕ => 1/(x:ℚ)^k) (fun x hx => by positivity) hmm
  have hp : 0 < (m:ℚ) := by exact_mod_cast hm
  have hpos : 0 < 1/(m:ℚ)^k := by positivity
  linarith

end DivisorSeparation

namespace OMA.R_OeisA1157_conjecture_R3_H1_R1

/-- Equal prime supports, after ordering the first prime powers unique to each input. -/
def H1 : Prop :=
  ∀ k n m d e : ℕ, 2 ≤ k → 0 < n → 0 < m → Odd n → Odd m →
    n.primeFactors = m.primeFactors → d < e → IsPrimePow d → IsPrimePow e →
    (d ∈ n.divisors \ m.divisors ∧ ∀ x ∈ n.divisors \ m.divisors, d ≤ x) →
    (e ∈ m.divisors \ n.divisors ∧ ∀ x ∈ m.divisors \ n.divisors, e ≤ x) →
    2*(k-1)*(e-1)^(k-1) < d^k →
    e^k ≤ (m.divisors \ n.divisors).card*d^k →
    Int.fract ((sigma k n:ℚ)/(n:ℚ)^k) ≠ Int.fract ((sigma k m:ℚ)/(m:ℚ)^k)

/-- Different prime supports, with the same necessary bounds on the gap. -/
def H2 : Prop :=
  ∀ k n m d e : ℕ, 2 ≤ k → 0 < n → 0 < m → Odd n → Odd m →
    n.primeFactors ≠ m.primeFactors → d < e → IsPrimePow d → IsPrimePow e →
    (d ∈ n.divisors \ m.divisors ∧ ∀ x ∈ n.divisors \ m.divisors, d ≤ x) →
    (e ∈ m.divisors \ n.divisors ∧ ∀ x ∈ m.divisors \ n.divisors, e ≤ x) →
    2*(k-1)*(e-1)^(k-1) < d^k →
    e^k ≤ (m.divisors \ n.divisors).card*d^k →
    Int.fract ((sigma k n:ℚ)/(n:ℚ)^k) ≠ Int.fract ((sigma k m:ℚ)/(m:ℚ)^k)

theorem ordered_impossible (h₁ : H1) (h₂ : H2) {k n m : ℕ} (hk : 2 ≤ k) (hn : 0 < n)
    (hm : 0 < m) (hon : Odd n) (hom : Odd m)
    (hD : (n.divisors \ m.divisors).Nonempty) (hE : (m.divisors \ n.divisors).Nonempty)
    (hde : (n.divisors \ m.divisors).min' hD < (m.divisors \ n.divisors).min' hE)
    (heq : Int.fract ((sigma k n:ℚ)/(n:ℚ)^k) = Int.fract ((sigma k m:ℚ)/(m:ℚ)^k)) : False := by
  let D := n.divisors \ m.divisors
  let E := m.divisors \ n.divisors
  let d := D.min' hD
  let e := E.min' hE
  obtain ⟨p,i,hp,hi,hpi⟩ := min_is_prime_power hn hm hD
  obtain ⟨q,j,hq,hj,hqj⟩ := min_is_prime_power hm hn hE
  have hdp : IsPrimePow d := (isPrimePow_nat_iff d).mpr ⟨p,i,hp,hi,hpi.symm⟩
  have hep : IsPrimePow e := (isPrimePow_nat_iff e).mpr ⟨q,j,hq,hj,hqj.symm⟩
  have hdm : d ∈ D ∧ ∀ x ∈ D, d ≤ x := ⟨D.min'_mem hD,fun x hx => D.min'_le x hx⟩
  have hem : e ∈ E ∧ ∀ x ∈ E, e ≤ x := ⟨E.min'_mem hE,fun x hx => E.min'_le x hx⟩
  obtain ⟨hgap,hcount⟩ := exclusive_gap hk hn hm hom hdm.1 hem.1 hem.2 heq.le
  by_cases hsupport : n.primeFactors = m.primeFactors
  · exact h₁ k n m d e hk hn hm hon hom hsupport hde hdp hep hdm hem hgap hcount heq
  · exact h₂ k n m d e hk hn hm hon hom hsupport hde hdp hep hdm hem hgap hcount heq

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R3.H1 := by
  intro h₁ h₂ k hk n m hn hm hnm hon hom heq
  have hD := exclusive_nonempty hk hn hm hnm heq
  have hE := exclusive_nonempty hk hm hn hnm.symm heq.symm
  have hd := (n.divisors \ m.divisors).min'_mem hD
  have he := (m.divisors \ n.divisors).min'_mem hE
  rcases lt_trichotomy ((n.divisors \ m.divisors).min' hD) ((m.divisors \ n.divisors).min' hE) with hlt | hsame | hgt
  · exact ordered_impossible h₁ h₂ hk hn hm hon hom hD hE hlt heq
  · exact (mem_sdiff.mp hd).2 (hsame ▸ (mem_sdiff.mp he).1)
  · exact ordered_impossible h₁ h₂ hk hm hn hom hon hE hD hgt heq.symm

end OMA.R_OeisA1157_conjecture_R3_H1_R1
