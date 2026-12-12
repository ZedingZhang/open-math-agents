import OMAReductions.R_oeis_a005528_R1

/-!
# Small-prime correlations for the Størmer density problem

-- Credit: @ZedingZhang

Write q = k²+1, S(k) = {p | q : p prime, p < 2k}. Give p the weight
x(k,p) = v_p(q) log(p) / log(q) and write w(k) for the weight of S(k).
For k > 0 the prime weights sum to one. On a Størmer number we omit
at least half of that mass. On every other positive integer w = 1.
Thus 1-w^r is a uniform approximation to the indicator with error
at most 2^(-r), plus the single endpoint k = 0 in Nat.count.

Expand w^r over ordered r-tuples of prime divisors. Here the diagonal
(all r primes equal) can be discarded without a prime number theorem
in arithmetic progressions, or any hypothesis on its precise moments.
For k ≥ N/L, N ≥ 4L³, every weight is at most 3/4 unless some small
prime occurs to a power ≥ 2N. H1 bounds the exception count by π(2N).
The key is that two solutions below N cannot share this witness prime,
even with different exponents. A separate proof is prepared. Chebyshev
and L = 2^(r-1) now make the diagonal negligible as r grows.

The remaining H2 is a family of fixed-order mixed correlation estimates.
It involves only small prime divisors, no primality test on a large
cofactor and no prime roots in very short intervals. Repeated primes
are allowed unless all indices agree. The model for the full moment is
1 - ∑_{j=1}^r 1/(j 2^j), from the integral of (1-u)^r over 1/2 < u < 1
with measure du/u, plus the smooth mass. The model for the diagonal
is 1/(r 2^r), from integrating u^r du/u over 0 < u < 1/2.
These models motivate H2 only. The reduction proves the implication
with H2 as an explicit open hypothesis, taking N to infinity first.

For the original conjecture see Everest and Harman, arXiv:math/0701234.
-/

namespace OMA.R_oeis_a005528_R1_H1_R1

open OMA.S_oeis_a005528 Finset Filter Classical
open scoped Topology

/-- At most one exceptional index per small prime. -/
def H1 : Prop :=
  let small (k : ℕ) := (k^2+1).primeFactors.filter (fun p => p < 2*k)
  let exceptional (N : ℕ) : Finset ℕ :=
    (range N).filter fun k => ∃ p ∈ small k, 2*N ≤ p^(k^2+1).factorization p
  ∀ N : ℕ, (exceptional N).card ≤ Nat.count Nat.Prime (2*N)

/-- Mixed log correlations at each fixed order, excluding constant tuples. -/
def H2 : Prop :=
  let small (k : ℕ) := (k^2+1).primeFactors.filter (fun p => p < 2*k)
  let weight (k p : ℕ) : ℝ :=
    ((k^2+1).factorization p : ℝ) * Real.log p / Real.log ((k^2+1 : ℕ) : ℝ)
  ∀ r : ℕ, 2 ≤ r →
    Tendsto (fun N : ℕ =>
      (∑ k ∈ range N,
        ∑ f ∈ (Fintype.piFinset fun _ : Fin r => small k) \
            (small k).image (fun p _ => p), ∏ i, weight k (f i)) / (N:ℝ)) atTop
      (𝓝 (1 - (∑ j ∈ range r, (1/2:ℝ)^(j+1) / (j+1)) - (1/2:ℝ)^r / r))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/oeis-a102084.R2.lean#L96-L106 (via LTS Wiki)
theorem log_factors {m : ℕ} (hm : m ≠ 0) :
    (∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log q) = Real.log m := by
  have h : (∏ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q) = m := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm).symm
  calc
    _ = ∑ q ∈ m.primeFactors, Real.log ((q : ℝ) ^ m.factorization q) := by
        simp only [Real.log_pow]
    _ = Real.log (∏ q ∈ m.primeFactors, (q : ℝ) ^ m.factorization q) := by
        refine (Real.log_prod fun q hq => pow_ne_zero _ ?_).symm
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ = _ := congrArg Real.log h

lemma logpos (k : ℕ) (hk : 0 < k) : 0 < Real.log ((k^2+1 : ℕ) : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show (1:ℕ) < k^2+1 by nlinarith)

/-- Constant r-tuples give exactly the one-prime contribution. -/
lemma split_power (s : Finset ℕ) (x : ℕ → ℝ) (r : ℕ) (hr : 0 < r) :
    (∑ p ∈ s, x p)^r =
      (∑ f ∈ (Fintype.piFinset fun _ : Fin r => s) \ s.image (fun p _ => p),
        ∏ i, x (f i)) + ∑ p ∈ s, (x p)^r := by
  let c : ℕ → Fin r → ℕ := fun p _ => p
  have sub : s.image c ⊆ Fintype.piFinset (fun _ : Fin r => s) := by
    intro f hf
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun _ => hp
  have inj : Set.InjOn c ↑s := by
    intro p _ q _ eq
    exact congrFun eq ⟨0,hr⟩
  rw [Finset.sum_pow',← Finset.sum_sdiff sub,Finset.sum_image inj]
  simp [c]

/-- Outside a short initial interval and the prime-power exception set,
each small prime has weight at most three quarters. -/
lemma weight_bound (N L k p : ℕ) (big : 4*L^3 ≤ N) (pos : 0 < k) (late : N ≤ k*L)
    (smallpow : p^(k^2+1).factorization p < 2*N) (pp : 0 < p) :
    ((k^2+1).factorization p : ℝ) * Real.log p / Real.log ((k^2+1 : ℕ) : ℝ) ≤ 3/4 := by
  have nl := Nat.pow_le_pow_left late 3
  have small : (2*N)^2 ≤ k^3 := by
    have hp : 0 < L := Nat.pos_of_ne_zero fun e => by subst L; simp at late; omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < L^3 by positivity)
    calc
      (2*N)^2 * L^3 = N^2*(4*L^3) := by ring
      _ ≤ N^2*N := Nat.mul_le_mul_left _ big
      _ = N^3 := by ring
      _ ≤ (k*L)^3 := nl
      _ = _ := by ring
  have comp : (p^(k^2+1).factorization p)^4 ≤ (k^2+1)^3 := by
    calc
      _ = ((p^(k^2+1).factorization p)^2)^2 := by ring
      _ ≤ (k^3)^2 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left smallpow.le 2).trans small) 2
      _ = (k^2)^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.le_succ _) _
  have q := Real.log_le_log (by positivity : 0 < ((p:ℝ)^(k^2+1).factorization p)^4)
    (show ((p:ℝ)^(k^2+1).factorization p)^4 ≤ (((k^2+1:ℕ):ℝ))^3 by exact_mod_cast comp)
  rw [Real.log_pow,Real.log_pow,Real.log_pow] at q
  norm_num only [Nat.cast_ofNat] at q
  apply (div_le_iff₀ (logpos k pos)).mpr
  linarith

set_option maxHeartbeats 1600000 in
lemma estimates :
  let small (k : ℕ) := (k^2+1).primeFactors.filter (fun p => p < 2*k)
  let weight (k p : ℕ) : ℝ :=
    ((k^2+1).factorization p : ℝ) * Real.log p / Real.log ((k^2+1 : ℕ) : ℝ)
  let moment (k : ℕ) : ℝ := ∑ p ∈ small k, weight k p
  (∀ k p : ℕ, 0 ≤ weight k p) ∧
  (∀ r : ℕ, 0 < r → ∀ N : ℕ, 0 < N →
    |(Nat.count IsTerm N : ℝ) / N - (1 - (∑ k ∈ range N, (moment k)^r) / N)| ≤
      (1/2:ℝ)^r + 1/(N:ℝ)) ∧
  (H1 → ∀ N r : ℕ, 4*(2^r)^3 ≤ N → 0 < N →
    (∑ k ∈ range N, ∑ p ∈ small k, (weight k p)^(r+1)) / (N:ℝ) ≤
      (3/4:ℝ)^r + (1/2:ℝ)^r + 1/(N:ℝ) + (Nat.count Nat.Prime (2*N):ℝ)/N) := by
  intro small weight moment
  let exceptional (N : ℕ) : Finset ℕ :=
    (range N).filter fun k => ∃ p ∈ small k, 2*N ≤ p^(k^2+1).factorization p

  have mass (k : ℕ) (hk : 0 < k) :
      (∑ p ∈ (k^2+1).primeFactors, weight k p) = 1 := by
    unfold weight
    rw [← Finset.sum_div,log_factors (by positivity),div_self (logpos k hk).ne']

  have weight_nonneg (k p : ℕ) : 0 ≤ weight k p :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
      (Real.log_natCast_nonneg _)

  have low_mass (k : ℕ) : 0 ≤ moment k :=
    Finset.sum_nonneg fun p _ => weight_nonneg k p

  /- Omitting even one prime p ≥ 2k omits at least half the logarithmic mass. -/
  have separation (k : ℕ) (h : IsTerm k) : moment k ≤ 1/2 := by
    obtain ⟨hk,p,prime,dv,big⟩ := h
    have hq : k^2+1 ≤ p^2 := by
      have b := Nat.pow_le_pow_left big 2
      nlinarith
    have cmp : Real.log ((k^2+1 : ℕ) : ℝ) ≤ 2 * Real.log p := by
      have h := Real.log_le_log (by positivity : 0 < ((k^2+1 : ℕ) : ℝ))
        (show ((k^2+1 : ℕ) : ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hq)
      simpa only [Real.log_pow,Nat.cast_ofNat] using h
    have val : (1:ℝ) ≤ ((k^2+1).factorization p : ℝ) := by
      exact_mod_cast (show 1 ≤ (k^2+1).factorization p from
        prime.factorization_pos_of_dvd (by positivity) dv)
    have half : 1/2 ≤ weight k p := by
      apply (le_div_iff₀ (logpos k hk)).mpr
      have j := mul_le_mul_of_nonneg_right val (Real.log_natCast_nonneg p)
      linarith
    let P := (k^2+1).primeFactors
    have hp : p ∈ P := Nat.mem_primeFactors.mpr ⟨prime,dv,by positivity⟩
    have hs : p ∈ P.filter (fun u => ¬u < 2*k) := mem_filter.mpr ⟨hp,big.not_gt⟩
    have one := (sum_filter_add_sum_filter_not P (fun u => u < 2*k) (weight k)).trans (mass k hk)
    have low := half.trans (single_le_sum (f := weight k) (fun u _ => weight_nonneg k u) hs)
    change (∑ u ∈ P with u < 2*k, weight k u) ≤ 1/2
    linarith

  have full_mass (k : ℕ) (hk : 0 < k) (h : ¬ IsTerm k) : moment k = 1 := by
    have eq : small k = (k^2+1).primeFactors := by
      apply filter_true_of_mem
      intro p hp
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact lt_of_not_ge fun le => h ⟨hk,p,pr,dv,le⟩
    unfold moment
    rw [eq,mass k hk]

  /- Truncation costs at most 2^(-r) per positive index, plus the single
  endpoint k = 0 in the zero-based counting function. -/
  have estimate (r : ℕ) (hr : 0 < r) (N : ℕ) (hn : 0 < N) :
      |(Nat.count IsTerm N : ℝ) / N - (1 - (∑ k ∈ range N, (moment k)^r) / N)| ≤
        (1/2:ℝ)^r + 1/(N:ℝ) := by
    let b (k : ℕ) : ℝ := if IsTerm k then 1 else 0
    have term (k : ℕ) : |b k - (1 - (moment k)^r)| ≤
        (1/2:ℝ)^r + (if k = 0 then 1 else 0) := by
      by_cases kz : k = 0
      · subst k
        have nil : ¬ IsTerm 0 := fun h => (lt_irrefl _) h.1
        have hm : moment 0 = 0 := by simp [moment,small]
        simp only [b,if_neg nil,hm,zero_pow hr.ne',sub_zero,zero_sub,abs_neg,abs_one,if_true]
        exact le_add_of_nonneg_left (by positivity)
      rw [if_neg kz,add_zero]
      by_cases h : IsTerm k
      · simp only [b,if_pos h,sub_sub_cancel,abs_of_nonneg (pow_nonneg (low_mass k) r)]
        exact pow_le_pow_left₀ (low_mass k) (separation k h) r
      · simp only [b,if_neg h, full_mass k (Nat.pos_of_ne_zero kz) h,one_pow,sub_self,abs_zero]
        positivity
    have bound := (abs_sum_le_sum_abs (fun k => b k - (1 - (moment k)^r)) (range N)).trans
      (sum_le_sum (s := range N) (fun k _ => term k))
    have count : (∑ k ∈ range N, b k) = (Nat.count IsTerm N : ℝ) := by
      rw [Nat.count_eq_card_filter_range]
      exact sum_boole _ _
    have unit : (∑ k ∈ range N, if k = 0 then (1:ℝ) else 0) = 1 := by
      simp [hn]
    rw [sum_sub_distrib,count,sum_sub_distrib,sum_add_distrib,unit] at bound
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at bound
    have hn' : (0:ℝ) < N := by exact_mod_cast hn
    have h := (div_le_div_of_nonneg_right bound hn'.le)
    have e (x : ℝ) : |x| / (N:ℝ) = |x / (N:ℝ)| := by rw [abs_div,abs_of_pos hn']
    rw [e,sub_div,sub_div,div_self hn'.ne',add_div,mul_div_cancel_left₀ _ hn'.ne'] at h
    exact h

  have first_bound (k : ℕ) : moment k ≤ 1 := by
    by_cases h : k = 0
    · subst k
      simp [moment,small]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p _ _ => weight_nonneg k p)).trans_eq (mass k (Nat.pos_of_ne_zero h))

  have diag_point (k r : ℕ) (u : ℝ) (hu : 0 ≤ u)
      (cap : ∀ p ∈ small k, weight k p ≤ u) :
      (∑ p ∈ small k, (weight k p)^(r+1)) ≤ u^r := by
    calc
      _ ≤ ∑ p ∈ small k, u^r * weight k p := by
        refine sum_le_sum fun p hp => ?_
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_nonneg _ _) (cap p hp) r)
          (weight_nonneg k p)
      _ = u^r * moment k := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_of_le_one_right (pow_nonneg hu _) (first_bound k)

  have diagonal (sparse : H1) (N r : ℕ) (hn : 4*(2^r)^3 ≤ N) (pos : 0 < N) :
      (∑ k ∈ range N, ∑ p ∈ small k, (weight k p)^(r+1)) / (N:ℝ) ≤
        (3/4:ℝ)^r + (1/2:ℝ)^r + 1/(N:ℝ) + (Nat.count Nat.Prime (2*N):ℝ)/N := by
    let low : Finset ℕ := range (N/2^r+1)
    have pt (k : ℕ) (hk : k ∈ range N) :
        (∑ p ∈ small k, (weight k p)^(r+1)) ≤
          (3/4:ℝ)^r + (if k ∈ low then 1 else 0) + (if k ∈ exceptional N then 1 else 0) := by
      have one : (∑ p ∈ small k, (weight k p)^(r+1)) ≤ 1 := by
        simpa only [one_pow] using diag_point k r 1 zero_le_one (fun p hp =>
          (single_le_sum (f := weight k) (fun p _ => weight_nonneg k p) hp).trans (first_bound k))
      have nonneg : (0:ℝ) ≤ (3/4:ℝ)^r := by positivity
      by_cases e : k ∈ exceptional N
      · rw [if_pos e]
        split <;> linarith
      rw [if_neg e,add_zero]
      by_cases lo : k ∈ low
      · rw [if_pos lo]
        linarith
      rw [if_neg lo,add_zero]
      apply diag_point _ _ _ (by norm_num)
      intro p hp
      have b : N/2^r < k := by simpa [low] using lo
      have kt : N < k*2^r := lt_of_not_ge fun h =>
        b.not_ge ((Nat.le_div_iff_mul_le (by positivity)).mpr h)
      exact weight_bound N (2^r) k p hn (Nat.zero_lt_of_lt b) kt.le
        (lt_of_not_ge fun g => e (mem_filter.mpr ⟨hk,p,hp,g⟩))
        (Nat.pos_of_mem_primeFactors (mem_filter.mp hp).1)
    have whole := sum_le_sum pt
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_boole,sum_boole] at whole
    have hn' : (0:ℝ) < N := by exact_mod_cast pos
    have lowcard : ((range N).filter fun k => k ∈ low).card ≤ N/2^r+1 := by
      simpa only [low,card_range] using (card_le_card
        (show ((range N).filter fun k => k ∈ low) ⊆ low from fun _ h => (mem_filter.mp h).2))
    have highe : ((range N).filter fun k => k ∈ exceptional N).card ≤ Nat.count Nat.Prime (2*N) :=
      (card_le_card (show ((range N).filter fun k => k ∈ exceptional N) ⊆ exceptional N from
        fun _ h => (mem_filter.mp h).2)).trans (sparse N)
    have lowb : (((range N).filter fun k => k ∈ low).card:ℝ) ≤ (N:ℝ)*(1/2:ℝ)^r+1 := by
      refine (Nat.cast_le.mpr lowcard).trans ?_
      rw [Nat.cast_add,Nat.cast_one,div_pow,one_pow,← div_eq_mul_one_div]
      exact add_le_add_left ((le_div_iff₀ (by positivity)).mpr (by
        exact_mod_cast (Nat.div_mul_le_self N (2^r)))) _
    have upper := whole.trans (add_le_add (add_le_add (le_refl _) lowb) (Nat.cast_le.mpr highe))
    refine (div_le_div_of_nonneg_right upper hn'.le).trans_eq ?_
    rw [add_div,add_div,add_div,mul_div_cancel_left₀ _ hn'.ne',mul_div_cancel_left₀ _ hn'.ne']
    ring

  exact ⟨weight_nonneg, estimate, diagonal⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/proofs/mo-338377.R1.H1.lean#L7-L19 (via LTS Wiki)
private lemma primeCounting_div_tendsto_zero :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => (Real.log 4 + 1) / Real.log x) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) hx.le
  · filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one,
      eventually_gt_atTop (0 : ℝ)] with x hbound hx
    apply (div_le_iff₀ hx).2
    calc
      _ ≤ (Real.log 4 + 1) * x / Real.log x := hbound
      _ = _ := by ring

lemma prime_loss : Tendsto (fun N : ℕ => (Nat.count Nat.Prime (2*N) : ℝ) / N) atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => ((2*N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := fun N : ℕ => N)
      (fun N => by omega) tendsto_id)
  have h := (primeCounting_div_tendsto_zero.comp hi).mul_const 2
  simp only [Function.comp_def,Nat.floor_natCast,zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have b : Nat.count Nat.Prime (2*n) ≤ Nat.primeCounting (2*n) :=
      Nat.count_monotone Nat.Prime (Nat.le_succ _)
    calc
      _ ≤ (Nat.primeCounting (2*n) : ℝ) / n :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr b) (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring

/-- The mixed-moment main terms converge to the smooth-value mass. -/
lemma mixed_limit :
    Tendsto (fun r : ℕ => 1 - (∑ j ∈ range r, (1/2:ℝ)^(j+1) / (j+1)) -
      (1/2:ℝ)^r / r) atTop (𝓝 (1 - Real.log 2)) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := (1/2:ℝ)) (by norm_num)
  rw [show (1:ℝ) - 1/2 = (2:ℝ)⁻¹ by norm_num,Real.log_inv,neg_neg] at h
  have sm : Tendsto (fun r : ℕ => (1/2:ℝ)^r / r) atTop (𝓝 0) := by
    have g := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa only [div_eq_mul_inv,zero_mul] using
      g.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ)) |>.sub h.tendsto_sum_nat).sub sm

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_oeis_a005528_R1.H1 := by
  intro sparse mixed
  let small (k : ℕ) := (k^2+1).primeFactors.filter (fun p => p < 2*k)
  let weight (k p : ℕ) : ℝ :=
    ((k^2+1).factorization p : ℝ) * Real.log p / Real.log ((k^2+1 : ℕ) : ℝ)
  let moment (k : ℕ) : ℝ := ∑ p ∈ small k, weight k p
  obtain ⟨weight_nonneg,estimate,diagonal⟩ := estimates
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have hε : 0 < ε / 10 := by positivity
  have tiny := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have tiny' := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨r,hr,h2,h3,hm⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_add_atTop_iff_nat 1).mpr tiny |>.eventually (gt_mem_nhds hε)).and
      ((tiny'.eventually (gt_mem_nhds hε)).and
        ((Metric.tendsto_nhds.mp ((tendsto_add_atTop_iff_nat 1).mpr mixed_limit)) _ hε)))).exists
  let t := r + 1
  have hlim := mixed t (by unfold t; omega)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (4*(2^r)^3),
    prime_loss.eventually (gt_mem_nhds hε),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε),
    Metric.tendsto_nhds.mp hlim _ hε] with N hn hn' hp hn2 hM
  let d : ℝ := (∑ k ∈ range N, ∑ p ∈ small k, (weight k p)^t) / (N:ℝ)
  let m : ℝ := (∑ k ∈ range N, (moment k)^t) / (N:ℝ)
  have dn : 0 ≤ d := div_nonneg (sum_nonneg fun k _ =>
    sum_nonneg fun p _ => pow_nonneg (weight_nonneg k p) _) (Nat.cast_nonneg _)
  have dp : d ≤ (3/4:ℝ)^r + (1/2:ℝ)^r + 1/(N:ℝ) + (Nat.count Nat.Prime (2*N):ℝ)/N :=
    diagonal sparse N r hn' hn
  have ht : 0 < t := Nat.succ_pos _
  have hm' : |(Nat.count IsTerm N : ℝ) / N - (1 - m)| ≤ (1/2:ℝ)^t + 1/(N:ℝ) :=
    estimate t ht N hn
  have eq : m - d = (∑ k ∈ range N, ∑ f ∈
        (Fintype.piFinset fun _ : Fin t => small k) \ (small k).image (fun p _ => p),
        ∏ i, weight k (f i)) / (N:ℝ) := by
    unfold m d moment
    rw [← sub_div,← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [split_power _ _ _ ht,add_sub_cancel_right]
  rw [← eq] at hM
  rw [Real.dist_eq,abs_lt] at hm hM ⊢
  obtain ⟨e1,e2⟩ := abs_le.mp hm'
  have hr2 : (1/2:ℝ)^r < ε/10 + ε/10 := by
    rw [pow_succ] at h2
    linarith
  change (1/2:ℝ)^t < ε / 10 at h2
  let a := 1 - (∑ j ∈ range t, (1/2:ℝ)^(j+1) / (j+1)) - (1/2:ℝ)^t / t
  change -(ε/10) < a - (1 - Real.log 2) ∧ a - (1 - Real.log 2) < ε/10 at hm
  change -(ε/10) < m - d - a ∧ m - d - a < ε/10 at hM
  obtain ⟨hml,hmr⟩ := hm
  obtain ⟨hMl,hMr⟩ := hM
  constructor <;> linarith

end OMA.R_oeis_a005528_R1_H1_R1
