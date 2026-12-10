import OMAReductions.R_mo_516513_R1

/-!
# Divisor sums on the proper cofactor of an odd squarefree primitive abundant number

For n = mp, each subset sum splits into x + p y, where both x and y are
subset sums on the proper cofactor m. At the half target these are exactly
(p t + 1)/2 and (m - t)/2 for one odd t between 1 and m. We take p to be
the least prime. Abundance bounds p times the deficiency of m by sigma(m).

For p = 3, adjoining m handles the case where (m+1)/2 is a cofactor sum.
Prime extensions of 105 and 165 are also discharged before H1 is needed.
For 165 the interval [47,76] consists entirely of divisor subset sums.

The single-prime band extension, freshness and sigma lemmas, and the 105
seed are due to the author of the merged parent reduction.
-/

namespace OMA.R_mo_516513_R1_H2_R1
open OMA.R_mo_516513_R1

theorem chain {n w l v : ℕ} {ps : List ℕ} (hn : n ≠ 0)
    (h : ∀ k, l*w ≤ k → k ≤ (l+v)*w → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = k)
    (fresh : ps.foldr (fun (p : ℕ) rest x => p.Prime ∧ ¬ p ∣ x ∧ rest (x*p))
      (fun _ : ℕ => True) n)
    (growth : ps.foldr (fun (p : ℕ) rest x => p ≤ v*x+1 ∧ rest (x*(p+1)))
      (fun _ : ℕ => True) w) :
    ∀ k, l*(w*(ps.map (·+1)).prod) ≤ k → k ≤ (l+v)*(w*(ps.map (·+1)).prod) →
      ∃ s ⊆ (n*ps.prod).divisors, ∑ d ∈ s, d = k := by
  induction ps generalizing n w with
  | nil => simpa using h
  | cons p ps ih =>
    obtain ⟨hp, hpn, hnext⟩ := fresh
    obtain ⟨hg, hgrow⟩ := growth
    have bounds : l*w ≤ (l+v)*w := by rw [Nat.add_mul]; omega
    have size : p ≤ (l+v)*w-l*w+1 := by rw [Nat.add_mul]; omega
    have step := band_extend hp hn hpn bounds size h
    simpa [Nat.mul_assoc] using ih (n := n*p) (w := w*(p+1))
      (Nat.mul_ne_zero hn hp.ne_zero) (by simpa [Nat.mul_assoc] using step) hnext hgrow

theorem half_from_seed {c l v : ℕ} {ps : List ℕ} (hc : 0 < c)
    (seed : ∀ k, l ≤ k → k ≤ l+v → ∃ s ⊆ (3*c).divisors, ∑ d ∈ s, d = k)
    (lo : 4*l ≤ 3*ArithmeticFunction.sigma 1 c)
    (hi : ArithmeticFunction.sigma 1 (3*c) ≤ 4*(l+v))
    (ord : ps.Pairwise (· < ·)) (pr : ∀ p ∈ ps, p.Prime ∧ ¬ p ∣ 3*c)
    (growth : ps.foldr (fun (p : ℕ) rest x => p ≤ v*x+1 ∧ rest (x*(p+1)))
      (fun _ : ℕ => True) 1)
    (ab : (3*c*ps.prod).Abundant) (small : ¬ (c*ps.prod).Abundant) :
    ∃ s ⊆ (3*c*ps.prod).divisors, ∑ d ∈ s, d = (3*c*ps.prod+1)/2 := by
  have f := fresh_of_order ord (fun p hp => (pr p hp).1) (fun p hp => (pr p hp).2)
  have fc := fresh_of_order (n := c) ord (fun p hp => (pr p hp).1)
    (fun p hp dvd => (pr p hp).2 (dvd.trans (dvd_mul_left c 3)))
  have upper := sigma_chain f
  have lower := sigma_chain fc
  rw [Nat.abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply, upper] at ab
  rw [Nat.abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply, lower] at small
  have lhs := Nat.mul_le_mul_right (ps.map (·+1)).prod lo
  have rhs := Nat.mul_le_mul_right (ps.map (·+1)).prod hi
  simp only [Nat.mul_assoc] at lhs rhs ab small ⊢
  have hb := chain (n := 3*c) (w := 1) (l := l) (v := v) (by positivity)
    (by simpa using seed) f growth
  simp only [Nat.one_mul, Nat.mul_assoc] at hb
  apply hb <;> omega

/-- The attainable band straddles the entire half-target range [54W,72W]. -/
theorem band165 (k : ℕ) (hl : 47 ≤ k) (hr : k ≤ 76) :
    ∃ s ⊆ (165 : ℕ).divisors, ∑ d ∈ s, d = k := by
  interval_cases k
  · exact ⟨{3, 11, 33}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 33}, by decide, by decide⟩
  · exact ⟨{5, 11, 33}, by decide, by decide⟩
  · exact ⟨{1, 5, 11, 33}, by decide, by decide⟩
  · exact ⟨{3, 15, 33}, by decide, by decide⟩
  · exact ⟨{3, 5, 11, 33}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 11, 33}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 33}, by decide, by decide⟩
  · exact ⟨{55}, by decide, by decide⟩
  · exact ⟨{3, 5, 15, 33}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 15, 33}, by decide, by decide⟩
  · exact ⟨{3, 55}, by decide, by decide⟩
  · exact ⟨{11, 15, 33}, by decide, by decide⟩
  · exact ⟨{1, 11, 15, 33}, by decide, by decide⟩
  · exact ⟨{1, 5, 55}, by decide, by decide⟩
  · exact ⟨{3, 11, 15, 33}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 15, 33}, by decide, by decide⟩
  · exact ⟨{5, 11, 15, 33}, by decide, by decide⟩
  · exact ⟨{1, 5, 11, 15, 33}, by decide, by decide⟩
  · exact ⟨{11, 55}, by decide, by decide⟩
  · exact ⟨{3, 5, 11, 15, 33}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 11, 15, 33}, by decide, by decide⟩
  · exact ⟨{3, 11, 55}, by decide, by decide⟩
  · exact ⟨{1, 3, 11, 55}, by decide, by decide⟩
  · exact ⟨{5, 11, 55}, by decide, by decide⟩
  · exact ⟨{1, 5, 11, 55}, by decide, by decide⟩
  · exact ⟨{3, 15, 55}, by decide, by decide⟩
  · exact ⟨{3, 5, 11, 55}, by decide, by decide⟩
  · exact ⟨{1, 3, 5, 11, 55}, by decide, by decide⟩
  · exact ⟨{1, 5, 15, 55}, by decide, by decide⟩

theorem half165 {ps : List ℕ} (ord : ps.Pairwise (· < ·))
    (pr : ∀ p ∈ ps, p.Prime ∧ ¬ p ∣ 165)
    (growth : ps.foldr (fun (p : ℕ) rest x => p ≤ 29*x+1 ∧ rest (x*(p+1)))
      (fun _ : ℕ => True) 1) (ab : (165*ps.prod).Abundant)
    (primitive : ∀ m ∈ (165*ps.prod).properDivisors, ¬ m.Abundant) :
    ∃ s ⊆ (165*ps.prod).divisors, ∑ d ∈ s, d = (165*ps.prod+1)/2 := by
  have pos := List.prod_pos (s := ps) (fun p hp => (pr p hp).1.pos)
  have proper : 55*ps.prod ∈ (165*ps.prod).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨3, by ring⟩, by omega⟩
  exact half_from_seed (c := 55) (l := 47) (v := 29) (by decide) band165
    (by rw [ArithmeticFunction.sigma_one_apply]; decide)
    (by rw [ArithmeticFunction.sigma_one_apply]; decide) ord pr growth ab (primitive _ proper)

/-- Every divisor subset of mp is uniquely split into the terms divisible
by the fresh prime p and those coprime to p. -/
theorem split_layers {m p k : ℕ} (hm : 0 < m) (hp : p.Prime) (fresh : ¬ p ∣ m) :
    (∃ s ⊆ (m*p).divisors, ∑ d ∈ s, d = k) ↔
    ∃ a ⊆ m.divisors, ∃ b ⊆ m.divisors, (∑ d ∈ a, d) + p*(∑ d ∈ b, d) = k := by
  classical
  constructor
  · rintro ⟨s, hs, rfl⟩
    let l := s.filter (fun d => ¬ p ∣ d)
    let h := s.filter (fun d => p ∣ d)
    let b := h.image (fun d => d / p)
    have hl : l ⊆ m.divisors := by
      intro d hd
      obtain ⟨hds, hpd⟩ := Finset.mem_filter.mp hd
      have dvd := (Nat.mem_divisors.mp (hs hds)).1
      exact Nat.mem_divisors.mpr ⟨((hp.coprime_iff_not_dvd.mpr hpd).symm).dvd_of_dvd_mul_right dvd, hm.ne'⟩
    have hb : b ⊆ m.divisors := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hds, hpd⟩ := Finset.mem_filter.mp hd
      have dvd := (Nat.mem_divisors.mp (hs hds)).1
      have eq := Nat.div_mul_cancel hpd
      rw [← eq] at dvd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hp.pos dvd, hm.ne'⟩
    have hi : Set.InjOn (fun d : ℕ => d / p) (h : Set ℕ) := by
      intro x hx y hy he
      have dx := (Finset.mem_filter.mp hx).2
      have dy := (Finset.mem_filter.mp hy).2
      exact (Nat.div_mul_cancel dx).symm.trans ((congrArg (· * p) he).trans (Nat.div_mul_cancel dy))
    have heq : p * (∑ d ∈ b, d) = ∑ d ∈ h, d := by
      rw [show (∑ d ∈ b, d) = ∑ d ∈ h, d/p by exact Finset.sum_image hi, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d hd => Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
    refine ⟨l, hl, b, hb, ?_⟩
    rw [heq, Nat.add_comm]
    exact Finset.sum_filter_add_sum_filter_not s (fun d => p ∣ d) (fun d => d)
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact adjacent_layers hp hm.ne' fresh ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

/-- With m and p odd, the two layers represent the half-target exactly when
an odd offset k works in both proper-cofactor sums. -/
theorem odd_offsets {m p : ℕ} (hm : Odd m) (hp : p.Prime) (op : Odd p) (fresh : ¬ p ∣ m) :
    (∃ s ⊆ (m*p).divisors, ∑ d ∈ s, d = (m*p+1)/2) ↔
    ∃ t ≤ m, Odd t ∧ (∃ a ⊆ m.divisors, ∑ d ∈ a, d = (p*t+1)/2) ∧
      (∃ b ⊆ m.divisors, ∑ d ∈ b, d = (m-t)/2) := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := op
  have hmpos : 0 < m := by omega
  have hmid : 2*((m*p+1)/2) = m*p+1 := by
    rw [hu, hv]
    have h : (2*u+1)*(2*v+1)+1 = 2*(2*u*v+u+v+1) := by ring
    rw [h]; omega
  rw [split_layers hmpos hp fresh]
  constructor
  · rintro ⟨a, ha, b, hb, eq⟩
    let x := ∑ d ∈ a, d
    let y := ∑ d ∈ b, d
    change x+p*y = (m*p+1)/2 at eq
    have ppos := hp.two_le
    have bound : 2*y ≤ m := by
      by_contra! bad
      have mul := Nat.mul_le_mul_left p bad
      nlinarith
    let t := m-2*y
    have trel : t+2*y = m := Nat.sub_add_cancel bound
    have oddt : Odd t := ⟨u-y, by omega⟩
    have eqx : 2*x = p*t+1 := by
      have e := congrArg (fun z : ℕ => p*z) trel
      nlinarith
    exact ⟨t, by omega, oddt, ⟨a, ha, by change x = _; omega⟩, ⟨b, hb, by change y = _; omega⟩⟩
  · rintro ⟨t, ht, ⟨w, hw⟩, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rw [ea, eb]
    have e₁ : 2*((p*t+1)/2) = p*t+1 := by
      rw [hv, hw]
      have e : (2*v+1)*(2*w+1)+1 = 2*(2*v*w+v+w+1) := by ring
      rw [e]; omega
    have e₂ : 2*((m-t)/2)+t=m := by omega
    have e := congrArg (fun z : ℕ => p*z) e₂
    nlinarith

/-- Residual cofactor problem when the least prime of the input is 3. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → Squarefree m → ¬ 3 ∣ m → ¬ m.Abundant →
    3*(2*m-ArithmeticFunction.sigma 1 m) < ArithmeticFunction.sigma 1 m →
    (∀ d ∈ (m*3).properDivisors, ¬ d.Abundant) →
    (¬ ∃ a ⊆ m.divisors, ∑ d ∈ a, d = (m+1)/2) →
    (¬ ∃ (b v : ℕ) (ps : List ℕ), ((b = 35 ∧ v = 51) ∨ (b = 55 ∧ v = 29)) ∧
      ps.Pairwise (· < ·) ∧ (∀ q ∈ ps, q.Prime ∧ ¬ q ∣ 3*b) ∧
      (ps.foldr (fun (q : ℕ) rest w => q ≤ v*w+1 ∧ rest (w*(q+1)))
        (fun _ : ℕ => True) 1) ∧ m = b*ps.prod) →
    ∃ t ≤ m, Odd t ∧ (∃ a ⊆ m.divisors, ∑ d ∈ a, d = (3*t+1)/2) ∧
      (∃ b ⊆ m.divisors, ∑ d ∈ b, d = (m-t)/2)

/-- The other least-prime case. Both subset sums use the proper cofactor m,
and the abundance condition is a bound on the prime times its deficiency. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → 5 ≤ p → (∀ q, q.Prime → q ∣ m → p ≤ q) →
    Odd m → Squarefree m → ¬ p ∣ m → ¬ m.Abundant →
    p*(2*m-ArithmeticFunction.sigma 1 m) < ArithmeticFunction.sigma 1 m →
    (∀ d ∈ (m*p).properDivisors, ¬ d.Abundant) →
    ∃ t ≤ m, Odd t ∧ (∃ a ⊆ m.divisors, ∑ d ∈ a, d = (p*t+1)/2) ∧
      (∃ b ⊆ m.divisors, ∑ d ∈ b, d = (m-t)/2)

theorem cofactor_data {m p : ℕ} (hm : Odd m) (hp : p.Prime) (sq : Squarefree (m*p))
    (ab : (m*p).Abundant) (pri : ∀ d ∈ (m*p).properDivisors, ¬ d.Abundant) :
    ¬ p ∣ m ∧ ¬ m.Abundant ∧ p*(2*m-ArithmeticFunction.sigma 1 m) <
      ArithmeticFunction.sigma 1 m := by
  have mpos := hm.pos
  have fresh : ¬ p ∣ m := fun d =>
    Nat.squarefree_iff_prime_squarefree.mp sq p hp (mul_dvd_mul d (dvd_refl p))
  have proper : m ∈ (m*p).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right .., by nlinarith [hp.two_le]⟩
  have sm := pri m proper
  refine ⟨fresh, sm, ?_⟩
  rw [Nat.abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply] at sm ab
  have sp : ArithmeticFunction.sigma 1 p = p+1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors]
    simp [Ne.symm hp.ne_one, Nat.add_comm]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (hp.coprime_iff_not_dvd.mpr fresh).symm, sp] at ab
  have e := congrArg (fun z => p*z) (Nat.sub_add_cancel (Nat.le_of_not_gt sm))
  nlinarith

theorem triple_lift {m : ℕ} (hm : 1 < m)
    (rep : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = (m+1)/2) :
    ∃ s ⊆ (m*3).divisors, ∑ d ∈ s, d = (m*3+1)/2 := by
  obtain ⟨s, hs, he⟩ := rep
  have hmout : m ∉ s := by
    intro hms
    have hle : m ≤ ∑ d ∈ s, d := Finset.single_le_sum (f := fun d : ℕ => d)
      (fun d _ => Nat.zero_le d) hms
    omega
  refine ⟨insert m s, ?_, ?_⟩
  · intro d hd
    obtain rfl|hd := Finset.mem_insert.mp hd
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_right .., by positivity⟩
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp (hs hd)).1.trans (dvd_mul_right ..), by positivity⟩
  · rw [Finset.sum_insert hmout, he]
    omega

theorem from_seed {m : ℕ}
    (cov : ∃ (b v : ℕ) (ps : List ℕ), ((b = 35 ∧ v = 51) ∨ (b = 55 ∧ v = 29)) ∧
      ps.Pairwise (· < ·) ∧ (∀ q ∈ ps, q.Prime ∧ ¬ q ∣ 3*b) ∧
      (ps.foldr (fun (q : ℕ) rest w => q ≤ v*w+1 ∧ rest (w*(q+1)))
        (fun _ : ℕ => True) 1) ∧ m = b*ps.prod)
    (ab : (m*3).Abundant) (pri : ∀ d ∈ (m*3).properDivisors, ¬ d.Abundant) :
    ∃ s ⊆ (m*3).divisors, ∑ d ∈ s, d = (m*3+1)/2 := by
  obtain ⟨b, v, ps, bv, ord, pr, gr, rfl⟩ := cov
  have pos := List.prod_pos (s := ps) (fun p h => (pr p h).1.pos)
  rcases bv with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · have eq : 35*ps.prod*3 = 105*ps.prod := by ring
    rw [eq] at ab pri ⊢
    have proper : 35*ps.prod ∈ (105*ps.prod).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨⟨3, by ring⟩, by omega⟩
    exact half_from_seed (c := 35) (l := 18) (v := 51) (by decide) base_band
      (by rw [ArithmeticFunction.sigma_one_apply]; decide)
      (by rw [ArithmeticFunction.sigma_one_apply]; decide) ord pr gr ab (pri _ proper)
  · have eq : 55*ps.prod*3 = 165*ps.prod := by ring
    rw [eq] at ab pri ⊢
    exact half165 ord pr gr ab pri

theorem main : H1 → H2 → OMA.R_mo_516513_R1.H2 := by
  intro withThree withoutThree n sq _ on ab pri
  change n.Abundant at ab
  change ∀ d ∈ n.properDivisors, ¬ d.Abundant at pri
  have notOne : n ≠ 1 := by
    rintro rfl
    norm_num [Nat.Abundant] at ab
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime notOne
  obtain ⟨m, hn⟩ := Nat.minFac_dvd n
  have eq : n = m*p := hn.trans (Nat.mul_comm _ _)
  have smallPrime : ∀ q, q.Prime → q ∣ m → p ≤ q := by
    intro q hq hqm
    apply Nat.minFac_le_of_dvd hq.two_le
    rw [eq]
    exact hqm.trans (dvd_mul_right ..)
  rw [eq] at sq on ab pri ⊢
  obtain ⟨om, op⟩ := Nat.odd_mul.mp on
  obtain ⟨fresh, sm, bound⟩ := cofactor_data om hp sq ab pri
  have sqm := sq.squarefree_of_dvd (dvd_mul_right m p)
  by_cases h3 : p = 3
  · rw [h3] at ab pri fresh bound ⊢
    by_cases simple : ∃ a ⊆ m.divisors, ∑ d ∈ a, d = (m+1)/2
    · have mne : m ≠ 1 := by
        rintro rfl
        exact Nat.prime_three.not_abundant (by simpa using ab)
      exact triple_lift (by have := om.pos; omega) simple
    by_cases cov : ∃ (b v : ℕ) (ps : List ℕ), ((b = 35 ∧ v = 51) ∨ (b = 55 ∧ v = 29)) ∧
      ps.Pairwise (· < ·) ∧ (∀ q ∈ ps, q.Prime ∧ ¬ q ∣ 3*b) ∧
      (ps.foldr (fun (q : ℕ) rest w => q ≤ v*w+1 ∧ rest (w*(q+1)))
        (fun _ : ℕ => True) 1) ∧ m = b*ps.prod
    · exact from_seed cov ab pri
    exact (odd_offsets om Nat.prime_three (by decide) fresh).2
      (withThree m om sqm fresh sm bound pri simple cov)
  · have p5 : 5 ≤ p := by
      obtain ⟨w, hw⟩ := op
      have := hp.two_le
      omega
    exact (odd_offsets om hp op fresh).2
      (withoutThree p m hp p5 smallPrime om sqm fresh sm bound pri)

end OMA.R_mo_516513_R1_H2_R1
