import OMAReductions.R_oeis_a132794_R1_H2_R3

namespace ChowlaConstructible

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1

theorem largestPrimeValuation {m : ℕ} (large : 1 < m) :
    ∃ q ∈ m.primeFactors, (∀ p ∈ m.primeFactors, p ≤ q) ∧ m.totient.factorization q + 1 = m.factorization q := by
  have nonempty := Nat.nonempty_primeFactors.mpr large
  let q := m.primeFactors.max' nonempty
  have qmem : q ∈ m.primeFactors := Finset.max'_mem _ _
  have hq := Nat.prime_of_mem_primeFactors qmem
  let R := ∏ p ∈ m.primeFactors.erase q, p
  let S := ∏ p ∈ m.primeFactors, (p-1)
  have notR : ¬ q∣R := by
    apply hq.prime.not_dvd_finsetProd
    intro p hp hd
    obtain ⟨ne,pm⟩ := Finset.mem_erase.mp hp
    exact ne ((Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors pm)).mp hd).symm
  have notS : ¬ q∣S := by
    apply hq.prime.not_dvd_finsetProd
    intro p hp hd
    have lt := (Nat.prime_of_mem_primeFactors hp).two_le
    have le : p ≤ q := Finset.le_max' _ _ hp
    have bound := Nat.le_of_dvd (show 0 < p-1 by omega) hd
    omega
  have eq : m.totient*(q*R)=m*S := by
    dsimp only [R,S]
    rw [Finset.mul_prod_erase m.primeFactors (fun p : ℕ => p) qmem]
    exact Nat.totient_mul_prod_primeFactors m
  have rn : R≠0 := fun h => notR (h ▸ dvd_zero q)
  have sn : S≠0 := fun h => notS (h ▸ dvd_zero q)
  have ppos := Nat.totient_pos.mpr (show 0 < m by omega)
  have val := congrArg (fun x : ℕ => x.factorization q) eq
  simp only [Nat.factorization_mul ppos.ne' (Nat.mul_ne_zero hq.ne_zero rn),
    Nat.factorization_mul hq.ne_zero rn,Nat.factorization_mul (show m≠0 by omega) sn,
    Finsupp.add_apply,hq.factorization_self,Nat.factorization_eq_zero_of_not_dvd notR,
    Nat.factorization_eq_zero_of_not_dvd notS,Nat.add_zero] at val
  exact ⟨q,qmem,(fun p hp => Finset.le_max' _ p hp),val⟩

theorem necessaryPrimePowerValuation {a m b r : ℕ} (apos : 1≤a) (odd : Odd m) (large : 1 < m)
    (form : (2^a*m).totient=2^b*(r*r)) :
    ∃ q ∈ m.primeFactors, (∀ p ∈ m.primeFactors, p ≤ q) ∧ m.factorization q = 2 * r.factorization q + 1 := by
  obtain ⟨q,qmem,maximal,vq⟩ := largestPrimeValuation large
  obtain ⟨hq,qd,_⟩ := Nat.mem_primeFactors.mp qmem
  have ne2 : ¬q∣2 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
    exact odd.not_two_dvd_nat (eq ▸ qd)
  have pn := (Nat.totient_pos.mpr (show 0 < m by omega)).ne'
  have hc := (Nat.coprime_two_left.mpr odd).pow_left a
  rw [Nat.totient_mul hc,phiTwoPow apos] at form
  have rn : r≠0 := by rintro rfl; simp [pn] at form
  have vals := congrArg (fun x : ℕ => x.factorization q) form
  simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) pn,
    Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) (Nat.mul_ne_zero rn rn),
    Nat.factorization_mul rn rn,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd ne2,smul_zero,Nat.zero_add] at vals
  exact ⟨q,qmem,maximal,by omega⟩

theorem notSquareAtSolution {a m b u : ℕ} (apos : 1≤a) (odd : Odd m) (large : 1 < m)
    (square : IsSquare u) (form : (2^a*m).totient=2^b*u) : ¬ IsSquare m := by
  obtain ⟨r,rfl⟩ := square
  obtain ⟨q,_,_,vq⟩ := necessaryPrimePowerValuation apos odd large form
  rintro ⟨k,eq⟩
  have kn : k≠0 := by rintro rfl; simp at eq; omega
  rw [eq,Nat.factorization_mul kn kn,Finsupp.add_apply] at vq
  omega

theorem shapeConsequences {a m b r : ℕ} (apos : 1≤a) (odd : Odd m) (large : 1 < m)
    (form : (2^a*m).totient=2^b*(r*r)) :
    (∃ q ∈ m.primeFactors, (∀ p ∈ m.primeFactors, p ≤ q) ∧ m.factorization q = 2 * r.factorization q + 1) ∧
    Odd (sig (2^a*m)-2^a*m-1) := by
  refine ⟨necessaryPrimePowerValuation apos odd large form,?_⟩
  have ns := notSquareAtSolution apos odd large (show IsSquare (r*r) from ⟨r,rfl⟩) form
  have se : Even (sig m) := by
    rcases Nat.even_or_odd (sig m) with he | ho
    · exact he
    · exact (ns (oddSigmaSquare m odd ho)).elim
  have prod := sigmaMul ((Nat.coprime_two_left.mpr odd).pow_left a)
  have es : Even (sig (2^a*m)) := prod ▸ se.mul_left _
  have en : Even (2^a*m) := even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m)
  have bound := sigmaArgumentLarge apos large odd
  have s := Nat.even_iff.mp es
  have n := Nat.even_iff.mp en
  exact Nat.odd_iff.mpr (by omega)

end ChowlaConstructible

theorem OMA.solution : OMA.R_oeis_a132794_R1_H2_R3.H2 := by
  intro a m b r ha ho hm hf
  exact ChowlaConstructible.shapeConsequences ha ho hm hf
