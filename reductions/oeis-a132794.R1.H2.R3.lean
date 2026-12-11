import OMAReductions.R_oeis_a132794_R1
import Mathlib

/-!
For n = 2^a m with m odd and greater than one, the first child excludes every
power-of-two totient of m, including every squarefree product of odd Fermat primes.
The second proves odd multiplicity of the greatest prime factor of m and parity
of the outer argument. The remaining children concern odd squares r*r with r >= 3.
The elementary sigma identities and mod-four classification below come from the
merged sibling reduction, whose source is recorded above the reused declarations.
-/

namespace ChowlaConstructible

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a132794.R1.H2.R1.lean (via LTS Wiki).
theorem sigmaMul {m n : ℕ} (h : Nat.Coprime m n) : sig (m*n)=sig m*sig n := by
  simp only [sig_eq]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem sigmaPrime {p : ℕ} (hp : p.Prime) : sig p=p+1 := by
  rw [sig_eq, ← pow_one p, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ,add_comm]

theorem phiTwoPow {a : ℕ} (ha : 1 ≤ a) : (2^a : ℕ).totient=2^(a-1) := by
  have index : a=(a-1)+1 := by omega
  conv_lhs => rw [index]
  exact phi2 (a-1)

lemma double_shape {n : ℕ} (ho : Odd n) (h : (n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n = p^(k+1) ∨ n = 2*p^(k+1)))) : ((2*n) = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ ((2*n) = p^(k+1) ∨ (2*n) = 2*p^(k+1))) := by
  obtain ⟨j,hj⟩ := ho
  rcases h with h4 | ⟨p,k,hp,hr,he | he⟩
  · omega
  · exact Or.inr ⟨p,k,hp,hr,Or.inr (by rw [he])⟩
  · omega

theorem totient_mod_four_iff (n : ℕ) : n.totient % 4 = 2 ↔ (n = 4 ∨ ∃ p k : ℕ, p.Prime ∧ p % 4 = 3 ∧ (n = p^(k+1) ∨ n = 2*p^(k+1))) := by
  constructor
  · induction n using Nat.recOnPosPrimePosCoprime with
    | zero => norm_num
    | one => norm_num
    | prime_pow p k hp hk =>
      cases k with
      | zero => omega
      | succ k =>
        rw [Nat.totient_prime_pow_succ hp]
        intro h
        by_cases htwo : p = 2
        · subst p
          cases k with
          | zero => norm_num at h
          | succ k =>
            cases k with
            | zero => exact Or.inl rfl
            | succ k =>
              simp only [pow_succ, Nat.reduceSub, mul_one] at h
              omega
        · have ho := hp.odd_of_ne_two htwo
          have hprime := hp.two_le
          have hn : ¬ 4 ∣ p-1 := by
            intro hd
            have hd' := dvd_mul_of_dvd_right hd (p^k)
            omega
          exact Or.inr ⟨p,k,hp,by obtain ⟨b,he⟩ := ho; omega, Or.inl rfl⟩
    | coprime a b ha hb hc ia ib =>
      rw [Nat.totient_mul hc]
      intro h
      by_cases h₂ : a = 2
      · subst a
        exact double_shape hc.odd_of_left (ib (by simpa using h))
      by_cases h₂' : b = 2
      · subst b
        simpa [Nat.mul_comm a 2] using double_shape hc.odd_of_right (ia (by simpa using h))
      obtain ⟨x,hx⟩ := Nat.totient_even (by omega : 2 < a)
      obtain ⟨y,hy⟩ := Nat.totient_even (by omega : 2 < b)
      have hd : 4 ∣ a.totient*b.totient := ⟨x*y,by rw [hx,hy]; ring⟩
      omega
  · rintro (rfl | ⟨p,k,hp,hr,hpwr⟩)
    · decide
    have hodd : Odd p := by exact Nat.odd_iff.mpr (by omega)
    have hpow : Odd (p^k) := hodd.pow
    have hh : (p^(k+1)).totient % 4 = 2 := by
      rw [Nat.totient_prime_pow_succ hp]
      obtain ⟨u,hu⟩ := hpow
      have hp₁ := hp.one_lt
      have hz : p-1 = 4*(p/4)+2 := by omega
      have heq : p^k*(p-1) = 4*((2*u+1)*(p/4)+u)+2 := by rw [hu,hz]; ring
      omega
    rcases hpwr with rfl | rfl
    · exact hh
    · rwa [Nat.totient_two_mul_of_odd (hodd.pow : Odd (p^(k+1)))]


theorem oddSigmaSquare (n : ℕ) (odd : Odd n) (oddSig : Odd (sig n)) : IsSquare n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => norm_num at odd
  | one => exact IsSquare.one
  | prime_pow p k hp hk =>
    have pOdd : Odd p := by
      apply hp.odd_of_ne_two
      intro pTwo
      subst p
      exact odd.not_two_dvd_nat (dvd_pow_self _ (by omega))
    have sigmaParity : sig (p^k) ≡ k+1 [MOD 2] := by
      rw [sig_eq,ArithmeticFunction.sigma_one_apply_prime_pow hp,←Finset.card_range (k+1)]
      have same : (∑ i ∈ Finset.range (k+1), p^i) ≡ ∑ _i ∈ Finset.range (k+1), (1:ℕ) [MOD 2] := by
        apply Nat.ModEq.sum
        intro i _
        exact Nat.odd_iff.mp (pOdd.pow : Odd (p^i))
      simpa using same
    have mod1 := Nat.odd_iff.mp oddSig
    change sig (p^k)%2=(k+1)%2 at sigmaParity
    have even : Even k := Nat.even_iff.mpr (by omega)
    obtain ⟨e,he⟩ := even
    exact ⟨p^e,by rw [he,pow_add]⟩
  | coprime a b ha hb hc ia ib =>
    rw [sigmaMul hc] at oddSig
    exact (ia (Nat.Odd.of_mul_left odd) (Nat.Odd.of_mul_left oddSig)).mul (ib (Nat.Odd.of_mul_right odd) (Nat.Odd.of_mul_right oddSig))

theorem sigmaLarge {m : ℕ} (large : 1 < m) : m+1 ≤ sig m := by
  have one : 1∈m.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have self : m∈m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩
  have sub : ({1,m}:Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact one
    · exact self
  have h := Finset.sum_le_sum_of_subset sub (f := id)
  rw [Finset.sum_insert (by simpa using large.ne),Finset.sum_singleton] at h
  simpa [sig,Nat.add_comm] using h

theorem sigmaArgumentLarge {a m : ℕ} (aPos : 1 ≤ a) (mLarge : 1 < m) (odd : Odd m) :
    4 < sig (2^a*m)-2^a*m-1 := by
  have cop := (Nat.coprime_two_left.mpr odd).pow_left a
  rw [sigmaMul cop]
  have sigma := sig2 a
  rw [pow_succ] at sigma
  have a2 : 2 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < 2) aPos
  have m3 : 3 ≤ m := by have := Nat.odd_iff.mp odd; omega
  have bound := Nat.mul_le_mul_left (sig (2^a)) (sigmaLarge mLarge)
  have scale : sig (2^a)*(m+1) = (2^a)*m + ((2^a)-1)*m + sig (2^a) := by
    rw [Nat.mul_add,Nat.mul_one,← Nat.add_mul]
    have equal : 2^a+(2^a-1)=sig (2^a) := by omega
    rw [equal]
  rw [scale] at bound
  have lower : 3 ≤ ((2:ℕ)^a-1)*m := by
    exact (Nat.le_mul_of_pos_left m (by omega)).trans' m3
  omega

theorem squareOddPart {a m : ℕ} (aPos : 1 ≤ a) (mLarge : 1 < m) (odd : Odd m)
    (h : T (2^a*m)) :
    ∃ b u : ℕ, Odd u ∧ IsSquare u ∧ (2^a*m).totient=2^b*u := by
  let n := 2^a*m
  change T n at h
  obtain ⟨_, he⟩ := h
  have n3 : 2 < n := by
    have aa : 2 ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide : 0 < 2) aPos
    exact lt_of_lt_of_le (by omega : 2<2*m) (Nat.mul_le_mul_right m aa)
  have evenPhi := Nat.totient_even n3
  have more : 4 < sig n-n-1 := sigmaArgumentLarge aPos mLarge odd
  have evenRight := Nat.totient_even (by omega : 2 < sig n-n-1)
  have ly : Odd (sig n.totient) := by
    have zero := Nat.even_iff.mp evenPhi
    have zero' := Nat.even_iff.mp evenRight
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨b,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.totient_pos.mpr (by omega : 0 < n)).ne'
  have copro := (Nat.coprime_two_left.mpr hu).pow_left b
  rw [eq,sigmaMul copro] at ly
  exact ⟨b,u,hu,oddSigmaSquare u hu (Nat.Odd.of_mul_right ly),eq⟩


end ChowlaConstructible

namespace OMA.R_oeis_a132794_R1_H2_R3

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1 ChowlaConstructible

/-- Every mixed even input with power-of-two odd-part totient is excluded. -/
def H1 : Prop := ∀ a m v : ℕ, 1 ≤ a → Odd m → 1 < m → m.totient = 2^v → ¬ T (2^a*m)

/-- A dyadic times square totient forces odd multiplicity at the largest odd prime,
and an odd argument of the outer totient. -/
def H2 : Prop := ∀ a m b r : ℕ, 1 ≤ a → Odd m → 1 < m → (2^a*m).totient=2^b*(r*r) →
  (∃ q ∈ m.primeFactors, (∀ p ∈ m.primeFactors, p ≤ q) ∧ m.factorization q = 2 * r.factorization q + 1) ∧
  Odd (sig (2^a*m)-2^a*m-1)

/-- The nontrivial odd-square case with target totient divisible by four. -/
def H3 : Prop := ∀ a m b r : ℕ, 1 ≤ a → Odd m → 1 < m → 3 ≤ r → Odd r →
  (2^a*m).totient=2^b*(r*r) →
  (∃ q ∈ m.primeFactors, (∀ p ∈ m.primeFactors, p ≤ q) ∧ m.factorization q = 2 * r.factorization q + 1) →
  let d := (2^(a+1)-1)*sig m - 2^a*m - 1
  let L := (2^(b+1)-1)*sig (r*r) - 2^b*(r*r) - 1
  Odd d → 4 < d → 4 ∣ L → d.totient ≠ L

/-- The complementary case is a prime-power defect identity. -/
def H4 : Prop := ∀ a m b r : ℕ, 1 ≤ a → Odd m → 1 < m → 3 ≤ r → Odd r →
  (2^a*m).totient=2^b*(r*r) →
  (∃ p ∈ m.primeFactors, (∀ s ∈ m.primeFactors, s ≤ p) ∧ m.factorization p = 2 * r.factorization p + 1) →
  let d := (2^(a+1)-1)*sig m - 2^a*m - 1
  let L := (2^(b+1)-1)*sig (r*r) - 2^b*(r*r) - 1
  ∀ q j : ℕ, q.Prime → q%4=3 → d=q^(j+1) → L%4=2 → 2*d ≤ 3*L → d ≠ L+q^j

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a132794_R1.H2 := by
  intro pure structureLemma zero two a m apos odd large term
  obtain ⟨b,u,uodd,⟨r,ru⟩,form⟩ := squareOddPart apos large odd term
  subst u
  have rodd := Nat.Odd.of_mul_left uodd
  have lower : 3 ≤ r := by
    have ro := Nat.odd_iff.mp rodd
    by_contra! small
    have r1 : r=1 := by omega
    have phi : (2^a*m).totient=2^b := by simpa only [r1,mul_one] using form
    have hd := Nat.totient_dvd_of_dvd (dvd_mul_left m (2^a))
    rw [phi] at hd
    obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact pure a m v apos odd large hv term
  obtain ⟨maximal,outerOdd⟩ := structureLemma a m b r apos odd large form
  have sigmaTwo (k : ℕ) : sig (2^k)=2^(k+1)-1 := by have s := sig2 k; omega
  have sn : sig (2^a*m)=(2^(a+1)-1)*sig m := by
    rw [sigmaMul ((Nat.coprime_two_left.mpr odd).pow_left a),sigmaTwo]
  have sp : sig (2^b*(r*r))=(2^(b+1)-1)*sig (r*r) := by
    rw [sigmaMul ((Nat.coprime_two_left.mpr uodd).pow_left b),sigmaTwo]
  let d := (2^(a+1)-1)*sig m - 2^a*m - 1
  let L := (2^(b+1)-1)*sig (r*r) - 2^b*(r*r) - 1
  have dOdd : Odd d := by simpa only [sn] using outerOdd
  have dLarge : 4 < d := by simpa only [sn] using sigmaArgumentLarge apos large odd
  obtain ⟨_,eq⟩ := term
  rw [form,sp,sn] at eq
  have eqL : d.totient=L := by dsimp [d,L]; omega
  by_cases four : 4∣L
  · exact zero a m b r apos odd large lower rodd form maximal dOdd dLarge four eqL
  have even := Nat.even_iff.mp (Nat.totient_even (show 2 < d by omega))
  have res : d.totient%4=2 := by omega
  rcases (totient_mod_four_iff d).mp res with h4 | ⟨q,j,hq,qr,shape | shape⟩
  · omega
  · have pj : L=q^j*(q-1) := by rw [←eqL,shape,Nat.totient_prime_pow_succ hq]
    have scale : 2*d ≤ 3*L := by
      rw [shape,pj,pow_succ]
      have le : 2*q ≤ 3*(q-1) := by omega
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (q^j) le
    have residueL : L%4=2 := by rwa [←eqL]
    apply two a m b r apos odd large lower rodd form maximal q j hq qr shape residueL scale
    change d=L+q^j
    rw [shape,pj,pow_succ]
    have e : q-1+1=q := by have := hq.two_le; omega
    simpa only [Nat.mul_add,Nat.mul_one] using (congrArg (fun x : ℕ => q^j*x) e).symm
  · have := Nat.odd_iff.mp dOdd
    omega

end OMA.R_oeis_a132794_R1_H2_R3
