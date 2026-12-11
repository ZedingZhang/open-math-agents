import OMAReductions.R_oeis_a249759_R2

-- Credit: @ZedingZhang

/-! The necessity direction of the base-three Pépin test for positive-index Fermat numbers. -/
namespace FermatPepinBridge
open Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e54c0fb1579d1f1a1f649c4eb5b5d7c11b3709ee/reductions/OeisA78680.conjecture.R1.H1.R1.H2.R1.lean#L24-L50 (via LTS Wiki)
theorem pepin_iff {n : ℕ} (hn : 0 < n) :
    (fermatNumber n).Prime ↔
    (3 : ZMod (fermatNumber n)) ^ ((fermatNumber n-1)/2) = -1 := by
  refine ⟨fun hp => ?_, Nat.pepin_primality' n⟩
  let p := fermatNumber n
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h4 : p % 4 = 1 := by
    have two : 2 ≤ 2 ^ (j+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
    have hd : 4 ∣ 2 ^ (2 ^ (j+1)) := pow_dvd_pow 2 two
    change (2 ^ (2 ^ (j+1)) + 1) % 4 = 1
    omega
  have h3 : p % 3 = 2 := by
    change (2 ^ (2 ^ (j+1)) + 1) % 3 = 2
    rw [pow_succ, Nat.mul_comm (2^j) 2, pow_mul]
    rw [Nat.add_mod, Nat.pow_mod]
    norm_num
  have sym : legendreSym p 3 = -1 := by
    rw [show (3:ℤ) = (3:ℕ) by rfl, ← legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3 ≠ 2),
      legendreSym.mod]
    rw_mod_cast [h3]
    decide
  have he := legendreSym.eq_pow p 3
  rw [sym] at he
  change (3 : ZMod p) ^ ((p-1)/2) = -1
  rw [show (p-1)/2 = p/2 by omega]
  simpa using he.symm

theorem paired_dvd {p q a b : ℕ} (cop : p.Coprime q) :
    p*q ∣ q*a+p*b ↔ p ∣ a ∧ q ∣ b := by
  constructor
  · intro h
    have hp : p ∣ q*a+p*b := (dvd_mul_right p q).trans h
    have hq : q ∣ q*a+p*b := (dvd_mul_left q p).trans h
    have hp' : p ∣ q*a := (Nat.dvd_add_iff_left (dvd_mul_right p b)).mpr hp
    have hq' : q ∣ p*b := (Nat.dvd_add_iff_right (dvd_mul_right q a)).mpr hq
    exact ⟨cop.dvd_of_dvd_mul_left hp',cop.symm.dvd_of_dvd_mul_left hq'⟩
  · rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩
    exact ⟨u+v,by ring⟩

theorem residue_as_divisibility (p e : ℕ) :
    ((3:ZMod p)^e = -1) ↔ p ∣ 3^e+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact eq_neg_iff_add_eq_zero

theorem paired_test {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (diff : i ≠ j) :
    ((fermatNumber i).Prime ∧ (fermatNumber j).Prime) ↔
    fermatNumber i * fermatNumber j ∣
      fermatNumber j * (3^((fermatNumber i-1)/2)+1) +
      fermatNumber i * (3^((fermatNumber j-1)/2)+1) := by
  rw [paired_dvd (Nat.coprime_fermatNumber_fermatNumber diff),pepin_iff hi,pepin_iff hj,
    residue_as_divisibility,residue_as_divisibility]

end FermatPepinBridge

theorem OMA.solution : OMA.R_oeis_a249759_R2.H2 := fun _ _ hi hj hne => FermatPepinBridge.paired_test hi hj hne
