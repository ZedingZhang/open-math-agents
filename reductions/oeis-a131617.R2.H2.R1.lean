import OMAReductions.R_oeis_a131617_R2

-- Credit: @ZedingZhang
namespace OMA.R_oeis_a131617_R2_H2_R1

/-- Propagation from a lower exponent with a single nonzero decimal digit. -/
def H1 : Prop := ∀ b i a j : ℕ, 0<b → b<10 → 0<a → a<10 → 91<b*10^i → i<j →
  5 ∈ Nat.digits 10 (3^(b*10^i+a*10^j))

/-- The remaining propagation question, restricted to lower exponents having
at least two nonzero digits. -/
def H2 : Prop := ∀ r a j : ℕ, 91<r → r<10^j → 2≤j → 0<a → a<10 →
  (∀ b i : ℕ, 0<b → b<10 → r≠b*10^i) →
  5 ∈ Nat.digits 10 (3^r) → (∀ p<j+1, 3^r/10^p%10≠5) →
  5 ∈ Nat.digits 10 (3^(r+a*10^j))

theorem main : H1 → H2 → OMA.R_oeis_a131617_R2.H2 := by
  intro sparse rest r a j hr hlt hj ha ha' hd hlow
  by_cases hs : ∃ b i : ℕ, 0<b ∧ b<10 ∧ r=b*10^i
  · obtain ⟨b,i,hb,hb',rfl⟩ := hs
    have hpos : 10^i ≤ b*10^i := by
      have hb1 : 1 ≤ b := hb
      simpa only [one_mul] using Nat.mul_le_mul_right (10^i) hb1
    have hij : i<j := by
      by_contra! h
      have h' : (10:ℕ)^j ≤ 10^i := Nat.pow_le_pow_right (by decide) h
      omega
    exact sparse b i a j hb hb' ha ha' hr hij
  · exact rest r a j hr hlt hj ha ha' (fun b i hb hb' e => hs ⟨b,i,hb,hb',e⟩) hd hlow

end OMA.R_oeis_a131617_R2_H2_R1
