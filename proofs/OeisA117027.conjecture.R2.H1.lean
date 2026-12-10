import OMAReductions.R_OeisA117027_conjecture_R2

-- Credit: @ZedingZhang

/-! Exact relative-gap comparisons for nonoverlapping consecutive-prime quartets. -/
namespace PrimeBlockRelative
open OeisA117027

noncomputable abbrev P (i:ℕ) := Nat.nth Nat.Prime i
noncomputable abbrev Q (i:ℕ) : ℚ := P i
noncomputable def falls (j:ℕ) : Bool := decide (Q (4*j+3)/Q (4*j+2)<Q (4*j+1)/Q (4*j))

theorem block_value (j:ℕ) : a (j+1)=
    (P (4*j):ℤ)*P (4*j+3)-(P (4*j+1):ℤ)*P (4*j+2) := by
  simp only [a,if_pos (Nat.zero_lt_succ j)]
  have h0 : 4*(j+1)-4=4*j := by omega
  have h1 : 4*(j+1)-1=4*j+3 := by omega
  have h2 : 4*(j+1)-3=4*j+1 := by omega
  have h3 : 4*(j+1)-2=4*j+2 := by omega
  simp only [h0,h1,h2,h3,P]

theorem nonzero (j:ℕ) : a (j+1)≠0 := by
  intro zero
  rw [block_value,sub_eq_zero] at zero
  have eq : P (4*j)*P (4*j+3)=P (4*j+1)*P (4*j+2) := by exact_mod_cast zero
  have dvd : P (4*j)∣P (4*j+1)*P (4*j+2) := eq ▸ dvd_mul_right _ _
  have inj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  rcases (Nat.prime_nth_prime (4*j)).dvd_mul.mp dvd with dl|dr
  · have := inj ((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mp dl)
    omega
  · have := inj ((Nat.prime_dvd_prime_iff_eq (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mp dr)
    omega

theorem compare (j:ℕ) : decide (a (j+1)<0)=falls j := by
  unfold falls
  congr 1
  apply propext
  have pos (i:ℕ) : 0<Q i := by exact_mod_cast (Nat.prime_nth_prime i).pos
  rw [block_value,sub_neg,div_lt_div_iff₀ (pos _) (pos _),mul_comm (Q (4*j+3))]
  unfold Q
  exact_mod_cast (Iff.rfl : P (4*j)*P (4*j+3)<P (4*j+1)*P (4*j+2) ↔ _)

theorem counts (N:ℕ) : negativeCount N = (List.range N).countP falls ∧
    positiveCount N+negativeCount N=N := by
  induction N with
  | zero => simp [negativeCount,positiveCount]
  | succ n ih =>
    obtain ⟨same,sum⟩ := ih
    unfold positiveCount negativeCount at *
    simp only [List.range_succ,List.countP_append,List.countP_cons,List.countP_nil,Nat.zero_add]
    have nz := nonzero n
    have f := compare n
    by_cases pos:0<a (n+1)
    · have no := not_lt_of_gt pos
      simp [pos,no] at f ⊢
      simp [f,same]
      omega
    · have neg:a (n+1)<0 := lt_of_le_of_ne (le_of_not_gt pos) nz
      simp [pos,neg] at f ⊢
      simp [f,same]
      omega

end PrimeBlockRelative

theorem OMA.solution : OMA.R_OeisA117027_conjecture_R2.H1 := by
  intro n
  exact PrimeBlockRelative.counts n
