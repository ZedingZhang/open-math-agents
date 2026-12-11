import OMAReductions.R_oeis_a364969_R1_H2_R2_H2_R1

-- Credit: @ZedingZhang

/-! A pair of consecutive even and odd positions can both equal x only at rank x. -/
namespace LookupFrequency

open OMA.S_oeis_a364969 OMA.R_oeis_a364969_R1_H2_R2 OMA.R_oeis_a364969_R1_H2_R2_H2_R1

abbrev C (x m : ℕ) := (pre m).count x

private theorem odd_count (x k : ℕ) :
    C x (2*k+1) ≤ k + (if 1 = x then 1 else 0) +
      (if x < C x (2*k+1) then 1 else 0) := by
  induction k with
  | zero =>
    change (pre 1).count x ≤ _
    rw [show pre 1 = [1] from rfl]
    by_cases hx : 1 = x
    · subst x; decide
    · simp [hx]
  | succ k ih =>
    change C x (2*k+3) ≤ k+1 + (if 1 = x then 1 else 0) +
      (if x < C x (2*k+3) then 1 else 0)
    have he : C x (2*k+2) = C x (2*k+1) + (if a (2*k+2) = x then 1 else 0) :=
      cnt_succ (2*k+1) x
    have ho : C x (2*k+3) = C x (2*k+2) + (if a (2*k+3) = x then 1 else 0) :=
      cnt_succ (2*k+2) x
    have hd : a (2*k+3) = C (a (2*k+2)) (2*k+2) :=
      odd_step (m := 2*k+2) (by omega) (by omega)
    by_cases ev : a (2*k+2) = x <;> by_cases od : a (2*k+3) = x
    · rw [ev, od] at hd
      simp only [if_pos ev, if_pos od] at he ho
      split_ifs at * <;> omega
    all_goals
      simp only [if_pos, ev, od] at he ho
      split_ifs at * <;> omega

private theorem odd_ones (k : ℕ) : C 1 (2*k+1) ≤ k+1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change C 1 (2*k+3) ≤ k+1+1
    have he := cnt_succ (2*k+1) 1
    have ho := cnt_succ (2*k+2) 1
    have hn := odd_ge_two (n := 2*k+3) (by omega) (by omega)
    rw [if_neg (show a (2*k+3) ≠ 1 by omega)] at ho
    change C 1 (2*k+2) = C 1 (2*k+1) + _ at he
    change C 1 (2*k+3) = C 1 (2*k+2) + _ at ho
    split_ifs at he <;> omega

theorem sharp_count (x n : ℕ) : C x n ≤ n/2+1 := by
  let k := n/2
  have h : C x n ≤ C x (2*k+1) := count_mono x (show n ≤ 2*k+1 by dsimp [k]; omega)
  by_cases hx : 1=x
  · subst x; exact h.trans (odd_ones k)
  · have ho := odd_count x k
    rw [if_neg hx] at ho
    change C x n ≤ k+1
    split_ifs at ho <;> omega

theorem sharp_term (n : ℕ) : a n ≤ (n+1)/2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|m
    · rw [a_zero]
    rcases m with _|m
    · rw [a_one]
    obtain ⟨lo,hi⟩ := bounds (m+1) (by omega)
    by_cases he : (m+2)%2=0
    · rw [even_step (m := m+1) (by omega) he lo hi]
      have := ih (a (m+1)) (by omega)
      omega
    · rw [odd_step (m := m+1) (by omega) he]
      exact (sharp_count _ _).trans (by omega)

theorem even_quarter {n : ℕ} (hn : 2 ≤ n) (he : n%2=0) : a n ≤ (n+2)/4 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
  obtain ⟨lo,hi⟩ := bounds m (by omega)
  rw [even_step (by omega) he lo hi]
  have := sharp_term (a m)
  have := sharp_term m
  omega

end LookupFrequency

theorem OMA.solution : OMA.R_oeis_a364969_R1_H2_R2_H2_R1.H1 := LookupFrequency.sharp_term
