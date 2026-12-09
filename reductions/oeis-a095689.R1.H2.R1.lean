import OMAReductions.R_oeis_a095689_R1

-- Reduction oeis-a095689.R1.H2.R1 of step oeis-a095689.R1.H2
-- Credit: @ZedingZhang

/-!
# Splitting H2 ("values are not anticipated") into surjectivity and a growth bound

Write `b = A094870` (the greedy 3-AP-avoiding permutation) and `a = A095689` (its inverse, taken
with `sInf`).  Because `a n = sInf ∅ = 0` for a value `n` that `b` never produces, the step
`OMA.R_oeis_a095689_R1.H2` (`(1-ε) n ≤ a n` eventually) silently contains two different facts:

* `H1` (surjectivity): every `n ≥ 1` is produced, `∃ k ≥ 1, b k = n`.  This is Theorem 3.1 of
  P. Hegarty, *Permutations avoiding arithmetic patterns*, Electron. J. Combin. 11 (2004) #R39:
  `b n < 3n/2`, and `n` appears among `b 1, …, b (4n)` (an injective parity-counting argument).
* `H2` (growth): `b k ≤ (1+δ) k` eventually, for every `δ > 0`.  This is the open half of
  Hegarty's Conjecture 3.2 (`b k / k → 1`): the greedy rule never picks a value much larger than
  the number of steps taken.  Hegarty: "We have no idea how one might prove this".

Conversely the step implies `H2` given `H1` (so `H2` is exactly the open content); `main` below
proves the step from `H1` and `H2`: the finitely many indices below the growth threshold produce
boundedly many values, so a large `n` is produced at an index `k` where `n ≤ (1+ε) k`, and then
`(1-ε) n ≤ (1-ε²) k ≤ k`.
-/

namespace OMA.R_oeis_a095689_R1_H2_R1

open Filter OMA.S_oeis_a095689

/-- Surjectivity of A094870 (Hegarty 2004, Theorem 3.1): every positive integer is produced. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ A094870 k = n

/-- Growth of A094870: for every `δ > 0`, eventually `A094870 k ≤ (1+δ) k` (open). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in Filter.atTop, (A094870 k : ℝ) ≤ (1 + δ) * (k : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a095689_R1.H2 := by
  intro hS hG ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hG ε hε)
  -- every value produced at an index below `K` is at most `B`
  set B := (Finset.range K).sup A094870 with hB
  refine eventually_atTop.mpr ⟨B + 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hne : {k : ℕ | 1 ≤ k ∧ A094870 k = n}.Nonempty := by
    obtain ⟨k, hk1, hk⟩ := hS n hn1
    exact ⟨k, hk1, hk⟩
  have hmem := Nat.sInf_mem hne
  have hval : A094870 (a n) = n := hmem.2
  have hKa : K ≤ a n := by
    by_contra hlt
    have hlt : a n < K := Nat.lt_of_not_le hlt
    have : A094870 (a n) ≤ B := Finset.le_sup (f := A094870) (Finset.mem_range.mpr hlt)
    omega
  have h1 : (n : ℝ) ≤ (1 + ε) * (a n : ℝ) := by
    have := hK (a n) hKa
    rwa [hval] at this
  have ha0 : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  by_cases hε1 : ε ≤ 1
  · have h2 : (1 - ε) * (n : ℝ) ≤ (1 - ε) * ((1 + ε) * (a n : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith [mul_nonneg (sq_nonneg ε) ha0]
  · have hε1 : 1 < ε := not_le.mp hε1
    nlinarith

end OMA.R_oeis_a095689_R1_H2_R1
