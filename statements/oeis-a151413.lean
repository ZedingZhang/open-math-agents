import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.PNat.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Prime positions in the greedy sequence A160256

The conjecture in https://oeis.org/A151413 compares the position of the
`n`-th prime encountered with the position of the `n`-th prime by size.
The first interpretation is specified by the program and comments in
https://oeis.org/A160218. Positions and prime ordinals are one-based.
The recurrence is from https://oeis.org/A160256.
-/

namespace OMA.S_oeis_a151413

/-- The last two terms and all the values used so far. -/
structure GreedyState where
  previous : ℕ+
  last : ℕ+
  used : Finset ℕ

/-- Append the least positive unused `x` for which `previous ∣ x * last`.
A multiple of `previous` exceeding every used value supplies a candidate. -/
def advance (s : GreedyState) : GreedyState := by
  let good (x : ℕ) := 0 < x ∧ x ∉ s.used ∧ (s.previous : ℕ) ∣ x * s.last
  have existsGood : ∃ x, good x := by
    let bound := s.used.sup id + 1
    have large : s.used.sup id < (s.previous : ℕ) * bound := calc
      s.used.sup id < bound := Nat.lt_succ_self _
      _ = 1 * bound := (one_mul _).symm
      _ ≤ (s.previous : ℕ) * bound := Nat.mul_le_mul_right bound s.previous.property
    exact ⟨(s.previous : ℕ) * bound, lt_of_le_of_lt (Nat.zero_le _) large,
      fun h => large.not_ge (Finset.le_sup (f := id) h),
      ⟨bound * (s.last : ℕ), Nat.mul_assoc _ _ _⟩⟩
  let x := Nat.find existsGood
  exact ⟨s.last, ⟨x, (Nat.find_spec existsGood).1⟩, insert x s.used⟩

/-- After `j` extensions the last term is the term at position `j + 2`. -/
def stateAfter (j : ℕ) : GreedyState := advance^[j] ⟨1, 2, {1, 2}⟩

/-- The value at position `j + 1` of A160256. -/
def term : ℕ → ℕ
  | 0 => 1
  | j + 1 => (stateAfter j).last

/-- First one-based position satisfying a predicate on zero-based indices. -/
noncomputable def position (p : ℕ → Prop) : ℤ := by
  classical
  exact if h : ∃ j, p j then ((Nat.find h + 1 : ℕ) : ℤ) else -1

noncomputable def a151413 (v : ℕ) : ℤ := position (fun j => term j = v)

/-- A prime at index `j` is the `n`-th one encountered when exactly `n - 1`
earlier entries are prime. The missing-position convention also applies here. -/
noncomputable def a160218 (n : ℕ) : ℤ :=
  position (fun j => (term j).Prime ∧
    ((Finset.range j).filter (fun i => (term i).Prime)).card + 1 = n)

theorem main : ∀ n : ℕ, 1 ≤ n → a160218 n = a151413 (Nat.nth Nat.Prime (n - 1)) := by
  sorry

end OMA.S_oeis_a151413
