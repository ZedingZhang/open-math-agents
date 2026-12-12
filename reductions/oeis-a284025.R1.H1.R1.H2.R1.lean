import OMAReductions.R_oeis_a284025_R1_H1_R1

/-!
# A two-site exclusion on the next diagonal for Rule 782

-- Credit: @ZedingZhang

At time 28 keep a fixed pattern on fifteen sites. The sites (5,2) and
(6,1) are live. To keep them live, either (6,2) must be dark or both
(5,3) and (7,1) must be dark. This disjunction is the only extra state.
A new live (6,2) needs both (6,3) and (7,2). The exterior obstruction
H2 then makes (5,4) dark. This makes (5,3) dark in the next state,
and H1 does the same for (7,1). No values at (4,3) or (8,1) are needed.

The proof yields all three dark sites of the parent reduction at once.
It includes a bit-parallel kernel proof of the entire initial patch.
-/

namespace OMA.R_oeis_a284025_R1_H1_R1_H2_R1

open OMA.S_oeis_a284025
open OMA.R_oeis_a284025_R1_H1_R1 (reflectY swapCoordinates)

/-- The axis at distance seven. The moving band of the merged axis proof
applies at this distance. -/
def H1 : Prop := ∀ t : ℕ, 28 ≤ t → cell 782 t 7 0 = false

/-- Exclude a simultaneous run on x+y=9. Swapping the coordinates
makes this equivalent to excluding the six consecutive live sites
(2,7),(3,6),(4,5),(5,4),(6,3),(7,2). -/
def H2 : Prop := ∀ t : ℕ, 28 ≤ t →
  cell 782 t 5 4 = false ∨ cell 782 t 6 3 = false ∨ cell 782 t 7 2 = false

private lemma evolve (t : ℕ) (i j : ℤ) : cell 782 (t+1) i j =
    (782 : ℕ).testBit ((cell 782 t i j).toNat + 2 * ((cell 782 t (i + 1) j).toNat +
      (cell 782 t (i - 1) j).toNat + (cell 782 t i (j + 1)).toNat +
      (cell 782 t i (j - 1)).toNat)) := rfl

/-- Every read in the first 28 updates lies in the preceding square.
Bit positions use stride 73. Lowering both offsets by one at each
time step means that all five input planes are read by right shifts.
The truth table is proved once on the five bits. -/
theorem initial :
    cell 782 26 3 0 = false ∧ cell 782 26 3 1 = false ∧ cell 782 26 3 2 = false ∧
    cell 782 27 3 0 = false ∧ cell 782 27 3 1 = false ∧ cell 782 27 3 2 = false ∧
    cell 782 28 2 0 = false ∧
    cell 782 28 2 1 = true ∧
    cell 782 28 2 2 = false ∧
    cell 782 28 3 0 = false ∧
    cell 782 28 3 1 = false ∧
    cell 782 28 3 2 = false ∧
    cell 782 28 3 3 = false ∧
    cell 782 28 4 0 = false ∧
    cell 782 28 4 1 = true ∧
    cell 782 28 4 2 = false ∧
    cell 782 28 5 0 = false ∧
    cell 782 28 5 1 = false ∧
    cell 782 28 5 2 = true ∧
    cell 782 28 6 0 = false ∧
    cell 782 28 6 1 = true ∧
    (cell 782 28 6 2 = false ∨ cell 782 28 5 3 = false ∧ cell 782 28 7 1 = false) := by
  let step (c e w n s : ℕ) : ℕ :=
    let u := e ||| w
    let v := n ||| s
    let many := (e &&& w) ||| (n &&& s) ||| (u &&& v)
    ((c ||| u ||| v) ^^^ many) ||| (e &&& w &&& n &&& s)

  have step_at (c e w n s k : ℕ) :
      (step c e w n s).testBit k = (782:ℕ).testBit ((c.testBit k).toNat +
        2*((e.testBit k).toNat + (w.testBit k).toNat +
          (n.testBit k).toNat + (s.testBit k).toNat)) := by
    simp only [step,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor]
    cases c.testBit k <;> cases e.testBit k <;> cases w.testBit k <;>
      cases n.testBit k <;> cases s.testBit k <;> decide
  let index (t : ℕ) (i j : ℤ) := (36-(t:ℤ)+i+73*(36-(t:ℤ)+j)).toNat
  let row : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (2^2664)
    (fun _ x => step (x >>> 74) (x >>> 75) (x >>> 73) (x >>> 147) (x >>> 1))
  have first : row 0 = 2^2664 := rfl
  have next (t : ℕ) : row (t+1) =
      step (row t >>> 74) (row t >>> 75) (row t >>> 73) (row t >>> 147) (row t >>> 1) := rfl
  have packed (t : ℕ) (i j : ℤ) (hx : -36+(t:ℤ) ≤ i ∧ i ≤ 36-(t:ℤ))
      (hy : -36+(t:ℤ) ≤ j ∧ j ≤ 36-(t:ℤ)) :
      cell 782 t i j = (row t).testBit (index t i j) := by
    induction t generalizing i j with
    | zero =>
      rw [cell,first,Nat.testBit_two_pow]
      unfold index
      simp only [decide_eq_decide]
      omega
    | succ t ih =>
      rw [cell,next]
      rw [step_at]
      simp only [Nat.testBit_shiftRight]
      rw [ih i j (by omega) (by omega),ih (i+1) j (by omega) (by omega),
        ih (i-1) j (by omega) (by omega),ih i (j+1) (by omega) (by omega),
        ih i (j-1) (by omega) (by omega)]
      rw [show index t i j = 74 + index (t+1) i j by unfold index; omega,
        show index t (i+1) j = 75 + index (t+1) i j by unfold index; omega,
        show index t (i-1) j = 73 + index (t+1) i j by unfold index; omega,
        show index t i (j+1) = 147 + index (t+1) i j by unfold index; omega,
        show index t i (j-1) = 1 + index (t+1) i j by unfold index; omega]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,Or.inl ?_⟩ <;>
    rw [packed _ _ _ (by omega) (by omega)] <;>
    unfold row index step <;> decide +kernel

theorem advance (t : ℕ)
    (axis : cell 782 t 7 0 = false)
    (input : (cell 782 t 5 4 = false ∨ cell 782 t 6 3 = false ∨ cell 782 t 7 2 = false))
    (old : cell 782 t 2 0 = false ∧
    cell 782 t 2 1 = true ∧
    cell 782 t 2 2 = false ∧
    cell 782 t 3 0 = false ∧
    cell 782 t 3 1 = false ∧
    cell 782 t 3 2 = false ∧
    cell 782 t 3 3 = false ∧
    cell 782 t 4 0 = false ∧
    cell 782 t 4 1 = true ∧
    cell 782 t 4 2 = false ∧
    cell 782 t 5 0 = false ∧
    cell 782 t 5 1 = false ∧
    cell 782 t 5 2 = true ∧
    cell 782 t 6 0 = false ∧
    cell 782 t 6 1 = true ∧
    (cell 782 t 6 2 = false ∨ cell 782 t 5 3 = false ∧ cell 782 t 7 1 = false)) :
    cell 782 (t+1) 2 0 = false ∧
    cell 782 (t+1) 2 1 = true ∧
    cell 782 (t+1) 2 2 = false ∧
    cell 782 (t+1) 3 0 = false ∧
    cell 782 (t+1) 3 1 = false ∧
    cell 782 (t+1) 3 2 = false ∧
    cell 782 (t+1) 3 3 = false ∧
    cell 782 (t+1) 4 0 = false ∧
    cell 782 (t+1) 4 1 = true ∧
    cell 782 (t+1) 4 2 = false ∧
    cell 782 (t+1) 5 0 = false ∧
    cell 782 (t+1) 5 1 = false ∧
    cell 782 (t+1) 5 2 = true ∧
    cell 782 (t+1) 6 0 = false ∧
    cell 782 (t+1) 6 1 = true ∧
    (cell 782 (t+1) 6 2 = false ∨ cell 782 (t+1) 5 3 = false ∧ cell 782 (t+1) 7 1 = false) := by
  obtain ⟨b20,b21,b22,b30,b31,b32,b33,b40,b41,b42,b50,b51,b52,b60,b61,wall⟩ := old
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [evolve t 2 0]
    norm_num only
    rw [reflectY t 2 1, b20, b30, b21]
    cases cell 782 t 1 0 <;> rfl
  · rw [evolve t 2 1]
    norm_num only
    rw [b21, b31, b22, b20]
    cases cell 782 t 1 1 <;> rfl
  · rw [evolve t 2 2]
    norm_num only
    rw [swapCoordinates t 3 2, swapCoordinates t 2 1, b22, b32, b21]
    rfl
  · rw [evolve t 3 0]
    norm_num only
    rw [reflectY t 3 1, b30, b40, b20, b31]
    rfl
  · rw [evolve t 3 1]
    norm_num only
    rw [b31, b41, b21, b32, b30]
    rfl
  · rw [evolve t 3 2]
    norm_num only
    rw [b32, b42, b22, b33, b31]
    rfl
  · rw [evolve t 3 3]
    norm_num only
    rw [swapCoordinates t 4 3, swapCoordinates t 3 2, b33, b32]
    cases cell 782 t 4 3 <;> rfl
  · rw [evolve t 4 0]
    norm_num only
    rw [reflectY t 4 1, b40, b50, b30, b41]
    rfl
  · rw [evolve t 4 1]
    norm_num only
    rw [b41, b51, b31, b42, b40]
    rfl
  · rw [evolve t 4 2]
    norm_num only
    rw [b42, b52, b32, b41]
    cases cell 782 t 4 3 <;> rfl
  · rw [evolve t 5 0]
    norm_num only
    rw [reflectY t 5 1, b50, b60, b40, b51]
    rfl
  · rw [evolve t 5 1]
    norm_num only
    rw [b51, b61, b41, b52, b50]
    rfl
  · rw [evolve t 5 2]
    norm_num only
    rw [b52, b42, b51]
    rcases wall with h | ⟨u,v⟩
    · rw [h]
      cases cell 782 t 5 3 <;> rfl
    · rw [u]
      cases cell 782 t 6 2 <;> rfl
  · rw [evolve t 6 0]
    norm_num only
    rw [reflectY t 6 1, b60, b50, b61]
    cases cell 782 t 7 0 <;> rfl
  · rw [evolve t 6 1]
    norm_num only
    rw [b61, b51, b60]
    rcases wall with h | ⟨u,v⟩
    · rw [h]
      cases cell 782 t 7 1 <;> rfl
    · rw [v]
      cases cell 782 t 6 2 <;> rfl
  · -- A birth at (6,2) requires both (7,2) and (6,3).
    by_cases u : cell 782 t 7 2 = false
    · left
      rw [evolve t 6 2]
      norm_num only
      rw [b52,b61,u]
      cases cell 782 t 6 2 <;> cases cell 782 t 6 3 <;> rfl
    by_cases v : cell 782 t 6 3 = false
    · left
      rw [evolve t 6 2]
      norm_num only
      rw [b52,b61,v]
      cases cell 782 t 6 2 <;> cases cell 782 t 7 2 <;> rfl
    have hu := Bool.eq_true_of_not_eq_false u
    have hv := Bool.eq_true_of_not_eq_false v
    have off : cell 782 t 5 4 = false := input.resolve_right (not_or.mpr ⟨v,u⟩)
    right
    constructor
    · rw [evolve t 5 3]
      norm_num only
      rw [b52,hv,off]
      cases cell 782 t 5 3 <;> cases cell 782 t 4 3 <;> rfl
    · rw [evolve t 7 1]
      norm_num only
      rw [b61,hu,axis]
      cases cell 782 t 7 1 <;> cases cell 782 t 8 1 <;> rfl

theorem protected_core
    (axis : H1) (h : H2)
    (t : ℕ) (ht : 28 ≤ t) :
    cell 782 t 2 0 = false ∧
    cell 782 t 2 1 = true ∧
    cell 782 t 2 2 = false ∧
    cell 782 t 3 0 = false ∧
    cell 782 t 3 1 = false ∧
    cell 782 t 3 2 = false ∧
    cell 782 t 3 3 = false ∧
    cell 782 t 4 0 = false ∧
    cell 782 t 4 1 = true ∧
    cell 782 t 4 2 = false ∧
    cell 782 t 5 0 = false ∧
    cell 782 t 5 1 = false ∧
    cell 782 t 5 2 = true ∧
    cell 782 t 6 0 = false ∧
    cell 782 t 6 1 = true ∧
    (cell 782 t 6 2 = false ∨ cell 782 t 5 3 = false ∧ cell 782 t 7 1 = false) := by
  induction t, ht using Nat.le_induction with
  | base => exact initial.2.2.2.2.2.2
  | succ t ht ih => exact advance t (axis t ht) (h t ht) ih

/-- The same two hypotheses suffice for all three dark sites. -/
theorem three_dark
    (axis : H1) (h : H2)
    (t : ℕ) (ht : 26 ≤ t) :
    cell 782 t 3 0 = false ∧ cell 782 t 3 1 = false ∧ cell 782 t 3 2 = false := by
  by_cases late : 28 ≤ t
  · obtain ⟨_,_,_,u,v,w,_⟩ := protected_core axis h t late
    exact ⟨u,v,w⟩
  · obtain ⟨a,b,c,d,e,f,_⟩ := initial
    rcases (show t = 26 ∨ t = 27 by omega) with rfl | rfl
    · exact ⟨a,b,c⟩
    · exact ⟨d,e,f⟩

theorem main : H1 → H2 → OMA.R_oeis_a284025_R1_H1_R1.H2 := by
  intro axis exterior t ht
  exact (three_dark axis exterior t ht).2.1

end OMA.R_oeis_a284025_R1_H1_R1_H2_R1

