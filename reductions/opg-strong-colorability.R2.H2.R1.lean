import OMAReductions.R_opg_strong_colorability_R2

/-! Whole-part Hall extensions for strong coloring. An exterior color class is
an independent partial transversal. Bounding its neighbors in a new part and
the number of forbidden colors at each new vertex rules out every forbidden
rectangle. The remaining instances have a subset on which no part passes this
test. This permits dense cuts, for example between adjacent parts of a tree. -/

-- Credit: @ZedingZhang
namespace OMA.R_opg_strong_colorability_R2_H2_R1

/-- Remove a whole block whenever its row and column bounds fit the palette. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (r : ℕ), 0<r → ∀ (part : V → V) (S : Finset V),
  (∀ x,(S.filter (fun v => part v=x)).card ≤ r) →
  (∀ T⊆S, T.Nonempty → ∃ x : V,
    let B := T.filter (fun v => part v=x)
    let A := T\B
    B.Nonempty ∧ ∃ a b : ℕ, a+b ≤ r ∧
      (∀ v∈B,(A.filter (G.Adj v)).card ≤ a) ∧
      ∀ U⊆A, (∀ u∈U, ∀ v∈U, u≠v → ¬G.Adj u v ∧ part u≠part v) →
        (B.filter (fun v => ∃ u∈U,G.Adj v u)).card ≤ b) →
  ∃ c : V → Fin (r), ∀ u∈S, ∀ v∈S, (G.Adj u v ∨ (part u=part v ∧ u≠v)) → c u≠c v

/-- The original higher-degree cores restricted to those with a nonempty
subset for which no whole block satisfies the Hall degree-sum certificate. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (D : ℕ), 3 ≤ D → G.maxDegree ≤ D → ∀ (part : V → V) (S : Finset V),
  2*D < S.card → (∀ x,(S.filter (fun v => part v=x)).card ≤ 2*D) →
  (∀ u∈S, 2*D ≤ (S.filter (fun v => G.Adj u v ∨ (part u=part v ∧ u≠v))).card) →
  (∀ A B : Finset V, A∪B=S →
    (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ ∀ u∈A, ∀ v∈B, part u≠part v) →
    let E := (B ×ˢ A).filter (fun z => G.Adj z.1 z.2)
    let R := fun u v => G.Adj u v ∨ (part u=part v ∧ u≠v)
    2*D ≤ E.card ∧ (((∃ e∈E, ∃ e'∈E,R e.1 e'.1) ∧
      (∃ e∈E, ∃ e'∈E,R e.2 e'.2)) → 2*D < E.card)) →
  ¬(∀ T⊆S, T.Nonempty → ∃ x : V,
  let B := T.filter (fun v => part v=x)
  let A := T\B
  B.Nonempty ∧ ∃ a b : ℕ, a+b ≤ 2*D ∧
    (∀ v∈B,(A.filter (G.Adj v)).card ≤ a) ∧
    ∀ U⊆A, (∀ u∈U, ∀ v∈U, u≠v → ¬G.Adj u v ∧ part u≠part v) →
      (B.filter (fun v => ∃ u∈U,G.Adj v u)).card ≤ b) →
  ∃ c : V → Fin (2*D), ∀ u∈S, ∀ v∈S, (G.Adj u v ∨ (part u=part v ∧ u≠v)) → c u≠c v

theorem main : H1 → H2 → OMA.R_opg_strong_colorability_R2.H2 := by
  classical
  intro color rest V _ _ G _ D hD hdeg part S hsize hparts hmin hcut
  by_cases h : (∀ T⊆S, T.Nonempty → ∃ x : V,
  let B := T.filter (fun v => part v=x)
  let A := T\B
  B.Nonempty ∧ ∃ a b : ℕ, a+b ≤ 2*D ∧
    (∀ v∈B,(A.filter (G.Adj v)).card ≤ a) ∧
    ∀ U⊆A, (∀ u∈U, ∀ v∈U, u≠v → ¬G.Adj u v ∧ part u≠part v) →
      (B.filter (fun v => ∃ u∈U,G.Adj v u)).card ≤ b)
  · exact color V G (2*D) (by omega) part S hparts h
  · exact rest V G D hD hdeg part S hsize hparts hmin hcut h

end OMA.R_opg_strong_colorability_R2_H2_R1
