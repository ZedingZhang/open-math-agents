import Mathlib

/-!
# Maximum number of triangle-rainbow edge colorings of a plane triangulation

Source: https://mathoverflow.net/questions/85105
Author's follow-up giving the proposed exact maximum: https://mathoverflow.net/questions/104722
Credit: @ZedingZhang

The three edge colors are distinct around each triangular face, as Brin clarifies in
comment 218956. Only global color permutations act on the colorings. The triangulation
retains its vertices and edges when counting them.

We use the graph convention in the question: the triangle is a plane graph with two
triangular faces. A connected simple planar graph on n≥3 vertices is a plane
triangulation precisely at 3n-6 edges. For n≥5 a simple plane triangulation has all
3-cycles facial precisely when deleting up to three vertices leaves it preconnected.
For the triangle and tetrahedron the same deletion test holds. The finite straight-line
drawing predicate uses Fáry's characterization of planar graphs.

At n=5 no graph qualifies. Deleting the other three vertices would force every
pair to be adjacent, giving 10 edges. A five-vertex triangulation has 9 edges.
Brin's follow-up starts its Jacobsthal formula at 5. The maximum exists from 6 onward, in
addition to the triangle and tetrahedron. The statement asks only about the largest
count in the original question.
-/
namespace OMA.S_mo_85105

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def hasDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n → Plane, Function.Injective f ∧
    (∀ u v, G.Adj u v → ∀ w, f w ∈ segment ℝ (f u) (f v) → w=u ∨ w=v) ∧
    (∀ u v u' v', G.Adj u v → G.Adj u' v' → u≠u' → u≠v' → v≠u' → v≠v' →
      Disjoint (segment ℝ (f u) (f v)) (segment ℝ (f u') (f v')))

def admissible {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3≤n ∧ hasDrawing G ∧ G.Connected ∧ Nat.card G.edgeSet=3*n-6 ∧
    ∀ S : Finset (Fin n), S.card≤3 →
      (G.induce {v : Fin n | v∉S}).Preconnected

def rainbow {n : ℕ} (G : SimpleGraph (Fin n)) (c : G.edgeSet → Fin 3) : Prop :=
  ∀ u v w (huv : G.Adj u v) (hvw : G.Adj v w) (hwu : G.Adj w u),
    c ⟨s(u,v),huv⟩ ≠ c ⟨s(v,w),hvw⟩ ∧
    c ⟨s(v,w),hvw⟩ ≠ c ⟨s(w,u),hwu⟩ ∧
    c ⟨s(w,u),hwu⟩ ≠ c ⟨s(u,v),huv⟩

def colorRel {n : ℕ} (G : SimpleGraph (Fin n)) : Setoid {c // rainbow G c} where
  r c d := ∃ σ : Equiv.Perm (Fin 3), ∀ e, σ (c.val e)=d.val e
  iseqv := {
    refl := fun _ => ⟨Equiv.refl _, fun _ => rfl⟩
    symm := by
      rintro _ _ ⟨σ,h⟩
      exact ⟨σ.symm,fun e => by rw [←h e,Equiv.symm_apply_apply]⟩
    trans := by
      rintro _ _ _ ⟨σ,h⟩ ⟨τ,g⟩
      exact ⟨σ.trans τ,fun e => (congrArg τ (h e)).trans (g e)⟩ }

def counts (n : ℕ) : Set ℕ :=
  {a | ∃ G : SimpleGraph (Fin n), admissible G ∧ Nat.card (Quotient (colorRel G))=a}

def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => jacobsthal (n+1) + 2*jacobsthal n

theorem main :
    (∀ n : ℕ, n<3 → counts n=∅) ∧ IsGreatest (counts 3) 1 ∧
    IsGreatest (counts 4) 1 ∧ counts 5=∅ ∧
    ∀ n : ℕ, 6≤n → IsGreatest (counts n)
      (jacobsthal (n-3) + if Even n then 1 else 0) := by
  sorry

end OMA.S_mo_85105
