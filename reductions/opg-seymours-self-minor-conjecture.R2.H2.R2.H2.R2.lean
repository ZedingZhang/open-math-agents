import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2
import Mathlib

namespace SeymourObstruction

private def bad (r : ℕ → ℕ → Prop) : Prop :=
  ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ i j, i < j → ¬ r (b i) (b j)

private theorem bad_of_failure {r : ℕ → ℕ → Prop} (refl : ∀ n, r n n)
    (no : ¬ WellQuasiOrdered r) : bad r := by
  unfold WellQuasiOrdered at no
  push Not at no
  obtain ⟨s,hs⟩ := no
  obtain ⟨g,hg⟩ := (wellQuasiOrdered_le (α:=ℕ)).exists_monotone_subseq s
  refine ⟨fun n => s (g n),fun i j lt => ?_,fun i j lt => hs _ _ (g.strictMono lt)⟩
  apply lt_of_le_of_ne (hg _ _ lt.le)
  intro he
  exact hs _ _ (g.strictMono lt) (he ▸ refl _)

private theorem combine {r s t : ℕ → ℕ → Prop} [IsPreorder ℕ r] [IsPreorder ℕ s]
    (hr : WellQuasiOrdered r) (hs : WellQuasiOrdered s) (ht : WellQuasiOrdered t) :
    WellQuasiOrdered (fun i j => r i j ∧ s i j ∧ t i j) := by
  intro a
  obtain ⟨g,hg⟩ := hr.exists_monotone_subseq a
  obtain ⟨h,hh⟩ := hs.exists_monotone_subseq (fun k => a (g k))
  obtain ⟨i,j,hij,hrel⟩ := ht (fun k => a (g (h k)))
  exact ⟨g (h i),g (h j),g.strictMono (h.strictMono hij),
    hg _ _ (h.strictMono hij).le,hh _ _ hij.le,hrel⟩

variable {V I : Type*}

private def inner (G : SimpleGraph V) (p : I × ℕ ↪ V) (n m : ℕ) :=
  ∀ i j, G.Adj (p (i,n)) (p (j,n)) → G.Adj (p (i,m)) (p (j,m))
private def across (G : SimpleGraph V) (p : I × ℕ ↪ V) (n m : ℕ) :=
  ∀ i j, G.Adj (p (i,n)) (p (j,n+1)) → G.Adj (p (i,m)) (p (j,m+1))
private def outside (G : SimpleGraph V) (p : I × ℕ ↪ V) (n m : ℕ) :=
  ∀ i y, y ∉ Set.range p → G.Adj (p (i,n)) y → G.Adj (p (i,m)) y

theorem obstruction (G : SimpleGraph V) (p : I × ℕ ↪ V)
    (fail : ¬ WellQuasiOrdered (fun n m => inner G p n m ∧ across G p n m ∧ outside G p n m)) :
    bad (inner G p) ∨ bad (across G p) ∨ bad (outside G p) := by
  letI : IsPreorder ℕ (inner G p) := {
    refl := fun _ _ _ h => h
    trans := fun _ _ _ a b i j h => b i j (a i j h) }
  letI : IsPreorder ℕ (across G p) := {
    refl := fun _ _ _ h => h
    trans := fun _ _ _ a b i j h => b i j (a i j h) }
  by_cases a : WellQuasiOrdered (inner G p)
  · by_cases b : WellQuasiOrdered (across G p)
    · exact Or.inr (Or.inr (bad_of_failure (fun _ _ _ _ h => h) (fun c => fail (combine a b c))))
    · exact Or.inr (Or.inl (bad_of_failure (fun _ _ _ h => h) b))
  · exact Or.inl (bad_of_failure (fun _ _ _ h => h) a)

end SeymourObstruction


-- Credit: @ZedingZhang
namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R2
open OMA.S_opg_seymours_self_minor_conjecture

/-- An arbitrary number of parallel rays can be contracted simultaneously if
their three interface relations are jointly well-quasi-ordered by inclusion. -/
def H1 : Prop := ∀ (V I : Type) [Nonempty I] (G : SimpleGraph V) (p : I × ℕ ↪ V),
  (∀ i n, G.Adj (p (i,n)) (p (i,n+1))) →
  (∀ i j n m, G.Adj (p (i,n)) (p (j,m)) → m ≤ n+1) →
  let inner (n m : ℕ) := ∀ i j, G.Adj (p (i,n)) (p (j,n)) → G.Adj (p (i,m)) (p (j,m))
  let across (n m : ℕ) := ∀ i j, G.Adj (p (i,n)) (p (j,n+1)) → G.Adj (p (i,m)) (p (j,m+1))
  let outside (n m : ℕ) := ∀ i y, y ∉ Set.range p → G.Adj (p (i,n)) y → G.Adj (p (i,m)) y
  WellQuasiOrdered (fun n m => inner n m ∧ across n m ∧ outside n m) →
  ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

/-- In a residual graph each rail chart has an increasing sequence with missing
edges in a single fixed class: horizontal, forward, or exterior. -/
def H2 : Prop := ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    G.Connected → (∃ r : ℕ ↪ V, ∀ n, G.Adj (r n) (r (n+1))) →
    (∀ (F : Finset V) (k : ℕ),
      {C : (G.induce ((F : Set V)ᶜ)).ConnectedComponent |
        Nonempty (Fin (k+1) ≃ C.supp)}.Finite) →
    (¬ ∃ (k : ℕ) (p : ℕ × Fin (k+1) ↪ V) (F : Finset V),
      (∀ n a, G.Adj (p (n,a)) (p (n+1,a))) ∧
      (∀ i j a d, G.Adj (p (i,a)) (p (j,d)) → j ≤ i+1) ∧
      (∀ i a y, y ∉ Set.range p → G.Adj (p (i+1,a)) y → y ∈ F)) →
    (∀ (I : Type) [Nonempty I] (p : I × ℕ ↪ V),
  (∀ i n, G.Adj (p (i,n)) (p (i,n+1))) →
  (∀ i j n m, G.Adj (p (i,n)) (p (j,m)) → m ≤ n+1) →
  let inner (n m : ℕ) := ∀ i j, G.Adj (p (i,n)) (p (j,n)) → G.Adj (p (i,m)) (p (j,m))
  let across (n m : ℕ) := ∀ i j, G.Adj (p (i,n)) (p (j,n+1)) → G.Adj (p (i,m)) (p (j,m+1))
  let outside (n m : ℕ) := ∀ i y, y ∉ Set.range p → G.Adj (p (i,n)) y → G.Adj (p (i,m)) y
  let bad (r : ℕ → ℕ → Prop) :=
    ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ i j, i < j → ¬ r (b i) (b j)
  bad inner ∨ bad across ∨ bad outside) →
  ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2.H2 := by
  intro assemble residual V _ _ G connected ray pieces finiteStrip
  classical
  by_contra missing
  apply missing
  apply residual V G connected ray pieces finiteStrip
  intro I _ p rails band
  exact SeymourObstruction.obstruction G p (fun good => missing (assemble V I G p rails band good))

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R2
