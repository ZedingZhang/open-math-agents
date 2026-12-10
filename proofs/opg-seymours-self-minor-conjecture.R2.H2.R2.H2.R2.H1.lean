import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R2
import Mathlib

/-! Proper self-minors by contracting parallel rays across dominating interfaces.
The finite-width construction is in reduction R2.H2.R2. The related bad
sequence alternative for single-bridge decompositions appears in PR 216352.
Here the rails, the exterior boundary and the set of interface types may all be infinite. -/
namespace SeymourStrip
open OMA.S_opg_seymours_self_minor_conjecture

theorem recurrent {r : ℕ → ℕ → Prop} (wqo : WellQuasiOrdered r) :
    ∃ N, ∀ n ≥ N, ∀ K, ∃ m ≥ K, r n m := by
  classical
  by_contra! bad
  choose pick lower cutoff avoid using bad
  let b : ℕ → ℕ := Nat.rec 0 (fun _ old => max (old+1) (cutoff old))
  have next (i) : b (i+1) = max (b i+1) (cutoff (b i)) := rfl
  have mono : StrictMono b := strictMono_nat_of_lt_succ (fun i => by
    rw [next]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..))
  obtain ⟨i,j,hij,h⟩ := wqo (fun i => pick (b i))
  apply avoid (b i) (pick (b j)) _ h
  have hcut : cutoff (b i) ≤ b (i+1) := by rw [next]; exact le_max_right .. 
  exact hcut.trans ((mono.monotone hij).trans (lower (b j)))

/-- A well-quasi-order allows each interface to be stretched to a later
dominating interface while preserving an arbitrarily long specified prefix. -/
theorem stretch {r : ℕ → ℕ → Prop} (refl : ∀ n, r n n) (wqo : WellQuasiOrdered r) (A : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n ≤ A, f n = n) ∧
      (∀ n, r n (f n)) ∧ ∃ n, f n+1 < f (n+1) := by
  classical
  obtain ⟨C,tail⟩ := recurrent wqo
  let N := max A C
  have recur {n : ℕ} (hn : N < n) (K : ℕ) : ∃ m ≥ K, r n m :=
    tail n ((Nat.le_max_right ..).trans hn.le) K
  let f : ℕ → ℕ := fun n => Nat.rec 0 (fun j last =>
    if h : N < j+1 then Nat.find (recur h (last+2)) else j+1) n
  have next (n : ℕ) : f (n+1) =
      if h : N < n+1 then Nat.find (recur h (f n+2)) else n+1 := rfl
  have unchanged {n : ℕ} (hn : n ≤ N) : f n = n := by
    cases n with
    | zero => rfl
    | succ n => rw [next,dif_neg (by omega)]
  have gap {n : ℕ} (hn : N<n+1) : f n+2 ≤ f (n+1) := by
    rw [next,dif_pos hn]
    exact (Nat.find_spec (recur hn (f n+2))).1
  refine ⟨f,strictMono_nat_of_lt_succ (fun n => ?_),fun n hn =>
    unchanged (hn.trans (Nat.le_max_left ..)),?_,N,by have h := gap (Nat.lt_succ_self N); omega⟩
  · by_cases h : N<n+1
    · have := gap h
      omega
    · rw [unchanged (by omega : n≤N),unchanged (by omega : n+1≤N)]
      omega
  · intro n
    cases n with
    | zero => exact refl 0
    | succ n =>
      by_cases h : N < n+1
      · rw [next,dif_pos h]
        exact (Nat.find_spec (recur h (f n+2))).2
      · rw [unchanged (by omega : n+1≤N)]
        exact refl _

variable {V ι : Type*}

def dominates (G : SimpleGraph V) (v : ι × ℕ ↪ V) (n m : ℕ) : Prop :=
  (∀ i j, G.Adj (v (i,n)) (v (j,n)) → G.Adj (v (i,m)) (v (j,m))) ∧
  (∀ i j, G.Adj (v (i,n)) (v (j,n+1)) → G.Adj (v (i,m)) (v (j,m+1))) ∧
  (∀ i y, y ∉ Set.range v → G.Adj (v (i,n)) y → G.Adj (v (i,m)) y)

private def lo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n+1

private theorem lo_le {f : ℕ → ℕ} (hf : StrictMono f) (n : ℕ) : lo f n ≤ f n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact hf (Nat.lt_succ_self n)

private theorem separate {f : ℕ → ℕ} (hf : StrictMono f) {n m : ℕ} (h : n < m) :
    f n < lo f m := by
  cases m with
  | zero => omega
  | succ m => exact Nat.lt_succ_of_le (hf.monotone (by omega))

private def cell (v : ι × ℕ ↪ V) (f : ℕ → ℕ) (u : V) : Set V :=
  {w | (u ∉ Set.range v ∧ w=u) ∨ ∃ i n k, u=v (i,n) ∧ lo f n≤k ∧ k≤f n ∧ w=v (i,k)}

private theorem off_cell (v : ι × ℕ ↪ V) (f : ℕ → ℕ) {u : V} (hu : u ∉ Set.range v) :
    cell v f u = {u} := by
  ext w
  constructor
  · rintro (⟨_,hw⟩|⟨i,n,k,rfl,_,_,_⟩)
    · exact hw
    · exact False.elim (hu ⟨_,rfl⟩)
  · intro h
    exact Or.inl ⟨hu,h⟩

private theorem on_cell (v : ι × ℕ ↪ V) (f : ℕ → ℕ) (i : ι) (n : ℕ) (w : V) :
    w ∈ cell v f (v (i,n)) ↔ ∃ k, lo f n≤k ∧ k≤f n ∧ w=v (i,k) := by
  constructor
  · rintro (⟨h,_⟩|⟨j,m,k,h,low,high,hw⟩)
    · exact False.elim (h ⟨_,rfl⟩)
    · have pair := v.injective h
      cases pair
      exact ⟨k,low,high,hw⟩
  · rintro ⟨k,low,high,hw⟩
    exact Or.inr ⟨i,n,k,rfl,low,high,hw⟩

private theorem cells_disjoint (v : ι × ℕ ↪ V) {f : ℕ → ℕ} (hf : StrictMono f) :
    Pairwise fun u w => Disjoint (cell v f u) (cell v f w) := by
  intro u w hne
  apply Set.disjoint_left.mpr
  intro z hu hw
  rcases hu with ⟨outside,rfl⟩|⟨i,n,k,rfl,lk,hk,rfl⟩
  · rcases hw with ⟨_,he⟩|⟨j,m,t,_,_,_,he⟩
    · exact hne he
    · exact outside ⟨_,he.symm⟩
  · rcases hw with ⟨outside,he⟩|⟨j,m,t,rfl,lt,ht,he⟩
    · exact outside ⟨_,he⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.injective he)
      have eq : n=m := by
        rcases lt_trichotomy n m with h|h|h
        · have := separate hf h
          omega
        · exact h
        · have := separate hf h
          omega
      subst m
      exact hne rfl

private theorem cells_connected (G : SimpleGraph V) (v : ι × ℕ ↪ V)
    (rail : ∀ i n, G.Adj (v (i,n)) (v (i,n+1))) {f : ℕ → ℕ} (hf : StrictMono f) (u : V) :
    (G.induce (cell v f u)).Connected := by
  classical
  by_cases hu : u ∈ Set.range v
  · obtain ⟨⟨i,n⟩,rfl⟩ := hu
    let H := G.induce (cell v f (v (i,n)))
    let pt (k : ℕ) (hl : lo f n≤k) (hr : k≤f n) : cell v f (v (i,n)) :=
      ⟨v (i,k),(on_cell ..).mpr ⟨k,hl,hr,rfl⟩⟩
    let first := pt (lo f n) le_rfl (lo_le hf n)
    have path (k : ℕ) (hl : lo f n≤k) (hr : k≤f n) : H.Reachable first (pt k hl hr) := by
      induction k,hl using Nat.le_induction with
      | base => exact SimpleGraph.Reachable.refl _
      | succ k hk ih =>
        have hprev : k≤f n := by omega
        have edge : H.Adj (pt k hk hprev) (pt (k+1) (by omega) hr) := rail i k
        exact (ih hprev).trans edge.reachable
    have all (z : cell v f (v (i,n))) : H.Reachable first z := by
      obtain ⟨k,lk,hk,he⟩ := (on_cell ..).mp z.2
      exact (show pt k lk hk = z from Subtype.ext he.symm) ▸ path k lk hk
    exact H.connected_iff_exists_forall_reachable.mpr ⟨first,all⟩
  · rw [off_cell v f hu]
    exact SimpleGraph.Connected.of_subsingleton

/-- The rail set and the exterior may have arbitrary cardinality. Horizontal
edges, forward diagonal edges and exterior attachments are compared by inclusion. -/
theorem model [Nonempty ι] (G : SimpleGraph V) (v : ι × ℕ ↪ V)
    (rail : ∀ i n, G.Adj (v (i,n)) (v (i,n+1)))
    (band : ∀ i j n m, G.Adj (v (i,n)) (v (j,m)) → m ≤ n+1)
    (wqo : WellQuasiOrdered (dominates G v)) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  obtain ⟨f,hf,_,matchLayer,N,gap⟩ := stretch
    (fun n => (show dominates G v n n from ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ _ h => h⟩))
    wqo 0
  let B := cell v f
  have last (i n) : v (i,f n) ∈ B (v (i,n)) :=
    (on_cell ..).mpr ⟨f n,lo_le hf n,le_rfl,rfl⟩
  have first (i n) : v (i,lo f n) ∈ B (v (i,n)) :=
    (on_cell ..).mpr ⟨lo f n,le_rfl,lo_le hf n,rfl⟩
  have ordered (i j n m) (hn : n ≤ m) (edge : G.Adj (v (i,n)) (v (j,m))) :
      ∃ x ∈ B (v (i,n)), ∃ y ∈ B (v (j,m)), G.Adj x y := by
    have near := band i j n m edge
    rcases (show m=n ∨ m=n+1 by omega) with he|he
    · subst m
      exact ⟨_,last i n,_,last j n,(matchLayer n).1 i j edge⟩
    · subst m
      exact ⟨_,last i n,_,first j (n+1),(matchLayer n).2.1 i j edge⟩
  refine ⟨B,⟨cells_connected G v rail hf,cells_disjoint v hf,?_⟩,Or.inr (Or.inl ?_)⟩
  · intro u w edge
    by_cases hu : u ∈ Set.range v <;> by_cases hw : w ∈ Set.range v
    · obtain ⟨⟨i,n⟩,rfl⟩ := hu
      obtain ⟨⟨j,m⟩,rfl⟩ := hw
      rcases le_total n m with h|h
      · exact ordered i j n m h edge
      · obtain ⟨y,hy,x,hx,hxy⟩ := ordered j i m n h edge.symm
        exact ⟨x,hx,y,hy,hxy.symm⟩
    · obtain ⟨⟨i,n⟩,rfl⟩ := hu
      exact ⟨_,last i n,w,Or.inl ⟨hw,rfl⟩,(matchLayer n).2.2 i w hw edge⟩
    · obtain ⟨⟨j,m⟩,rfl⟩ := hw
      exact ⟨u,Or.inl ⟨hu,rfl⟩,_,last j m,((matchLayer m).2.2 j u hu edge.symm).symm⟩
    · exact ⟨u,Or.inl ⟨hu,rfl⟩,w,Or.inl ⟨hw,rfl⟩,edge⟩
  · let i : ι := Classical.arbitrary ι
    refine ⟨v (i,N+1),_,first i (N+1),_,last i (N+1),?_⟩
    intro he
    have equality : f N+1 = f (N+1) := congrArg Prod.snd (v.injective he)
    omega


end SeymourStrip

-- Credit: @ZedingZhang
theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R2_H2_R2.H1 := by
  intro V I unused G p rails band
  exact SeymourStrip.model G p rails band
