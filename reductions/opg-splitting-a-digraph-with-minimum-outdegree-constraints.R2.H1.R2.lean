import OMAReductions.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2

/-!
# Hereditary concentration in the splitting problem
Credit: @ZedingZhang

If no split is possible, *every* nonempty induced subgraph contains
disjoint sets A and B with |A| > (2^32 - 1) |B|. Every vertex of A has
at most 63 outgoing arcs within the subgraph that miss B. In particular,
in a subgraph of minimum outdegree d ≥ 64, at least d - 63 targets must
be in B. For sparse subgraphs B may be empty.

Indeed, if a subgraph lacks this concentration, we can choose 64
distinct neighbours per vertex, with no neighbour chosen by more than
64 times 2^32 vertices. At each stage use Hall with 2^32 copies per target,
excluding the previously chosen neighbours from each list. A deficient
family of lists gives B as their union and A as their senders outside B.
H1 then colours the lists. This works without any bound on indegrees
in the original graph.

H2 asks only for packing inside the remaining class. We give it a
smallest core P, an incoming tight pair at every vertex of P, and
peeling orders both off P and after every one-vertex deletion in P.
All these conditions are proved here for a hypothetical counterexample.
-/

namespace OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2_H1_R2

open Finset

/-- This restricted finite colouring lemma follows from the symmetric
Lovász local lemma. It is a numerical specialization of the already
checked R1.H2 of the original problem, with uniformity 64 and maximum
incidence 64 times 2^32. It is kept explicit because proofs from other
submissions are not imports. -/
def H1 : Prop :=
  ∀ (V I : Type) [Fintype V] [Fintype I] [DecidableEq V] (U : I → Finset V),
    (∀ i, (U i).card = 64) →
    (∀ v, (univ.filter fun i => v ∈ U i).card ≤ 64 * 4294967296) →
    ∃ A : Finset V, ∀ i, 2 ≤ (A ∩ U i).card ∧ 2 ≤ (Aᶜ ∩ U i).card

/-- The remaining packing question on hereditarily concentrated digraphs.
A core is a nonempty vertex set of internal minimum outdegree two.
Only a single smallest core P and orders relative to that P are assumed. -/
def H2 : Prop :=
  ∃ d : ℕ, 64 ≤ d ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) →
    (∀ v, d ≤ (univ.filter (D.Adj v)).card) →
    (∀ S : Finset V, S.Nonempty →
      ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
        B.card * 4294967295 < A.card ∧
        ∀ x ∈ A, ((S \ B).filter (D.Adj x)).card < 64) →
    ∀ P : Finset V, P.Nonempty → d ≤ P.card + 1 →
    (∀ v ∈ P, 2 ≤ (P.filter (D.Adj v)).card) →
    (∀ Q : Finset V, Q.Nonempty → Q.card < P.card →
      ∃ v ∈ Q, (Q.filter (D.Adj v)).card < 2) →
    (∀ w ∈ P, ∃ v ∈ P, D.Adj v w ∧ (P.filter (D.Adj v)).card = 2) →
    (∀ w ∈ P, ∃ r : V → ℕ, ∀ v ∈ P.erase w,
      ((P.erase w).filter fun u => D.Adj v u ∧ r v ≤ r u).card < 2) →
    (∃ r : V → ℕ, ∀ v ∈ Pᶜ, (Pᶜ.filter fun u => D.Adj v u ∧ r v ≤ r u).card < 2) →
    ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
      (∀ v ∈ X, 2 ≤ (X.filter (D.Adj v)).card) ∧
      (∀ v ∈ Y, 2 ≤ (Y.filter (D.Adj v)).card)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/opg-splitting-a-digraph-with-minimum-outdegree-constraints.R1.lean#L90-L140 (via LTS Wiki)
lemma partition_of_disjoint_cores {V : Type} [Fintype V] [DecidableEq V]
    (d : ℕ) (D : Digraph V) [DecidableRel D.Adj]
    (hmin : ∀ v, 2 * d ≤ (Finset.univ.filter (fun w => D.Adj v w)).card)
    (P Q : Finset V) (hp : P.Nonempty) (hq : Q.Nonempty) (hpq : Disjoint P Q)
    (coreP : ∀ v ∈ P, d ≤ (P.filter (fun w => D.Adj v w)).card)
    (coreQ : ∀ v ∈ Q, d ≤ (Q.filter (fun w => D.Adj v w)).card) :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card) := by
  classical
  let family := Finset.univ.filter (fun A : Finset V =>
    P ⊆ A ∧ Disjoint A Q ∧ ∀ v ∈ A, d ≤ (A.filter (D.Adj v)).card)
  have hstart : P ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hpq, coreP⟩
  obtain ⟨A, hA, hmax⟩ := family.exists_max_image Finset.card ⟨P, hstart⟩
  obtain ⟨hPA, hAQ, hcore⟩ := (Finset.mem_filter.mp hA).2
  have hQB : Q ⊆ Aᶜ := fun v hv => Finset.mem_compl.mpr fun hin =>
    Finset.disjoint_left.mp hAQ hin hv
  have mono (v : V) {X Y : Finset V} (hXY : X ⊆ Y) :
      (X.filter (D.Adj v)).card ≤ (Y.filter (D.Adj v)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hXY)
  refine ⟨A, hp.mono hPA, hq.mono hQB, hcore, ?_⟩
  intro v hv
  by_cases hvQ : v ∈ Q
  · exact (coreQ v hvQ).trans (mono v hQB)
  have hvA := Finset.mem_compl.mp hv
  have hfew : (A.filter (D.Adj v)).card < d := by
    by_contra! henough
    have hinc : A ⊆ insert v A := Finset.subset_insert _ _
    have hnew : insert v A ∈ family := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPA.trans hinc, ?_, ?_⟩
      · refine Finset.disjoint_left.mpr ?_
        intro x hx hxQ
        rcases Finset.mem_insert.mp hx with rfl | hA'
        · exact hvQ hxQ
        · exact Finset.disjoint_left.mp hAQ hA' hxQ
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hin
        · exact henough.trans (mono _ hinc)
        · exact (hcore _ hin).trans (mono _ hinc)
    have hcard := hmax (insert v A) hnew
    rw [Finset.card_insert_of_notMem hvA] at hcard
    omega
  have hdisj : Disjoint (A.filter (D.Adj v)) (Aᶜ.filter (D.Adj v)) := by
    refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    exact Finset.mem_compl.mp (Finset.mem_filter.mp hw').1 (Finset.mem_filter.mp hw).1
  have hsum : (A.filter (D.Adj v)).card + (Aᶜ.filter (D.Adj v)).card =
      (Finset.univ.filter (D.Adj v)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, Finset.union_compl]
  have combine {i j t : ℕ} (hi : i < d) (ht : 2 * d ≤ t) (hs : i + j = t) : d ≤ j := by
    omega
  exact combine hfew (hmin v) hsum

/-- Successive applications of Hall with L copies of each target.
Every row gets k distinct representatives. Global use of a column is at
most k times L, even when the original column has unbounded incidence. -/
lemma thin {V I : Type} [Fintype I] [DecidableEq V] (N : I → Finset V) (k L : ℕ)
    (robust : ∀ C : I → Finset V, (∀ i, (C i).card < k) → ∀ X : Finset I,
      X.card ≤ (X.biUnion fun i => N i \ C i).card * L) :
    ∃ U : I → Finset V, (∀ i, U i ⊆ N i) ∧ (∀ i, (U i).card = k) ∧
      ∀ v, (univ.filter fun i => v ∈ U i).card ≤ k * L := by
  classical
  induction k with
  | zero => exact ⟨fun _ => ∅,fun _ => empty_subset _,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨C,sub,size,bound⟩ := ih fun T h =>
      robust T (fun i => (h i).trans (Nat.lt_succ_self k))
    let E (i : I) := (N i \ C i) ×ˢ (univ : Finset (Fin L))
    have hall (X : Finset I) : X.card ≤ (X.biUnion E).card := by
      have eq : X.biUnion E =
          (X.biUnion fun i => N i \ C i) ×ˢ (univ : Finset (Fin L)) := by
        ext p
        simp [E]
      rw [eq,card_product,card_univ,Fintype.card_fin]
      exact robust C (fun i => by rw [size]; exact Nat.lt_succ_self _) X
    obtain ⟨f,hf,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' E).mp hall
    have fresh (i : I) : (f i).1 ∈ N i ∧ (f i).1 ∉ C i :=
      mem_sdiff.mp (mem_product.mp (hmem i)).1
    refine ⟨fun i => insert (f i).1 (C i), fun i => insert_subset (fresh i).1 (sub i),
      fun i => (card_insert_of_notMem (fresh i).2).trans (congrArg Nat.succ (size i)),?_⟩
    intro v
    let X := univ.filter fun i => (f i).1 = v
    have few : X.card ≤ L := by
      rw [← Fintype.card_fin L, ← card_univ]
      apply card_le_card_of_injOn (fun i => (f i).2) (fun i _ => mem_univ _)
      intro i hi j hj e
      exact hf (Prod.ext (((mem_filter.mp hi).2).trans ((mem_filter.mp hj).2.symm)) e)
    have incl : (univ.filter fun i => v ∈ insert (f i).1 (C i)) ⊆
        (univ.filter fun i => v ∈ C i) ∪ X := by
      intro i hi
      rcases mem_insert.mp (mem_filter.mp hi).2 with h | h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [Nat.succ_mul]
    exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add (bound v) few))

/-- Unless every induced subgraph has a concentration of nearly all of
the arcs from many senders into a small, disjoint set, two disjoint cores
can be found inside one such subgraph. -/
lemma concentrate (color : H1) {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj]
    (blocked : ∀ X Y : Finset V, X.Nonempty → Y.Nonempty → Disjoint X Y →
      (∀ v ∈ X, 2 ≤ (X.filter (D.Adj v)).card) →
      (∀ v ∈ Y, 2 ≤ (Y.filter (D.Adj v)).card) → False)
    (S : Finset V) (ne : S.Nonempty) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      B.card * 4294967295 < A.card ∧
      ∀ x ∈ A, ((S \ B).filter (D.Adj x)).card < 64 := by
  classical
  by_contra no
  let N (i : S) := S.filter (D.Adj i.val)
  have robust : ∀ C : S → Finset V, (∀ i, (C i).card < 64) → ∀ X : Finset S,
      X.card ≤ (X.biUnion fun i => N i \ C i).card * 4294967296 := by
    intro C hC X
    let B := X.biUnion fun i => N i \ C i
    let U := X.image (fun i => i.val)
    have us : U ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    have bs : B ⊆ S := by
      intro y hy
      obtain ⟨i,_,ht⟩ := mem_biUnion.mp hy
      exact (mem_filter.mp (mem_sdiff.mp ht).1).1
    by_contra! bad
    change B.card * 4294967296 < X.card at bad
    have eq : U.card = X.card := card_image_of_injective _ Subtype.val_injective
    have large : B.card * 4294967295 < (U \ B).card := by
      have b := card_le_card_sdiff_add_card (s := U) (t := B)
      rw [← eq, show 4294967296 = 4294967295 + 1 by rfl, Nat.mul_succ] at bad
      exact Nat.lt_of_add_lt_add_right (lt_of_lt_of_le bad b)
    refine no ⟨U \ B,B,sdiff_subset.trans us,bs,
      disjoint_left.mpr (fun _ h => (mem_sdiff.mp h).2),large,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
    apply lt_of_le_of_lt _ (hC i)
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    obtain ⟨ys,yb⟩ := mem_sdiff.mp hy
    by_contra yn
    exact yb (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨mem_filter.mpr ⟨ys,hxy⟩,yn⟩⟩)
  obtain ⟨U,sub,size,bound⟩ := thin N 64 4294967296 robust
  obtain ⟨A,hA⟩ := color V S U size bound
  have good (B : Finset V) (hb : ∀ i, 2 ≤ (B ∩ U i).card) :
      (S ∩ B).Nonempty ∧ ∀ v ∈ S ∩ B, 2 ≤ ((S ∩ B).filter (D.Adj v)).card := by
    have keep (i : S) : 2 ≤ ((S ∩ B).filter (D.Adj i.val)).card := by
      apply (hb i).trans
      apply card_le_card
      intro x hx
      obtain ⟨xb,xu⟩ := mem_inter.mp hx
      obtain ⟨xs,ha⟩ := mem_filter.mp (sub i xu)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨xs,xb⟩,ha⟩
    obtain ⟨v,hv⟩ := ne
    exact ⟨(card_pos.mp ((show 0 < 2 by decide).trans_le (keep ⟨v,hv⟩))).mono
      (filter_subset _ _),fun u hu => keep ⟨u,(mem_inter.mp hu).1⟩⟩
  obtain ⟨p,hp⟩ := good A (fun i => (hA i).1)
  obtain ⟨q,hq⟩ := good Aᶜ (fun i => (hA i).2)
  exact blocked _ _ p q (disjoint_left.mpr fun _ x y =>
    mem_compl.mp (mem_inter.mp y).2 (mem_inter.mp x).2) hp hq

/-- Every vertex of a minimal core belongs to a tight pair of out-neighbours. -/
lemma critical_pair {V : Type} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (P : Finset V) (core : ∀ u ∈ P, 2 ≤ (P.filter (D.Adj u)).card)
    (hmin : ∀ A : Finset V, A ⊂ P → A.Nonempty → ∃ v ∈ A, (A.filter (D.Adj v)).card < 2)
    (w : V) (hw : w ∈ P) (hl : ¬ D.Adj w w) :
    ∃ v ∈ P, D.Adj v w ∧ (P.filter (D.Adj v)).card = 2 := by
  have h : (P.erase w).Nonempty := by
    obtain ⟨v,hv⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le (core w hw))
    obtain ⟨hp,ha⟩ := mem_filter.mp hv
    exact ⟨v,mem_erase.mpr ⟨fun e => hl (e ▸ ha),hp⟩⟩
  obtain ⟨v,hv,small⟩ := hmin _ (erase_ssubset hw) h
  have vp := (mem_erase.mp hv).2
  have big := core v vp
  rw [filter_erase] at small
  have hw' : w ∈ P.filter (D.Adj v) := by
    by_contra h'
    rw [erase_eq_of_notMem h'] at small
    omega
  rw [card_erase_of_mem hw'] at small
  exact ⟨v,vp,(mem_filter.mp hw').2,by omega⟩

/-- An order with at most one forward arc per vertex. -/
lemma peel {V : Type} [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (T : Finset V)
    (h : ∀ A : Finset V, A ⊆ T → A.Nonempty → ∃ v ∈ A, (A.filter (D.Adj v)).card < 2) :
    ∃ r : V → ℕ, ∀ v ∈ T, (T.filter fun u => D.Adj v u ∧ r v ≤ r u).card < 2 := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · obtain ⟨x,hx,small⟩ := h T (Subset.refl _) ne
      obtain ⟨r,hr⟩ := ih _ (erase_ssubset hx) fun A sub => h A (sub.trans (erase_subset _ _))
      let f (v : V) := if v = x then 0 else r v + 1
      refine ⟨f,?_⟩
      intro v hv
      by_cases vx : v = x
      · subst v
        exact lt_of_le_of_lt (card_le_card fun u hu =>
          mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩) small
      · refine lt_of_le_of_lt (card_le_card ?_) (hr v (mem_erase.mpr ⟨vx,hv⟩))
        intro u hu
        obtain ⟨ut,adj,le⟩ := mem_filter.mp hu
        have ux : u ≠ x := by
          intro e
          simp [f,vx,e] at le
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨ux,ut⟩,adj,by simpa [f,vx,ux] using le⟩
    · exact ⟨fun _ => 0,fun v hv => (ne ⟨v,hv⟩).elim⟩

theorem main : H1 → H2 →
    OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2.H1 := by
  classical
  rintro color ⟨d,hd,pack⟩
  refine ⟨d,?_⟩
  intro V _ _ _ D _ hl hdeg
  by_contra no
  have blocked : ∀ X Y : Finset V, X.Nonempty → Y.Nonempty → Disjoint X Y →
      (∀ v ∈ X, 2 ≤ (X.filter (D.Adj v)).card) →
      (∀ v ∈ Y, 2 ≤ (Y.filter (D.Adj v)).card) → False := by
    intro X Y hx hy hxy dX dY
    exact no (partition_of_disjoint_cores 2 D (fun v => (show 2 * 2 ≤ d by omega).trans
      (hdeg v)) X Y hx hy hxy dX dY)
  let family : Finset (Finset V) :=
    univ.filter fun P => P.Nonempty ∧ ∀ v ∈ P, 2 ≤ (P.filter (D.Adj v)).card
  have full : univ ∈ family := mem_filter.mpr ⟨mem_univ _,univ_nonempty,
    fun v _ => (show 2 ≤ d by omega).trans (hdeg v)⟩
  obtain ⟨P,hP,least⟩ := family.exists_min_image card ⟨_,full⟩
  obtain ⟨ne,core⟩ := (mem_filter.mp hP).2
  have smaller (Q : Finset V) (nq : Q.Nonempty) (size : Q.card < P.card) :
      ∃ v ∈ Q, (Q.filter (D.Adj v)).card < 2 := by
    by_contra! h
    exact size.not_ge (least Q (mem_filter.mpr ⟨mem_univ _,nq,h⟩))
  have off (A : Finset V) (sub : A ⊆ Pᶜ) (na : A.Nonempty) :
      ∃ v ∈ A, (A.filter (D.Adj v)).card < 2 := by
    by_contra! h
    exact blocked P A ne na (disjoint_left.mpr fun _ hp ha => mem_compl.mp (sub ha) hp) core h
  have bound : d ≤ P.card + 1 := by
    by_cases hn : Pᶜ.Nonempty
    · obtain ⟨v,_,hv⟩ := off _ (Subset.refl _) hn
      have h := hdeg v
      rw [← union_compl P,filter_union] at h
      have b := h.trans (card_union_le _ _)
      have c := card_le_card (filter_subset (D.Adj v) P)
      exact b.trans (Nat.add_le_add c (Nat.le_of_lt_succ hv))
    · have hp : P = univ := by
        apply eq_univ_of_forall
        intro v
        by_contra hv
        exact hn ⟨v,mem_compl.mpr hv⟩
      obtain ⟨v,hv⟩ := ne
      rw [hp]
      exact (hdeg v).trans ((card_le_card (filter_subset _ _)).trans (Nat.le_succ _))
  have tight (w) (hw : w ∈ P) := critical_pair D P core
    (fun A ha na => smaller A na (card_lt_card ha)) w hw (hl w)
  have inner (w) (hw : w ∈ P) := peel D (P.erase w) (fun A sub na =>
    smaller A na ((card_le_card sub).trans_lt (card_lt_card (erase_ssubset hw))))
  obtain ⟨X,Y,hx,hy,disj,dX,dY⟩ := pack V D hl hdeg
    (concentrate color D blocked) P ne bound core smaller tight inner (peel D _ off)
  exact blocked X Y hx hy disj dX dY

end OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R2_H1_R2

