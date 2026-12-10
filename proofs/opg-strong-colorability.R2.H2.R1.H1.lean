import OMAReductions.R_opg_strong_colorability_R2_H2_R1

/-! Hall extension along an order of removable blocks. -/

-- Credit: @ZedingZhang

namespace StrongBlockHall
open Finset

-- Reused from the LTS wiki, declaration 1058118, from @Air-crypto's reduction R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2d9f69a67222507b32e65b62e6254a561932944e/reductions/opg-strong-colorability.R2.lean#L7-L49
private theorem injection_iff_forbidden_rectangles
    {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset V) (bad : V → C → Prop) [∀ v c, Decidable (bad v c)] :
    (∃ f : ↥B → C, Function.Injective f ∧ ∀ v : ↥B, ¬bad v (f v)) ↔
    ∀ S ⊆ B, ∀ T : Finset C, (∀ v ∈ S, ∀ c ∈ T, bad v c) →
      S.card + T.card ≤ Fintype.card C := by
  classical
  let allowed : ↥B → Finset C := fun v => univ.filter fun c => ¬bad v c
  have hHall := Finset.all_card_le_biUnion_card_iff_existsInjective' allowed
  constructor
  · rintro ⟨f, hf, ha⟩ S hSB T hbad
    let g : ↥S → C := fun v => f ⟨v, hSB v.property⟩
    have hg : Function.Injective g := fun a b hab =>
      Subtype.ext (congrArg (fun v : ↥B => v.val) (hf hab))
    have hm : (univ.image g : Finset C) ⊆ Tᶜ := by
      intro c hc
      obtain ⟨v, _, rfl⟩ := mem_image.mp hc
      exact mem_compl.mpr fun ht => ha ⟨v, hSB v.property⟩ (hbad v v.property _ ht)
    have h := card_le_card hm
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe, card_compl] at h
    have hT := card_le_univ T
    omega
  · intro h
    obtain ⟨f, hf, ha⟩ := hHall.mp (by
      intro S
      let T := (S.biUnion allowed)ᶜ
      let i : ↥B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hs : S.map i ⊆ B := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := mem_map.mp hv
        exact x.property
      have hbad : ∀ v ∈ S.map i, ∀ c ∈ T, bad v c := by
        intro v hv c hc
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
        by_contra hn
        exact mem_compl.mp hc (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
      have hh := h (S.map i) hs T hbad
      rw [card_map] at hh
      dsimp [T] at hh
      rw [card_compl] at hh
      have hT := card_le_univ (S.biUnion allowed)
      omega)
    exact ⟨f, hf, fun v => (mem_filter.mp (ha v)).2⟩

theorem bounded_forbidden {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset V) (bad : V → C → Prop) [∀ v c, Decidable (bad v c)] {a b : ℕ}
    (size : B.card ≤ Fintype.card C) (sum : a+b ≤ Fintype.card C)
    (rows : ∀ v∈B,(univ.filter (bad v)).card ≤ a)
    (cols : ∀ c : C,(B.filter (fun v => bad v c)).card ≤ b) :
    ∃ f : ↥B → C, Function.Injective f ∧ ∀ v : ↥B, ¬bad v (f v) := by
  classical
  apply (injection_iff_forbidden_rectangles B bad).mpr
  intro X hX Y full
  by_cases ex : X.Nonempty
  · by_cases ey : Y.Nonempty
    · obtain ⟨x,hx⟩ := ex
      obtain ⟨y,hy⟩ := ey
      have hY : Y ⊆ univ.filter (bad x) := fun c hc => mem_filter.mpr ⟨mem_univ _,full x hx c hc⟩
      have hX' : X ⊆ B.filter (fun u => bad u y) := fun u hu => mem_filter.mpr ⟨hX hu,full u hu y hy⟩
      have yl := (card_le_card hY).trans (rows x (hX hx))
      have xl := (card_le_card hX').trans (cols y)
      omega
    · rw [not_nonempty_iff_eq_empty.mp ey,card_empty,add_zero]
      exact (card_le_card hX).trans size
  · rw [not_nonempty_iff_eq_empty.mp ex,card_empty,zero_add]
    exact card_le_univ Y

def conflict {V : Type} (G : SimpleGraph V) (part : V → V) (u v : V) : Prop :=
  G.Adj u v ∨ (part u=part v ∧ u≠v)

def valid {V C : Type} (G : SimpleGraph V) (part : V → V) (S : Finset V) (c : V → C) : Prop :=
  ∀ u∈S, ∀ v∈S, conflict G part u v → c u≠c v

def independentTransversal {V : Type} (G : SimpleGraph V) (part : V → V) (T : Finset V) : Prop :=
  ∀ u∈T, ∀ v∈T, u≠v → ¬G.Adj u v ∧ part u≠part v

def admissible {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → V) (r : ℕ) (A B : Finset V) : Prop :=
  ∃ a b : ℕ, a+b ≤ r ∧ (∀ v∈B,(A.filter (G.Adj v)).card ≤ a) ∧
    ∀ T⊆A, independentTransversal G part T → (B.filter (fun v => ∃ u∈T,G.Adj v u)).card ≤ b

private theorem conflict_symm {V : Type} {G : SimpleGraph V} {part : V → V} {u v : V}
    (h : conflict G part u v) : conflict G part v u := by
  rcases h with adj|⟨eq,ne⟩
  · exact Or.inl adj.symm
  · exact Or.inr ⟨eq.symm,Ne.symm ne⟩

theorem extend {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → V) (r : ℕ) (A B : Finset V) (dis : Disjoint A B)
    (diff : ∀ u∈A, ∀ v∈B, part u≠part v) (size : B.card ≤ r) (step : admissible G part r A B)
    (cA : V → Fin r) (old : valid G part A cA) : ∃ c : V → Fin r, valid G part (A∪B) c := by
  classical
  obtain ⟨a,b,ab,rows,cols⟩ := step
  let bad (v : V) (z : Fin r) := ∃ u∈A, G.Adj v u ∧ cA u=z
  have row (v : V) (hv : v∈B) : (univ.filter (bad v)).card ≤ a := by
    have sub : univ.filter (bad v) ⊆ (A.filter (G.Adj v)).image cA := by
      intro z hz
      obtain ⟨u,hu,adj,eq⟩ := (mem_filter.mp hz).2
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,adj⟩,eq⟩
    exact ((card_le_card sub).trans card_image_le).trans (rows v hv)
  have col (z : Fin r) : (B.filter (fun v => bad v z)).card ≤ b := by
    let T := A.filter fun u => cA u=z
    have tr : independentTransversal G part T := by
      intro u hu v hv ne
      obtain ⟨hu,eu⟩ := mem_filter.mp hu
      obtain ⟨hv,ev⟩ := mem_filter.mp hv
      exact ⟨fun adj => old u hu v hv (Or.inl adj) (eu.trans ev.symm),
        fun eq => old u hu v hv (Or.inr ⟨eq,ne⟩) (eu.trans ev.symm)⟩
    apply le_trans (card_le_card ?_) (cols T (filter_subset _ _) tr)
    intro v hv
    obtain ⟨hv,u,hu,adj,eq⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,u,mem_filter.mpr ⟨hu,eq⟩,adj⟩
  obtain ⟨f,hf,good⟩ := bounded_forbidden B bad (by simpa using size) (by simpa using ab) row col
  let c (v : V) : Fin r := if h : v∈B then f ⟨v,h⟩ else cA v
  have cB (v : V) (h : v∈B) : c v=f ⟨v,h⟩ := dif_pos h
  have cOld (v : V) (h : v∈A) : c v=cA v := dif_neg (Finset.disjoint_left.mp dis h)
  have mixed (u : V) (hu : u∈A) (v : V) (hv : v∈B) (rel : conflict G part u v) : c u≠c v := by
    rw [cOld u hu,cB v hv]
    intro e
    rcases rel with adj|⟨same,_⟩
    · exact good ⟨v,hv⟩ ⟨u,hu,adj.symm,e⟩
    · exact diff u hu v hv same
  refine ⟨c,?_⟩
  intro u hu v hv rel
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · rw [cOld _ hu,cOld _ hv]; exact old _ hu _ hv rel
  · exact mixed u hu v hv rel
  · exact Ne.symm (mixed v hv u hu (conflict_symm rel))
  · rw [cB _ hu,cB _ hv]
    intro h
    have eq : u=v := congrArg Subtype.val (hf h)
    subst v
    rcases rel with edge|⟨_,ne⟩
    · exact edge.ne rfl
    · exact ne rfl

end StrongBlockHall

namespace StrongBlockHall
open Finset

/-- Every nonempty subset has a nonempty part that can be colored after the
rest, with row and independent-transversal column counts fitting the palette. -/
def removable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → V) (r : ℕ) (S : Finset V) : Prop :=
  ∀ T⊆S, T.Nonempty → ∃ x : V, let B := T.filter (fun v => part v=x)
    B.Nonempty ∧ admissible G part r (T\B) B

theorem color_removable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (part : V → V) (r : ℕ) (hr : 0<r) (S : Finset V)
    (size : ∀ x,(S.filter (fun v => part v=x)).card ≤ r) (order : removable G part r S) :
    ∃ c : V → Fin r, valid G part S c := by
  classical
  have run (n : ℕ) : ∀ T : Finset V, T.card=n → T⊆S → ∃ c : V → Fin r, valid G part T c := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hn hTS
      by_cases he : T.Nonempty
      · obtain ⟨x,hB,step⟩ := order T hTS he
        let B := T.filter (fun v => part v=x)
        let A := T\B
        have hBT : B⊆T := filter_subset _ _
        have hAT : A⊆T := sdiff_subset
        have smaller : A.card < n := by
          rw [←hn]
          exact card_lt_card (sdiff_ssubset hBT hB)
        obtain ⟨c,hc⟩ := ih A.card smaller A rfl (hAT.trans hTS)
        have bsize : B.card ≤ r := (card_le_card (filter_subset_filter _ hTS)).trans (size x)
        have diff : ∀ u∈A, ∀ v∈B, part u≠part v := by
          intro u hu v hv same
          obtain ⟨huT,huB⟩ := mem_sdiff.mp hu
          exact huB (mem_filter.mpr ⟨huT,same.trans (mem_filter.mp hv).2⟩)
        have dis : Disjoint A B := disjoint_left.mpr (fun _ hu hv => (mem_sdiff.mp hu).2 hv)
        have union : A∪B=T := sdiff_union_of_subset hBT
        rw [←union]
        exact extend G part r A B dis diff bsize step c hc
      · rw [not_nonempty_iff_eq_empty.mp he]
        exact ⟨fun _ => ⟨0,hr⟩,by intro u hu; simp at hu⟩
  exact run S.card S rfl (Subset.rfl)

end StrongBlockHall

theorem OMA.solution : OMA.R_opg_strong_colorability_R2_H2_R1.H1 := by
  intro V _ _ G _ r hr part S size order
  exact StrongBlockHall.color_removable G part r hr S size order
