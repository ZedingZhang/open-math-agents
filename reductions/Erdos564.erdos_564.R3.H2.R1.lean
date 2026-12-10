import OMAReductions.R_Erdos564_erdos_564_R3
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
Mark some four-sets so that each five-set contains an even number of marks.
Cone to one vertex to realize the pattern as the boundary of a coloring of triples.
Switch triples on pairs; this preserves the marks. Only unmarked n-sets can become
monochromatic, and each such set fixes at least (n-1 choose 2) independent switches
for a specified color. A union bound gives the stated strict threshold.

For six vertices, unmark the complements of three disjoint pairs and mark all remaining
four-sets. Each five-set has four marks. With n = 4 the left side is 6 and the threshold is 8.
-/

-- Credit: @ZedingZhang
namespace OMA.R_Erdos564_erdos_564_R3_H2_R1
open Finset
open scoped BigOperators Classical

private theorem triangle_boundary {V : Type*} [DecidableEq V] (h : Finset V → ZMod 2)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∑ v ∈ ({a,b,c} : Finset V), h (({a,b,c} : Finset V).erase v)) =
      h {b,c} + h {a,c} + h {a,b} := by
  simp [Finset.sum_insert, hab, hac, hbc,
    Finset.erase_insert_of_ne, add_assoc]

/-- A monochromatic set after switching remains even on every four-set before switching. -/
theorem even_on_tetrahedra {V : Type*} [DecidableEq V] (c h : Finset V → ZMod 2)
    {s : Finset V} {color : ZMod 2}
    (mono : ∀ e ∈ s.powersetCard 3, c e + ∑ v ∈ e, h (e.erase v) = color) :
    ∀ t ∈ s.powersetCard 4, (∑ v ∈ t, c (t.erase v)) = 0 := by
  intro t ht
  obtain ⟨hts, ht4⟩ := mem_powersetCard.mp ht
  obtain ⟨a,b,d,f,hab,had,haf,hbd,hbf,hdf,rfl⟩ := card_eq_four.mp ht4
  have ha : a ∈ s := hts (by simp)
  have hb : b ∈ s := hts (by simp)
  have hd : d ∈ s := hts (by simp)
  have hf : f ∈ s := hts (by simp)
  have h1 := mono {a,b,d} (mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,ha,hb,hd], by simp [hab,had,hbd]⟩)
  have h2 := mono {a,b,f} (mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,ha,hb,hf], by simp [hab,haf,hbf]⟩)
  have h3 := mono {a,d,f} (mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,ha,hd,hf], by simp [had,haf,hdf]⟩)
  have h4 := mono {b,d,f} (mem_powersetCard.mpr ⟨by simp [Finset.insert_subset_iff,hb,hd,hf], by simp [hbd,hbf,hdf]⟩)
  rw [triangle_boundary h hab had hbd] at h1
  rw [triangle_boundary h hab haf hbf] at h2
  rw [triangle_boundary h had haf hdf] at h3
  rw [triangle_boundary h hbd hbf hdf] at h4
  have hall : c {b,d,f} + c {a,d,f} + c {a,b,f} + c {a,b,d} +
      2 * (h {a,b} + h {a,d} + h {a,f} + h {b,d} + h {b,f} + h {d,f}) = 4 * color := by
    linear_combination h1 + h2 + h3 + h4
  rw [show (2 : ZMod 2) = 0 by decide, show (4 : ZMod 2) = 0 by decide] at hall
  simpa [Finset.sum_insert, hab,had,haf,hbd,hbf,hdf, Finset.erase_insert_of_ne, add_assoc] using hall

/-- Once all switches except the pairs in `s \ {a}` are fixed, at most one assignment to
those remaining pairs makes the whole set monochromatic in a specified color. -/
theorem fixed_color_count {V : Type*} [Fintype V] [DecidableEq V] (c : Finset V → ZMod 2)
    (s : Finset V) (hs : s.Nonempty) (color : ZMod 2) :
    ((univ : Finset (Finset V → ZMod 2)).filter (fun h => ∀ e ∈ s.powersetCard 3,
      c e + ∑ v ∈ e, h (e.erase v) = color)).card ≤
        2 ^ (Fintype.card (Finset V) - (s.card - 1).choose 2) := by
  classical
  obtain ⟨a, ha⟩ := hs
  let U := (s.erase a).powersetCard 2
  let outside := (univ : Finset (Finset V)) \ U
  let E := (univ : Finset (Finset V → ZMod 2)).filter (fun h => ∀ e ∈ s.powersetCard 3,
      c e + ∑ v ∈ e, h (e.erase v) = color)
  let restrict (h : E) (p : outside) := h.val p.val
  have inj : Function.Injective restrict := by
    intro l r he
    have agree {p : Finset V} (hp : p ∉ U) : l.val p = r.val p :=
      congrFun he ⟨p, mem_sdiff.mpr ⟨mem_univ _, hp⟩⟩
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ U
    · obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hp
      obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hsize
      have hx := mem_erase.mp (hsub (by simp : x ∈ ({x,y} : Finset V)))
      have hy := mem_erase.mp (hsub (by simp : y ∈ ({x,y} : Finset V)))
      have star (j : V) : ({a,j} : Finset V) ∉ U := by
        intro h
        exact (notMem_erase a s) ((mem_powersetCard.mp h).1 (by simp))
      have h3 : ({a,x,y} : Finset V) ∈ s.powersetCard 3 := mem_powersetCard.mpr
        ⟨by simp [Finset.insert_subset_iff,ha,hx.2,hy.2], by simp [Ne.symm hx.1, Ne.symm hy.1, hxy]⟩
      have hl := (mem_filter.mp l.property).2 _ h3
      have hr := (mem_filter.mp r.property).2 _ h3
      rw [triangle_boundary _ (Ne.symm hx.1) (Ne.symm hy.1) hxy, agree (star x), agree (star y)] at hl
      rw [triangle_boundary _ (Ne.symm hx.1) (Ne.symm hy.1) hxy] at hr
      linear_combination hl - hr
    · exact agree hp
  have hc := Fintype.card_le_of_injective restrict inj
  have hu : U.card = (s.card - 1).choose 2 := by simp [U, card_erase_of_mem ha]
  change E.card ≤ _
  rw [Fintype.card_coe] at hc
  simpa [outside, Fintype.card_fun, card_sdiff_of_subset (subset_univ U), hu] using hc

/-- Few sets of even tetrahedra suffice to switch away all monochromatic sets of size k. -/
theorem switching_elimination {V : Type*} [Fintype V] [DecidableEq V] (c : Finset V → ZMod 2)
    {k : ℕ} (hk : 0 < k)
    (hsmall : 2 * (((univ : Finset V).powersetCard k).filter (fun S =>
      ∀ t ∈ S.powersetCard 4, (∑ v ∈ t, c (t.erase v)) = 0)).card < 2 ^ ((k - 1).choose 2)) :
    ∃ h : Finset V → ZMod 2, ∀ S : Finset V, S.card = k → ∀ b : ZMod 2,
      ¬∀ e ∈ S.powersetCard 3, c e + ∑ v ∈ e, h (e.erase v) = b := by
  classical
  by_cases hkV : k ≤ Fintype.card V
  · let flat := ((univ : Finset V).powersetCard k).filter (fun S =>
      ∀ t ∈ S.powersetCard 4, (∑ v ∈ t, c (t.erase v)) = 0)
    let I := flat ×ˢ (univ : Finset (ZMod 2))
    let E (i : Finset V × ZMod 2) := (univ : Finset (Finset V → ZMod 2)).filter (fun h =>
      ∀ e ∈ i.1.powersetCard 3, c e + ∑ v ∈ e, h (e.erase v) = i.2)
    let D := Fintype.card (Finset V)
    let l := (k - 1).choose 2
    have hl : l ≤ D := by
      obtain ⟨S, _, hS⟩ := exists_subset_card_eq (s := (univ : Finset V)) (by simpa using hkV)
      obtain ⟨a, ha⟩ := card_pos.mp (hS ▸ hk : 0 < S.card)
      simpa [l, D, card_erase_of_mem ha, hS] using ((S.erase a).powersetCard 2).card_le_univ
    have hE (i) (hi : i ∈ I) : (E i).card ≤ 2 ^ (D - l) := by
      have hS := (mem_powersetCard.mp (mem_filter.mp (mem_product.mp hi).1).1).2
      have hs : i.1.Nonempty := card_pos.mp (hS ▸ hk : 0 < i.1.card)
      simpa only [E, D, l, hS] using fixed_color_count c i.1 hs i.2
    have hcount : (I.biUnion E).card < (univ : Finset (Finset V → ZMod 2)).card := calc
      (I.biUnion E).card ≤ ∑ i ∈ I, (E i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ I, 2 ^ (D - l) := sum_le_sum hE
      _ = (2 * flat.card) * 2 ^ (D - l) := by
        simp [I, card_product, ZMod.card, Nat.mul_comm flat.card 2]
      _ < 2 ^ l * 2 ^ (D - l) := Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = 2 ^ D := by rw [← pow_add, Nat.add_sub_of_le hl]
      _ = (univ : Finset (Finset V → ZMod 2)).card := by simp [D, ZMod.card]
    obtain ⟨h, hh⟩ : ∃ h : Finset V → ZMod 2, h ∉ I.biUnion E := by
      by_contra! hall
      exact (not_le_of_gt hcount) (card_le_card (fun h _ => hall h))
    refine ⟨h, ?_⟩
    intro S hS b hmono
    have hflat : S ∈ flat := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hS⟩,
      even_on_tetrahedra c h hmono⟩
    exact hh (mem_biUnion.mpr ⟨(S, b), mem_product.mpr ⟨hflat, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, hmono⟩⟩)
  · refine ⟨0, ?_⟩
    intro S hS
    exact (hkV (hS ▸ S.card_le_univ)).elim

/-- A four-set pattern with even total on every five-set comes from a coloring of triples.
Cone to a fixed vertex a; triangles containing a have color zero. -/
theorem realize_tetrahedra {V : Type*} [DecidableEq V] (a : V) (q : Finset V → ZMod 2)
    (hq : ∀ u : Finset V, u.card = 5 → (∑ x ∈ u, q (u.erase x)) = 0) :
    ∃ c : Finset V → ZMod 2, ∀ t : Finset V, t.card = 4 →
      (∑ x ∈ t, c (t.erase x)) = q t := by
  classical
  let c (e : Finset V) : ZMod 2 := if a ∈ e then 0 else q (insert a e)
  refine ⟨c, ?_⟩
  intro t ht
  by_cases ha : a ∈ t
  · rw [sum_eq_single a]
    · simp [c, insert_erase ha]
    · intro v _ hva
      simp [c, mem_erase.mpr ⟨Ne.symm hva, ha⟩]
    · exact fun h => (h ha).elim
  · have h5 := hq (insert a t) (by rw [card_insert_of_notMem ha, ht])
    rw [sum_insert ha, erase_insert ha] at h5
    calc
      (∑ v ∈ t, c (t.erase v)) = ∑ v ∈ t, q ((insert a t).erase v) := by
        apply sum_congr rfl
        intro v hv
        have hav : a ≠ v := fun h => ha (h ▸ hv)
        simp [c, ha, erase_insert_of_ne hav]
      _ = -q t := eq_neg_of_add_eq_zero_right h5
      _ = q t := (by decide : ∀ x : ZMod 2, -x = x) _

/-- A sparse compatible four-set pattern gives an actual two-coloring with no homogeneous k-set. -/
theorem avoiding_of_pattern {V : Type*} [Fintype V] [DecidableEq V] (a : V)
    {k : ℕ} (hk : 0 < k) (q : Finset V → ZMod 2)
    (hq : ∀ u : Finset V, u.card = 5 → (∑ v ∈ u, q (u.erase v)) = 0)
    (hsmall : 2 * (((univ : Finset V).powersetCard k).filter (fun S =>
      ∀ t ∈ S.powersetCard 4, q t = 0)).card < 2 ^ ((k - 1).choose 2)) :
    ∃ f : Finset V → Bool, ∀ S : Finset V, S.card = k → ∀ b : Bool,
      ¬∀ e : Finset V, e ⊆ S → e.card = 3 → f e = b := by
  classical
  obtain ⟨c, hc⟩ := realize_tetrahedra a q hq
  have same (S : Finset V) :
      (∀ t ∈ S.powersetCard 4, (∑ v ∈ t, c (t.erase v)) = 0) ↔
      ∀ t ∈ S.powersetCard 4, q t = 0 := by
    constructor <;> intro h t ht <;> simpa only [hc t (mem_powersetCard.mp ht).2] using h t ht
  obtain ⟨h, hh⟩ := switching_elimination c hk (by simpa only [same] using hsmall)
  let w (e : Finset V) := c e + ∑ v ∈ e, h (e.erase v)
  refine ⟨fun e => decide (w e = 0), ?_⟩
  intro S hs b mono
  cases b with
  | false =>
    apply hh S hs 1
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp he
    have hne : w e ≠ 0 := of_decide_eq_false (mono e h₁ h₂)
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hne
  | true =>
    apply hh S hs 0
    intro e he
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp he
    exact of_decide_eq_true (mono e h₁ h₂)

/-- Finite two-color Ramsey existence at uniformity three. A proof is the specialization
of `exists_hasRamsey` in the merged proof of Erdős 564, step R1.H2.R1.H1. -/
def H1 : Prop := ∀ n : ℕ, ∃ m : ℕ, ∀ f : Finset (Fin m) → Bool,
    ∃ S : Finset (Fin m), S.card = n ∧ ∃ b : Bool,
      ∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b

/-- At the double-exponential cutoff, mark four-sets with even parity on every five-set.
Few enough n-sets should avoid every mark. -/
def H2 : Prop := ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  let M := 2 ^ 2 ^ (n / d)
  ∃ q : Finset (Fin M) → ZMod 2,
    (∀ u : Finset (Fin M), u.card = 5 → (∑ v ∈ u, q (u.erase v)) = 0) ∧
    2 * (((univ : Finset (Fin M)).powersetCard n).filter (fun S =>
      ∀ t ∈ S.powersetCard 4, q t = 0)).card < 2 ^ ((n - 1).choose 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos564.erdos_564.R1.H1.R3.H1.lean (via LTS Wiki)
-- The restriction and map argument there is independent of the palette.
theorem lower_of_avoiding {m n : ℕ}
    (hfinite : ∃ u : ℕ, ∀ g : Finset (Fin u) → Bool, ∃ S : Finset (Fin u),
      S.card = n ∧ ∃ b : Bool, ∀ e : Finset (Fin u), e ⊆ S → e.card = 3 → g e = b)
    (havoid : ∃ f : Finset (Fin m) → Bool, ∀ S : Finset (Fin m), S.card = n → ∀ b : Bool,
      ¬∀ e : Finset (Fin m), e ⊆ S → e.card = 3 → f e = b) :
    m < Combinatorics.hypergraphRamsey 3 n := by
  classical
  by_contra! hle
  let R := Combinatorics.hypergraphRamsey 3 n
  have hr : ∀ g : Finset (Fin R) → Bool, ∃ S : Finset (Fin R),
      S.card = n ∧ ∃ b : Bool, ∀ e : Finset (Fin R), e ⊆ S → e.card = 3 → g e = b :=
    Nat.sInf_mem (s := {u : ℕ | ∀ g : Finset (Fin u) → Bool, ∃ S : Finset (Fin u),
      S.card = n ∧ ∃ b : Bool, ∀ e : Finset (Fin u), e ⊆ S → e.card = 3 → g e = b}) hfinite
  obtain ⟨f, hf⟩ := havoid
  obtain ⟨S, hS, b, hb⟩ := hr (fun u => f (u.map (Fin.castLEEmb hle)))
  apply hf (S.map (Fin.castLEEmb hle)) (by simpa only [card_map] using hS) b
  intro e he he3
  obtain ⟨u, hu, rfl⟩ := subset_map_iff.mp he
  exact hb u hu (by simpa only [card_map] using he3)

theorem main : H1 → H2 → OMA.R_Erdos564_erdos_564_R3.H2 := by
  intro hfinite hp
  obtain ⟨d, hd, N, hN⟩ := hp
  refine ⟨d, hd, max N 1, ?_⟩
  intro n hn
  obtain ⟨q, hq, hsmall⟩ := hN n ((le_max_left N 1).trans hn)
  have hpos : 0 < n := (le_max_right N 1).trans hn
  have hM : 0 < 2 ^ 2 ^ (n / d) := by positivity
  exact (lower_of_avoiding (hfinite n) (avoiding_of_pattern ⟨0, hM⟩ hpos q hq hsmall)).le

end OMA.R_Erdos564_erdos_564_R3_H2_R1
