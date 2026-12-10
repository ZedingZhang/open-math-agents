import OMAReductions.R_oeis_a320574_R1
import Mathlib

/-! A weighted distance bound for permutation boards invariant under transposition.
The basic ordered-pair coordinates, their action and their integer-distance
comparison are reused from @dogaozden, PR 248619 (Apache-2.0).
The paired-fiber bound and the fixed-diagonal coupon are new to this proof. -/
namespace RookDiagonalCertificate
open OMA.S_oeis_a320574 Finset
open scoped BigOperators

private abbrev Pt (n : ℕ) := Fin n × Fin n

private def ordered {n : ℕ} (a b : Fin n) : Pt n := if a < b then (a,b) else (b,a)

private def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) : Pt n := ordered (σ p.1) (σ p.2)

private def gap {n : ℕ} (p : Pt n) : ℕ := p.2.val - p.1.val

private theorem actLt {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) (hp : p.1 < p.2) :
    (act σ p).1 < (act σ p).2 := by
  rcases lt_or_gt_of_ne (show σ p.1 ≠ σ p.2 from fun h => hp.ne (σ.injective h)) with h|h
  · simp [act,ordered,h]
  · simp [act,ordered,not_lt_of_ge h.le,h]

private theorem act_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) (hp : p.1 < p.2) :
    act σ.symm (act σ p) = p := by
  rcases p with ⟨a,b⟩
  change a < b at hp
  rcases lt_or_gt_of_ne (show σ a ≠ σ b from fun h => hp.ne (σ.injective h)) with h|h
  · simp [act,ordered,h,hp]
  · simp [act,ordered,not_lt_of_ge h.le,not_lt_of_ge hp.le]

private def iColor {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) : ℤ :=
  ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2

private def color {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) : ℕ :=
  gap p ^ 2 + gap (act σ p) ^ 2

private def allPairs (n : ℕ) : Finset (Pt n) := univ.filter (fun p => p.1 < p.2)

private theorem intGap {n : ℕ} (a b : Fin n) (h : a ≤ b) :
    (((b.val-a.val : ℕ) : ℤ)^2) = ((a : ℤ)-b)^2 := by
  have hab : a.val ≤ b.val := h
  rw [Int.ofNat_sub hab]
  ring

private theorem color_cast {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) (hp : p.1 < p.2) :
    (color σ p : ℤ) = iColor σ p := by
  rcases p with ⟨a,b⟩
  change a < b at hp
  simp only [color,Nat.cast_add,Nat.cast_pow,iColor]
  rw [show gap (a,b) = b.val - a.val from rfl, intGap a b hp.le]
  by_cases h : σ a < σ b
  · simpa only [act,ordered,if_pos h,gap] using congrArg (fun z : ℤ => ((a : ℤ) - b)^2 + z) (intGap _ _ h.le)
  · simp only [act,ordered,if_neg h,gap]
    rw [intGap _ _ (le_of_not_gt h)]
    ring

private theorem count_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    numD n σ = ((allPairs n).image (color σ)).card := by
  unfold numD
  change ((allPairs n).image (iColor σ)).card = _
  have he : (allPairs n).image (iColor σ) = ((allPairs n).image (color σ)).image (fun x : ℕ => (x : ℤ)) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun p hp => (color_cast σ p ((Finset.mem_filter.mp hp).2)).symm
  rw [he]
  change (((allPairs n).image (color σ)).image Int.ofNat).card = _
  exact Finset.card_image_of_injective _ Int.ofNat_injective

private theorem gap_pos {n : ℕ} (p : Pt n) (hp : p.1 < p.2) : 0 < gap p := Nat.sub_pos_of_lt hp

private theorem gap_lt {n : ℕ} (p : Pt n) : gap p < n := (Nat.sub_le ..).trans_lt p.2.isLt


/-! Two different reflected pairs provide two copies of the potential. A fixed
pair has equal coordinate gaps and therefore pays twice its one-gap price. -/
private theorem pairedPrice {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (keys : Finset β) (g : α → α) (c : α → β)
    (cost : α → ℕ) (u : β → ℕ) (W : ℕ)
    (sub : s.image c ⊆ keys) (inside : ∀ x ∈ s, g x ∈ s)
    (same : ∀ x ∈ s, c (g x) = c x)
    (regular : ∀ x ∈ s, W ≤ cost x + u (c x))
    (fixed : ∀ x ∈ s, g x = x → 2*W ≤ cost x + 2*u (c x)) :
    2*((s.image c).card*W) ≤ (∑ x ∈ s, cost x) + 2*∑ b ∈ keys, u b := by
  have one (b : β) (hb : b ∈ s.image c) :
      2*W ≤ (∑ x ∈ s with c x = b, cost x) + 2*u b := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    have hm : x ∈ s.filter (fun y => c y = c x) := Finset.mem_filter.mpr ⟨hx,rfl⟩
    by_cases eq : g x = x
    · have h := fixed x hx eq
      have hle : cost x ≤ ∑ a ∈ s with c a = c x, cost a :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm
      omega
    · have gm : g x ∈ s.filter (fun y => c y = c x) :=
        Finset.mem_filter.mpr ⟨inside x hx,same x hx⟩
      have ss : ({x,g x} : Finset α) ⊆ s.filter (fun y => c y = c x) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with he|he
        · simpa only [he] using hm
        · simpa only [Finset.mem_singleton.mp he] using gm
      have bound : cost x + cost (g x) ≤ ∑ a ∈ s with c a = c x, cost a := by
        have ne : x ∉ ({g x} : Finset α) := by simpa using (Ne.symm eq)
        calc
          _ = ∑ y ∈ ({x,g x} : Finset α), cost y := by rw [Finset.sum_insert ne,Finset.sum_singleton]
          _ ≤ _ := Finset.sum_le_sum_of_subset ss
      have h1 := regular x hx
      have h2 := regular (g x) (inside x hx)
      rw [same x hx] at h2
      omega
  calc
    _ = ∑ _b ∈ s.image c, (2*W) := by simp [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
    _ ≤ ∑ b ∈ s.image c, ((∑ x ∈ s with c x = b, cost x) + 2*u b) :=
      Finset.sum_le_sum one
    _ = (∑ x ∈ s, cost x) + 2*∑ b ∈ s.image c, u b := by
      rw [Finset.sum_add_distrib, Finset.sum_fiberwise_of_maps_to
        (fun x hx => Finset.mem_image_of_mem c hx) cost, Finset.mul_sum]
    _ ≤ _ := by
      have h := Finset.sum_le_sum_of_subset (f := u) sub
      omega

private theorem act_twice {n : ℕ} (σ : Equiv.Perm (Fin n)) (hs : σ⁻¹ = σ)
    (p : Pt n) (hp : p ∈ allPairs n) : act σ (act σ p) = p := by
  have he : σ.symm = σ := hs
  have h := act_inv σ p (Finset.mem_filter.mp hp).2
  rw [he] at h
  exact h

private theorem act_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) {p : Pt n}
    (hp : p ∈ allPairs n) : act σ p ∈ allPairs n :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,actLt σ p (Finset.mem_filter.mp hp).2⟩

private theorem sum_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (hs : σ⁻¹ = σ)
    (q : ℕ → ℕ) : (∑ p ∈ allPairs n, q (gap (act σ p))) = ∑ p ∈ allPairs n, q (gap p) := by
  refine Finset.sum_bij (fun p _ => act σ p) ?_ ?_ ?_ ?_
  · exact fun p hp => act_mem σ hp
  · intro p hp z hz e
    rw [← act_twice σ hs p hp, ← act_twice σ hs z hz, e]
  · exact fun p hp => ⟨act σ p,act_mem σ hp,act_twice σ hs p hp⟩
  · intros; rfl

theorem diagonal_bound {n : ℕ} (σ : Equiv.Perm (Fin n)) (hs : σ⁻¹ = σ)
    (q u : ℕ → ℕ) (W C : ℕ)
    (ordinary : ∀ x y, 0 < x → x < n → 0 < y → y < n →
      W ≤ q x + q y + u (x*x+y*y))
    (diagonal : ∀ x, 0 < x → x < n → W ≤ q x + u (x*x+x*x))
    (cap : ∀ x y, x < n → y < n → x*x+y*y < C) :
    numD n σ * W ≤ (∑ p ∈ allPairs n, q (gap p)) + ∑ b ∈ Finset.range C, u b := by
  have sub : (allPairs n).image (color σ) ⊆ Finset.range C := by
    intro z hz
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (by simpa [color,pow_two] using cap _ _ (gap_lt p) (gap_lt (act σ p)))
  have h := pairedPrice (allPairs n) (Finset.range C) (act σ) (color σ)
    (fun p => q (gap p) + q (gap (act σ p))) u W sub
    (fun _ hp => act_mem σ hp)
    (fun p hp => by simp [color,act_twice σ hs p hp,Nat.add_comm])
    (fun p hp => by
      have lt := (Finset.mem_filter.mp hp).2
      simpa [color,pow_two] using ordinary _ _ (gap_pos p lt) (gap_lt p)
        (gap_pos _ (actLt σ p lt)) (gap_lt _))
    (fun p hp eq => by
      have lt := (Finset.mem_filter.mp hp).2
      have d := diagonal (gap p) (gap_pos p lt) (gap_lt p)
      simp only [color,eq,pow_two]
      omega)
  rw [Finset.sum_add_distrib, sum_act σ hs, ← count_eq] at h
  omega

private theorem gap_fiber {n d : ℕ} (hd : d ∈ Finset.Ico 1 n) :
    ((allPairs n).filter (fun p => gap p = d)).card = n-d := by
  rw [← Finset.card_range (n-d)]
  obtain ⟨dpos,dlt⟩ := Finset.mem_Ico.mp hd
  refine Finset.card_bij (fun p _ => p.1.val) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    have hl := (Finset.mem_filter.mp hp).2
    change p.1.val < p.2.val at hl
    change p.2.val - p.1.val = d at he
    exact Finset.mem_range.mpr (by have := p.2.isLt; omega)
  · intro p hp z hz eq
    obtain ⟨hp,dp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hz,dz⟩ := Finset.mem_filter.mp hz
    have hl := (Finset.mem_filter.mp hp).2
    have hk := (Finset.mem_filter.mp hz).2
    change p.1.val < p.2.val at hl
    change z.1.val < z.2.val at hk
    simp only [gap] at dp dz
    exact Prod.ext (Fin.ext eq) (Fin.ext (by omega))
  · intro i hi
    have hi := Finset.mem_range.mp hi
    let p : Pt n := (⟨i,by omega⟩,⟨i+d,by omega⟩)
    refine ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩,rfl⟩
    · change i < i + d
      omega
    · change i + d - i = d
      omega

private theorem gap_sum (n : ℕ) (q : ℕ → ℕ) :
    ∑ p ∈ allPairs n, q (gap p) = ∑ d ∈ Finset.Ico 1 n, (n-d)*q d := by
  have mem (p : Pt n) (hp : p ∈ allPairs n) : gap p ∈ Finset.Ico 1 n :=
    Finset.mem_Ico.mpr ⟨gap_pos p (Finset.mem_filter.mp hp).2,gap_lt p⟩
  rw [← Finset.sum_fiberwise_of_maps_to mem (fun p => q (gap p))]
  apply Finset.sum_congr rfl
  intro d hd
  have same (p : Pt n) (hp : p ∈ (allPairs n).filter (fun p => gap p = d)) : q (gap p) = q d :=
    congrArg q (Finset.mem_filter.mp hp).2
  rw [Finset.sum_congr rfl same, Finset.sum_const_nat (fun _ _ => rfl),gap_fiber hd]

/-- A certificate for every transposition-invariant permutation, using one
price per coordinate gap and one residual price per possible squared distance. -/
theorem diagonal_gap_price {n : ℕ} (σ : Equiv.Perm (Fin n)) (hs : σ⁻¹ = σ)
    (q u : ℕ → ℕ) (W C : ℕ)
    (ordinary : ∀ x y, 0 < x → x < n → 0 < y → y < n → W ≤ q x+q y+u (x*x+y*y))
    (diagonal : ∀ x, 0 < x → x < n → W ≤ q x+u (x*x+x*x))
    (cap : ∀ x y, x < n → y < n → x*x+y*y < C) :
    numD n σ * W ≤ (∑ d ∈ Finset.Ico 1 n, (n-d)*q d) + ∑ b ∈ Finset.range C, u b := by
  simpa only [gap_sum] using diagonal_bound σ hs q u W C ordinary diagonal cap

end RookDiagonalCertificate
-- Credit: @ZedingZhang
namespace OMA.R_oeis_a320574_R1_H1_R3
open OMA.S_oeis_a320574 Finset

private theorem exclude_of_price {n : ℕ} (h : (
  ∃ (τ : Equiv.Perm (Fin n)) (W C : ℕ) (q u : ℕ → ℕ),
    (∀ x y, 0 < x → x < n → 0 < y → y < n → W ≤ q x+q y+u (x*x+y*y)) ∧
    (∀ x, 0 < x → x < n → W ≤ q x+u (x*x+x*x)) ∧
    (∀ x y, x < n → y < n → x*x+y*y < C) ∧
    (∑ d ∈ Finset.Ico 1 n, (n-d)*q d) + (∑ b ∈ Finset.range C, u b) < numD n τ * W
  )) (σ : Equiv.Perm (Fin n))
    (optimum : σ ∈ opt n) (hs : σ⁻¹ = σ) : False := by
  obtain ⟨τ,W,C,q,u,ordinary,diagonal,cap,win⟩ := h
  have bound := RookDiagonalCertificate.diagonal_gap_price σ hs q u W C ordinary diagonal cap
  have best := (Finset.mem_filter.mp optimum).2
  have other : numD n τ ≤ maxD n := Finset.le_sup (f := numD n) (Finset.mem_univ τ)
  have backwards := Nat.mul_le_mul_right W (other.trans_eq best.symm)
  omega

private def fourScore (p : Fin 4 → Fin 4) : ℕ :=
  ((Finset.univ.filter (fun v : Fin 4 × Fin 4 => v.1 < v.2)).image
    (fun v => ((v.1 : ℤ)-v.2)^2 + ((p v.1 : ℤ)-p v.2)^2)).card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem fourTable : ∀ p : Fin 4 → Fin 4, (∀ i, p (p i) = i) → fourScore p ≤ 3 := by decide

private theorem exclude_four (σ : Equiv.Perm (Fin 4)) (optimum : σ ∈ opt 4)
    (hs : σ⁻¹ = σ) : False := by
  have invol (i : Fin 4) : σ (σ i) = i := by
    have e := DFunLike.congr_fun hs (σ i)
    simpa using e.symm
  have upper : numD 4 σ ≤ 3 := fourTable σ invol
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 0 2
  have four : numD 4 τ = 4 := by decide
  have other : numD 4 τ ≤ maxD 4 := Finset.le_sup (f := numD 4) (Finset.mem_univ τ)
  have he := (Finset.mem_filter.mp optimum).2
  omega

/-- Finite arithmetic certificates. The competitor, gap prices and distance
coupons can all be supplied as integer data. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 256 → (
  ∃ (τ : Equiv.Perm (Fin n)) (W C : ℕ) (q u : ℕ → ℕ),
    (∀ x y, 0 < x → x < n → 0 < y → y < n → W ≤ q x+q y+u (x*x+y*y)) ∧
    (∀ x, 0 < x → x < n → W ≤ q x+u (x*x+x*x)) ∧
    (∀ x y, x < n → y < n → x*x+y*y < C) ∧
    (∑ d ∈ Finset.Ico 1 n, (n-d)*q d) + (∑ b ∈ Finset.range C, u b) < numD n τ * W
  )

/-- Only larger boards for which *every* such weighted comparison fails. -/
def H2 : Prop := ∀ n : ℕ, 256 < n → ¬ (
  ∃ (τ : Equiv.Perm (Fin n)) (W C : ℕ) (q u : ℕ → ℕ),
    (∀ x y, 0 < x → x < n → 0 < y → y < n → W ≤ q x+q y+u (x*x+y*y)) ∧
    (∀ x, 0 < x → x < n → W ≤ q x+u (x*x+x*x)) ∧
    (∀ x y, x < n → y < n → x*x+y*y < C) ∧
    (∑ d ∈ Finset.Ico 1 n, (n-d)*q d) + (∑ b ∈ Finset.range C, u b) < numD n τ * W
  ) →
  ∀ σ ∈ opt n, σ⁻¹ ≠ σ

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1.H1 := by
  intro small large n hn σ optimum hs
  by_cases h4 : n=4
  · subst n
    exact exclude_four σ optimum hs
  by_cases hw : (
  ∃ (τ : Equiv.Perm (Fin n)) (W C : ℕ) (q u : ℕ → ℕ),
    (∀ x y, 0 < x → x < n → 0 < y → y < n → W ≤ q x+q y+u (x*x+y*y)) ∧
    (∀ x, 0 < x → x < n → W ≤ q x+u (x*x+x*x)) ∧
    (∀ x y, x < n → y < n → x*x+y*y < C) ∧
    (∑ d ∈ Finset.Ico 1 n, (n-d)*q d) + (∑ b ∈ Finset.range C, u b) < numD n τ * W
  )
  · exact exclude_of_price hw σ optimum hs
  by_cases limit : n≤256
  · exact hw (small n (by omega) limit)
  · exact large n (by omega) hw σ optimum hs

end OMA.R_oeis_a320574_R1_H1_R3
