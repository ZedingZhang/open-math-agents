import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1
-- Credit: @ZedingZhang
-- H2 := ∀ n : ℕ, Even n → 14 ≤ n → n ≤ 55 → ∀ σ : Equiv.Perm (Fin n),     Fin.revPerm * σ * Fin.revPerm = σ →       ∃ x y : Fin n, x ≠ y ∧         (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧         let colors := fun τ : Equiv.Perm (Fin n) =>           (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image             (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)         4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card

/-!
Orbit pricing and a weighted count of fresh colors.
The gap-pricing method and row-zero trial idea are inspired by @mathceo,
proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.lean.
The argument here uses per-representation budgets, redistributes the
weights among destinations, and isolates two kinds of exceptional orbits.
-/
namespace RookCredit

open Finset
variable {n : ℕ}

def gap (i j : ℕ) := (i-j) + (j-i)
def opp (n i : ℕ) := n - (i+1)
def side (n i : ℕ) := min i (opp n i)
def d2 (g b : ℕ) := g^2+b^2

def label (p : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :=
  d2 (gap e.1 e.2) (gap (p e.1) (p e.2))

def old (p : Equiv.Perm (Fin n)) := (univ : Finset (Fin n × Fin n)).image (label p)

def colors (p : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun q : Fin n × Fin n => q.1 < q.2)).image
    (fun q => ((q.1 : ℤ) - q.2)^2 + ((p q.1 : ℤ) - p q.2)^2)

def gain [NeZero n] (p : Equiv.Perm (Fin n)) (k : Fin n) : Finset ℤ :=
  if k ≠ p 0 ∧ k ≠ (p 0).rev then colors (p * Equiv.swap 0 (p.symm k)) \ colors p else ∅

def Success (p : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧
    (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
    4 ≤ (colors (p * Equiv.swap x y) \ colors p).card

def Turn (p : Equiv.Perm (Fin n)) : Prop := ∀ i, p i.rev = (p i).rev

theorem turn_of_eq {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) : Turn p := by
  intro i
  have e := DFunLike.congr_fun h i.rev
  simpa [Equiv.Perm.mul_apply] using e.symm

theorem neq_rev (he : Even n) (i : Fin n) : i ≠ i.rev := by
  obtain ⟨k,hk⟩ := he
  intro e
  have eq := congrArg Fin.val e
  rw [Fin.val_rev] at eq
  omega

theorem gap_lt (i j : Fin n) : gap i j < n := by unfold gap; omega

theorem gap_swap (i j : ℕ) : gap i j = gap j i := by unfold gap; omega

theorem gap_opp (i j : Fin n) : gap i.rev j.rev = gap i j := by
  simp only [gap, Fin.val_rev]
  omega

theorem gap_zero (i : ℕ) : gap i 0 = i := by simp [gap]

theorem gap_ne {i j : Fin n} (h : i ≠ j) : gap i j ≠ 0 := by
  unfold gap
  omega

theorem lab_flip (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (j,i) = label p (i,j) := by
  unfold label
  rw [gap_swap j i, gap_swap (p j) (p i)]

theorem lab_opp {p : Equiv.Perm (Fin n)} (h : Turn p) (i j : Fin n) :
    label p (i.rev,j.rev) = label p (i,j) := by
  simp only [label, h i, h j, gap_opp]

theorem gap_sq (i j : ℕ) : ((gap i j ^ 2 : ℕ) : ℤ) = ((i : ℤ)-j)^2 := by
  unfold gap
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]

theorem label_cast (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    (label p (i,j) : ℤ) = ((i : ℤ)-j)^2 + ((p i : ℤ)-p j)^2 := by
  simp only [label, d2, Nat.cast_add, gap_sq]

theorem color_old {p : Equiv.Perm (Fin n)} {d : ℕ} (hc : (d : ℤ) ∈ colors p) :
    d ∈ old p := by
  obtain ⟨⟨i,j⟩,_,eq⟩ := mem_image.mp hc
  refine mem_image.mpr ⟨(i,j),mem_univ _,?_⟩
  exact Int.ofNat_injective ((label_cast p i j).trans eq)

theorem fresh [NeZero n] {p : Equiv.Perm (Fin n)} {i k : Fin n} {b : ℕ}
    (hi : 0 < i.val) (hb : 0 < b) (hx : gap (p i) k = b)
    (hne : d2 i b ∉ old p) (ok : k ≠ (p 0).rev) :
    (d2 i b : ℤ) ∈ gain p k := by
  have h0 : k ≠ p 0 := by
    rintro rfl
    apply hne
    refine mem_image.mpr ⟨(i,0),mem_univ _,?_⟩
    simp only [label, Fin.val_zero, gap_zero, hx]
  have hk : p i ≠ k := by
    intro h
    rw [h] at hx
    simp [gap] at hx
    omega
  have hy : i ≠ p.symm k := fun h => hk (by rw [h,Equiv.apply_symm_apply])
  have hi' : (0 : Fin n) < i := hi
  rw [gain, if_pos ⟨h0,ok⟩]
  refine mem_sdiff.mpr ⟨?_,fun h => hne (color_old h)⟩
  refine mem_image.mpr ⟨(0,i),mem_filter.mpr ⟨mem_univ _,hi'⟩,?_⟩
  let r := p * Equiv.swap 0 (p.symm k)
  have e : label r (0,i) = d2 i b := by
    simp only [label, r, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply,
      Equiv.swap_apply_of_ne_of_ne hi'.ne' hy, Fin.val_zero]
    rw [gap_swap 0, gap_zero, gap_swap k, hx]
  exact (label_cast r 0 i).symm.trans (congrArg (fun m : ℕ => (m : ℤ)) e)

theorem small_gain [NeZero n] {p : Equiv.Perm (Fin n)} (ht : Turn p) (he : Even n)
    (hn : ¬ Success p) (k : Fin n) : (gain p k).card ≤ 3 := by
  unfold gain
  split
  · rename_i ok
    by_contra! h
    let y := p.symm k
    have ky : p y = k := p.apply_symm_apply k
    have ny : y ≠ 0 := fun e => ok.1 (by rw [← ky,e])
    have ry : y ≠ (0 : Fin n).rev := fun e => ok.2 (by rw [← ky,e,ht 0])
    apply hn
    refine ⟨0,y,ny.symm,?_,h⟩
    rintro i (rfl|rfl) (e|e)
    · exact neq_rev he _ e.symm
    · exact ry e.symm
    · exact ry (by rw [← e,Fin.rev_rev])
    · exact neq_rev he _ e.symm
  · simp

end RookCredit

namespace RookCredit

open Finset
variable {n : ℕ}


/-- If a is n, the same table works for every first column. Otherwise a
is the first column. In two small cases tag selects a further subcase. -/
structure Ledger where
  a : ℕ
  tag : ℕ
  B : ℕ → ℕ → ℕ
  M : ℕ → ℕ → ℕ → ℕ
  Q : ℕ → ℕ
  W : ℕ → ℕ
  H : ℕ → ℕ
  r : ℕ → ℕ
  s : ℕ → ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  shift : ℕ

def allowed (n : ℕ) (A : Ledger) (i x : ℕ) : Bool :=
  decide ((A.a < n → ((i = 0 ↔ x = A.a) ∧ (i = opp n 0 ↔ x = opp n A.a))) ∧
    (A.tag = 0 ∨ side n x ≠ 0 ∨ (A.tag = 1 ↔ side n i < 6)))

def live (n a i : ℕ) : Bool := decide (n ≤ a ∨ (i ≠ a ∧ i ≠ opp n a))

def root (n : ℕ) (A : Ledger) := if A.a < n then 0 else n

def fee (n a : ℕ) (r : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if live n a i && live n a j && decide (i ≠ j ∧ j ≠ opp n i) then r (gap i j) else 0

def star (n : ℕ) (A : Ledger) (i x : ℕ) : ℕ :=
  if A.a < n ∧ i ≠ 0 then 4 * A.Q (d2 i (gap x A.a)) else 0

def anti (n : ℕ) (A : Ledger) (i x : ℕ) : ℕ :=
  if live n (root n A) i then 2 * A.Q (d2 (gap i (opp n i)) (gap x (opp n x))) else 0

def payable (n : ℕ) (A : Ledger) (i x : ℕ) : ℕ :=
  star n A i x + anti n A i x +
    (∑ j : Fin n, fee n (root n A) A.r i j) + (∑ y : Fin n, fee n A.a A.s x y)

def offer (n : ℕ) (A : Ledger) (i x b : ℕ) : ℕ :=
  if i = 0 ∨ b = 0 then 0 else
  if A.a < n ∧ b = gap x A.a then A.B i b else
  min (A.B i b)
    ((if x+b < n then A.M i b (x+b) else 0) + (if b ≤ x then A.M i b (x-b) else 0))

def credit (n : ℕ) (A : Ledger) (i x : ℕ) : ℕ :=
  ∑ b : Fin n, offer n A i x b

def charge (n : ℕ) (A : Ledger) (i x : ℕ) := payable n A i x + 4*A.H i

def dual (n : ℕ) (A : Ledger) (i x : ℕ) : Prop :=
  A.u (side n i) + A.v (side n x) + charge n A i x + charge n A (opp n i) (opp n x) ≤
    4 * credit n A i x + 4 * credit n A (opp n i) (opp n x) + A.shift

def rad (z : Fin n × Fin n) : ℕ := d2 z.1 z.2

structure Quota (n : ℕ) (A : Ledger) : Prop where
  zero : A.Q 0 = 0
  price : ∀ i b : ℕ, 0 < i → i < n → 0 < b → b < n → A.Q (d2 i b) ≤ A.r i + A.s b
  old : ∀ d : ℕ, (∑ z : Fin n × Fin n, if rad z = d then A.B z.1 z.2 else 0) ≤ A.Q d
  move : ∀ (k : Fin n) (d : ℕ),
    (∑ z : Fin n × Fin n, if rad z = d then A.M z.1 z.2 k else 0) ≤ A.W k

def fits [NeZero n] (p : Equiv.Perm (Fin n)) (A : Ledger) : Prop :=
  (A.a < n → (p 0).val = A.a) ∧ ∀ i : Fin n, allowed n A i (p i) = true

def netWeight [NeZero n] (p : Equiv.Perm (Fin n)) (A : Ledger) (k : Fin n) :=
  if k ≠ p 0 ∧ k ≠ (p 0).rev then A.W k else 0

def surplus (n : ℕ) (A : Ledger) (T : ℕ) : Prop :=
  n * A.shift + 24*T <
    (∑ i : Fin n, A.u (side n i)) + ∑ x : Fin n, A.v (side n x)

end RookCredit

namespace RookCredit

open Finset
variable {n : ℕ}


/-- At a prescribed positive distance from a column there are at most two destinations. -/
theorem two_sides {x b : ℕ} (hx : x < n) (hb : 0 < b) (f : ℕ → ℕ) (g : Fin n → ℕ)
    (h : ∀ k : Fin n, gap x k = b → f k ≤ g k) :
    (if x+b < n then f (x+b) else 0) + (if b ≤ x then f (x-b) else 0) ≤ ∑ k, g k := by
  by_cases inR : x+b < n
  · let r : Fin n := ⟨x+b,inR⟩
    have hr : f (x+b) ≤ g r := h r (by simp [gap,r])
    rw [if_pos inR]
    by_cases inL : b ≤ x
    · let l : Fin n := ⟨x-b,by omega⟩
      have hl : f (x-b) ≤ g l := h l (by simp only [gap, l]; omega)
      have ne : r ≠ l := by intro e; have := congrArg Fin.val e; simp [r,l] at this; omega
      have lower := sum_le_sum_of_subset (f := g) (subset_univ ({r,l} : Finset (Fin n)))
      rw [sum_insert (by simpa using ne), sum_singleton] at lower
      rw [if_pos inL]
      exact (Nat.add_le_add hr hl).trans lower
    · rw [if_neg inL,add_zero]
      exact hr.trans (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_univ _))
  · rw [if_neg inR,zero_add]
    by_cases inL : b ≤ x
    · let l : Fin n := ⟨x-b,by omega⟩
      have hl : f (x-b) ≤ g l := h l (by simp only [gap, l]; omega)
      rw [if_pos inL]
      exact hl.trans (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (mem_univ _))
    · rw [if_neg inL]
      exact Nat.zero_le _

variable [NeZero n]

theorem single_offer {A : Ledger} {p : Equiv.Perm (Fin n)} (hf : fits p A)
    (loss : ∀ i b : Fin n, A.M i b (p 0).rev ≤ A.H i) (i b : Fin n) :
    offer n A i (p i) b ≤
      (if d2 i b ∈ old p then A.B i b else 0) +
      (if gap (p i) (p 0).rev = b then A.H i else 0) +
      ∑ k : Fin n, if (d2 i b : ℤ) ∈ gain p k then A.M i b k else 0 := by
  unfold offer
  split
  · exact Nat.zero_le _
  rename_i pos
  by_cases ho : d2 i b ∈ old p
  · rw [if_pos ho]
    split
    · omega
    · exact (min_le_left _ _).trans (by omega)
  rw [if_neg ho, zero_add]
  split
  · rename_i o
    exfalso
    apply ho
    refine mem_image.mpr ⟨(i,0),mem_univ _,?_⟩
    simp only [label, Fin.val_zero, gap_zero, hf.1 o.1, o.2]
  apply (min_le_right _ _).trans
  have hp : 0 < i.val := by omega
  have hb : 0 < b.val := by omega
  let pen (k : Fin n) :=
    if k = (p 0).rev then (if gap (p i) (p 0).rev = b then A.H i else 0) else 0
  let paid (k : Fin n) := if (d2 i b : ℤ) ∈ gain p k then A.M i b k else 0
  have hbnd : ∀ k : Fin n, gap (p i) k = b → A.M i b k ≤ pen k + paid k := by
    intro k hg
    by_cases h : k = (p 0).rev
    · subst k
      simp only [pen, if_true, hg]
      exact (loss i b).trans (Nat.le_add_right _ _)
    · have hm := fresh hp hb hg ho h
      simp only [paid, if_pos hm]
      exact Nat.le_add_left _ _
  have lhs := two_sides (x := (p i).val) (p i).isLt hb (A.M i b) (fun k => pen k + paid k) hbnd
  rw [sum_add_distrib] at lhs
  simpa only [pen, paid, sum_ite_eq', mem_univ, if_true] using lhs

theorem account {α β : Type} [Fintype α] [DecidableEq β]
    (d : α → β) (w : α → ℕ) (T : Finset β) (q : β → ℕ)
    (h : ∀ b, (∑ z, if d z = b then w z else 0) ≤ q b) :
    (∑ z, if d z ∈ T then w z else 0) ≤ ∑ b ∈ T, q b := by
  have h' := sum_le_sum (s := T) (fun b _ => h b)
  rw [sum_comm] at h'
  simpa only [sum_ite_eq] using h'

theorem count_gain {A : Ledger} {p : Equiv.Perm (Fin n)} (quota : Quota n A)
    (ht : Turn p) (he : Even n) (hn : ¬ Success p) (k : Fin n) :
    (∑ z : Fin n × Fin n, if (rad z : ℤ) ∈ gain p k then A.M z.1 z.2 k else 0) ≤
      3 * netWeight p A k := by
  have h := account (fun z : Fin n × Fin n => (rad z : ℤ)) (fun z => A.M z.1 z.2 k)
    (gain p k) (fun _ => A.W k) (by
      intro d
      refine le_trans ?_ (quota.move k d.toNat)
      apply sum_le_sum
      intro z _
      by_cases e : (rad z : ℤ) = d
      · subst d; simp
      · rw [if_neg e]; exact Nat.zero_le _)
  rw [sum_const, smul_eq_mul] at h
  refine h.trans ?_
  unfold netWeight
  split
  · exact Nat.mul_le_mul_right _ (small_gain ht he hn k)
  · rename_i hh; simp [gain,hh]

theorem all_offers {A : Ledger} {p : Equiv.Perm (Fin n)} (hf : fits p A)
    (quota : Quota n A) (ht : Turn p) (he : Even n) (hn : ¬ Success p)
    (loss : ∀ i b : Fin n, A.M i b (p 0).rev ≤ A.H i) :
    (∑ i : Fin n, credit n A i (p i)) ≤
      (∑ d ∈ old p, A.Q d) + (∑ i : Fin n, A.H i) + 3 * (∑ k, netWeight p A k) := by
  have h := sum_le_sum (s := (univ : Finset (Fin n × Fin n)))
    (fun z _ => single_offer hf loss z.1 z.2)
  rw [sum_add_distrib, sum_add_distrib] at h
  conv_lhs at h => rw [Fintype.sum_prod_type]
  refine h.trans (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
  · exact account rad (fun z => A.B z.1 z.2) (old p) A.Q quota.old
  · rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro i _
    let b : Fin n := ⟨gap (p i) (p 0).rev,gap_lt _ _⟩
    have heq (j : Fin n) : gap (p i) (p 0).rev = j.val ↔ b = j := by
      change b.val = j.val ↔ b = j
      exact Fin.ext_iff.symm
    simp only [heq, sum_ite_eq, mem_univ, if_true, le_refl]
  · rw [sum_comm, mul_sum]
    exact sum_le_sum fun k _ => count_gain quota ht he hn k

end RookCredit

namespace RookCredit

open Finset
variable {n : ℕ}


def edgePay (A : Ledger) (p : Equiv.Perm (Fin n)) (e : Fin n × Fin n) :=
  (if e.2.val = 0 then star n A e.1 (p e.1) else 0) +
  (if e.2 = e.1.rev then anti n A e.1 (p e.1) else 0) +
  fee n (root n A) A.r e.1 e.2 + fee n A.a A.s (p e.1) (p e.2)

theorem edge_sum [NeZero n] (A : Ledger) (p : Equiv.Perm (Fin n)) :
    ∑ e, edgePay A p e = ∑ i : Fin n, payable n A i (p i) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  have zero (j : Fin n) : j.val = 0 ↔ j = 0 := by change j.val = (0 : Fin n).val ↔ j = 0; exact Fin.ext_iff.symm
  have cols := Equiv.sum_comp p (fun x : Fin n => fee n A.a A.s (p i) x)
  simp only [edgePay, payable, sum_add_distrib, zero, sum_ite_eq', mem_univ, if_true, cols]

theorem rev_live {a : ℕ} {i : Fin n} (hi : live n a i) : live n a i.rev := by
  rw [live, decide_eq_true_eq] at hi ⊢
  simp only [Fin.val_rev, opp] at hi ⊢
  omega

theorem fee_eq {a : ℕ} {r : ℕ → ℕ} {i j : Fin n}
    (li : live n a i) (lj : live n a j) (hne : i ≠ j) (sep : j ≠ i.rev) :
    fee n a r i j = r (gap i j) := by
  have ne : i.val ≠ j.val := fun e => hne (Fin.ext e)
  have s : j.val ≠ opp n i := fun e => sep (Fin.ext e)
  simp only [fee, li, lj, decide_eq_true (And.intro ne s), Bool.and_self, if_true]

theorem anti_pay {A : Ledger} {p : Equiv.Perm (Fin n)} (ht : Turn p)
    {i j : Fin n} (li : live n (root n A) i) (h : j = i.rev) :
    2 * A.Q (label p (i,j)) ≤ edgePay A p (i,j) := by
  subst j
  simp only [edgePay, if_true, anti, li, label, ht i]
  change 2 * A.Q (d2 (gap i (opp n i)) (gap (p i) (opp n (p i)))) ≤ _
  omega

variable [NeZero n] {p : Equiv.Perm (Fin n)} {A : Ledger}

theorem col_live (hf : fits p A) (ht : Turn p) {i : Fin n} (li : live n (root n A) i) :
    live n A.a (p i) := by
  by_cases ha : A.a < n
  · have z : i ≠ 0 ∧ i ≠ (0 : Fin n).rev := by
      simp only [live, root, if_pos ha, decide_eq_true_eq, opp] at li
      constructor <;> intro e <;> subst i <;> simp [Fin.val_rev] at li <;> omega
    have c1 : p i ≠ p 0 := fun h => z.1 (p.injective h)
    have c2 : p i ≠ (p 0).rev := fun h => z.2 (p.injective (h.trans (ht 0).symm))
    rw [live, decide_eq_true_eq, ← hf.1 ha]
    exact Or.inr ⟨fun e => c1 (Fin.ext e), fun e => c2 (Fin.ext e)⟩
  · simp [live, Nat.le_of_not_lt ha]

theorem reg_pay (hf : fits p A) (ht : Turn p) (hq : Quota n A)
    {i j : Fin n} (li : live n (root n A) i) (lj : live n (root n A) j)
    (hne : i ≠ j) (sep : j ≠ i.rev) :
    A.Q (label p (i,j)) ≤ edgePay A p (i,j) := by
  have hne' := p.injective.ne hne
  have sep' : p j ≠ (p i).rev := fun h => sep (p.injective (h.trans (ht i).symm))
  have h : A.Q (label p (i,j)) ≤ A.r (gap i j) + A.s (gap (p i) (p j)) :=
    hq.price _ _ (Nat.pos_of_ne_zero (gap_ne hne)) (gap_lt i j)
      (Nat.pos_of_ne_zero (gap_ne hne')) (gap_lt (p i) (p j))
  unfold edgePay
  simp only [fee_eq li lj hne sep, fee_eq (col_live hf ht li) (col_live hf ht lj) hne' sep']
  omega

theorem outer_pay (hf : fits p A) (ha : A.a < n) {i : Fin n} (hi : i ≠ 0) :
    4 * A.Q (label p (i,0)) ≤ edgePay A p (i,0) := by
  have ne : i.val ≠ 0 := fun e => hi (Fin.ext e)
  simp only [edgePay, star, label, hf.1 ha, Fin.val_zero, gap_zero, if_true,
    if_pos (And.intro ha ne)]
  omega

end RookCredit

namespace RookCredit

open Finset
variable {n : ℕ} [NeZero n]

variable {p : Equiv.Perm (Fin n)} {A : Ledger}

/-- A single orbit suffices to pay for each distance. This holds even when
several orbits produce the same squared norm. -/
theorem pay_label (he : Even n) (ht : Turn p) (hf : fits p A) (hq : Quota n A)
    (d : ℕ) (hd : d ∈ old p) :
    4 * A.Q d ≤ ∑ e ∈ (univ.filter (fun e => label p e = d)), edgePay A p e := by
  let pool := univ.filter (fun e => label p e = d)
  change _ ≤ ∑ e ∈ pool, edgePay A p e
  have mem (i j : Fin n) (e : label p (i,j) = d) : (i,j) ∈ pool :=
    mem_filter.mpr ⟨mem_univ _,e⟩
  by_cases zd : d = 0
  · rw [zd,hq.zero,mul_zero]; exact Nat.zero_le _
  have touch (i : Fin n) (ha : A.a < n) (e : label p (i,0) = d) :
      4 * A.Q d ≤ ∑ z ∈ pool, edgePay A p z := by
    have hn : i ≠ 0 := by
      rintro rfl
      apply zd
      rw [← e]
      simp [label,gap,d2]
    have hh := outer_pay hf ha hn
    rw [e] at hh
    exact hh.trans (single_le_sum (f := edgePay A p) (fun _ _ => Nat.zero_le _) (mem i 0 e))
  have outside (x y : Fin n) (e : label p (x,y) = d)
      (hy : ¬live n (root n A) y) : 4 * A.Q d ≤ ∑ z ∈ pool, edgePay A p z := by
    have ha : A.a < n := by
      by_contra! h
      simp [root,live,not_lt_of_ge h] at hy
    rw [root, if_pos ha,live,decide_eq_true_eq] at hy
    by_cases y0 : y = 0
    · exact touch x ha (by rw [← y0]; exact e)
    have yl : y.rev = 0 := by
      apply Fin.ext
      simp only [Fin.val_rev,Fin.val_zero]
      have hh : y.val ≠ 0 := fun h => y0 (Fin.ext h)
      unfold opp at hy
      omega
    exact touch x.rev ha (by rw [← yl,lab_opp ht,e])
  obtain ⟨⟨i,j⟩,_,e⟩ := mem_image.mp hd
  have ij : i ≠ j := by
    rintro rfl
    apply zd
    rw [← e]
    simp [label,gap,d2]
  have e' := (lab_flip p i j).trans e
  have ei := (lab_opp ht i j).trans e
  have ej := (lab_opp ht j i).trans e'
  by_cases li : live n (root n A) i
  case neg => exact outside j i e' li
  by_cases lj : live n (root n A) j
  case neg => exact outside i j e lj
  have nij : (i,j) ≠ (j,i) := fun h => ij (congrArg Prod.fst h)
  by_cases opps : j = i.rev
  · have other : i = j.rev := by rw [opps, Fin.rev_rev]
    have a := anti_pay ht li opps
    have b := anti_pay ht lj other
    rw [e] at a
    rw [e'] at b
    have sub : {(i,j),(j,i)} ⊆ pool := by
      simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem _ _ e,mem _ _ e'⟩
    have hh := sum_le_sum_of_subset (f := edgePay A p) sub
    rw [sum_insert (by simpa using nij), sum_singleton] at hh
    omega
  have other : i ≠ j.rev := fun h => opps (by rw [h,Fin.rev_rev])
  have ri := rev_live li
  have rj := rev_live lj
  have a := reg_pay hf ht hq li lj ij opps
  have b := reg_pay hf ht hq lj li ij.symm other
  have c := reg_pay hf ht hq ri rj (Fin.rev_injective.ne ij) (Fin.rev_injective.ne opps)
  have f := reg_pay hf ht hq rj ri (Fin.rev_injective.ne ij.symm) (Fin.rev_injective.ne other)
  rw [e] at a
  rw [e'] at b
  rw [ei] at c
  rw [ej] at f
  have sub : {(i,j),(j,i),(i.rev,j.rev),(j.rev,i.rev)} ⊆ pool := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem _ _ e,mem _ _ e',mem _ _ ei,mem _ _ ej⟩
  have hh := sum_le_sum_of_subset (f := edgePay A p) sub
  have p1 : (i,j) ∉ ({(j,i),(i.rev,j.rev),(j.rev,i.rev)} : Finset (Fin n × Fin n)) := by
    simp [ij,neq_rev he i,other]
  have p2 : (j,i) ∉ ({(i.rev,j.rev),(j.rev,i.rev)} : Finset (Fin n × Fin n)) := by
    simp [opps,neq_rev he j]
  have p3 : (i.rev,j.rev) ∉ ({(j.rev,i.rev)} : Finset (Fin n × Fin n)) := by
    simp [Fin.rev_injective.ne ij]
  rw [sum_insert p1,sum_insert p2,sum_insert p3,sum_singleton] at hh
  omega

theorem pay_all (he : Even n) (ht : Turn p) (hf : fits p A) (hq : Quota n A) :
    4 * (∑ d ∈ old p, A.Q d) ≤ ∑ i : Fin n, payable n A i (p i) := by
  have h := sum_le_sum (s := old p) (pay_label he ht hf hq)
  rw [sum_fiberwise_of_maps_to (s := univ) (t := old p)
    (fun e he => mem_image_of_mem (label p) he) (edgePay A p), edge_sum] at h
  rw [mul_sum]
  exact h

end RookCredit

namespace RookCredit

open Finset
variable {n : ℕ}

variable {A : Ledger} {p : Equiv.Perm (Fin n)}

theorem reverse_total (ht : Turn p) (f : ℕ → ℕ → ℕ) :
    (∑ i : Fin n, f (opp n i) (opp n (p i))) = ∑ i : Fin n, f i (p i) := by
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n)) (fun i => f i (p i))]
  exact sum_congr rfl fun i _ => by rw [Fin.revPerm_apply,ht i]; rfl

theorem by_ledger [NeZero n] (he : Even n) (ht : Turn p) (hf : fits p A) (hq : Quota n A)
    (loss : ∀ i b : Fin n, A.M i b (p 0).rev ≤ A.H i)
    (pairs : ∀ i x : Fin n, allowed n A i x → dual n A i x)
    (hs : surplus n A (∑ k, netWeight p A k)) : Success p := by
  by_contra hn
  have fresh_bound := all_offers hf hq ht he hn loss
  have old_bound := pay_all he ht hf hq
  have s := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => pairs i (p i) (hf.2 i))
  change (∑ i : Fin n, (A.u (side n i) + A.v (side n (p i)) + charge n A i (p i) +
      charge n A (opp n i) (opp n (p i)))) ≤
    ∑ i : Fin n, (4 * credit n A i (p i) + 4 * credit n A (opp n i) (opp n (p i)) + A.shift) at s
  have perm := Equiv.sum_comp p (fun x => A.v (side n x))
  simp only [sum_add_distrib, ← mul_sum, reverse_total ht (charge n A), reverse_total ht (credit n A),
    perm, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at s
  simp only [charge, sum_add_distrib, ← mul_sum] at s
  unfold surplus at hs
  omega

theorem reflected (p : Equiv.Perm (Fin n)) : colors (Fin.revPerm * p) = colors p := by
  unfold colors
  apply congrArg (Finset.image · _)
  funext q
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp only [Nat.cast_add]
  ring

theorem normalize [NeZero n] (f : ∀ q : Equiv.Perm (Fin n), Turn q → (q 0).val < n/2 → Success q)
    (he : Even n) (ht : Turn p) : Success p := by
  by_cases e : (p 0).val < n/2
  · exact f p ht e
  have lt : ((Fin.revPerm * p : Equiv.Perm (Fin n)) 0).val < n/2 := by
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    obtain ⟨m,hm⟩ := he
    omega
  have tr : Turn (Fin.revPerm * p) := by
    intro i
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply,ht i]
  obtain ⟨x,y,ne,legal,h⟩ := f _ tr lt
  rw [mul_assoc, reflected, reflected] at h
  exact ⟨x,y,ne,legal,h⟩

end RookCredit

namespace RookCredit

open Finset
variable {n : ℕ}


/-- n is deliberately an external parameter. Every word is passed through
the same counting proof even if the supplied data are malformed. -/
structure Table where
  a : ℕ
  tag : ℕ
  many : Bool
  shift : ℕ
  width : ℕ
  arity : ℕ
  slotBits : ℕ
  indexBits : ℕ
  handles : ℕ
  slots : ℕ
  entries : ℕ
  weights : ℕ
  losses : ℕ
  rows : ℕ
  cols : ℕ
  lefts : ℕ
  rights : ℕ

def readAt (w base i : ℕ) : ℕ := (w >>> (base*i)) % (2^base)

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => allN f k && f k

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

theorem allN_spec {f : ℕ → Bool} {m : ℕ} :
    allN f m = true ↔ ∀ i < m, f i = true := by
  induction m with
  | zero => simp [allN]
  | succ m ih =>
    rw [allN,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,k⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with g|rfl
      · exact h i g
      · exact k
    · exact fun h => ⟨fun i hi => h i (by omega),h m (by omega)⟩

theorem total_spec (f : ℕ → ℕ) (m : ℕ) : total f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total,ih,sum_range_succ]

theorem total_fin (f : ℕ → ℕ) (m : ℕ) : total f m = ∑ i : Fin m, f i := by
  rw [total_spec,Fin.sum_univ_eq_sum_range]

/-- Shared lookup from a squared distance to a short address.
Correctness uses only the coverage tests on the decoded entries. -/
def rankWord : ℕ := 0x115400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114c004330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022900000000219000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114400000000000004310010300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228000000000000000000021800000000205800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113c00000000000000000000000042f00000000000001028003e6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002270000000000000000000000000000002170000000000000000000204800000001f2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011340000000000000000000000000000000000042d000000000000000000000000102000000000000003e4000f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002260000000000000000000000000000000000000000021600000000000000000000000000000020380000000000000000001f1800000001df800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000112c000000000000000000000000000000000000000000000042b0000000000000000000000000000000000010180000000000000000000000003e200000000000000ef80039d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002250000000000000000000000000000000000000000000000000000215000000000000000000000000000000000000000002028000000000000000000000000000001f080000000000000000001de800000001ce000000000000000000000000000000000000000000000000000000000000112400000000000000000000000000000000000000000000000000000000042900000000000000000000000000000000000000000000001010000000000000000000000000000000000003e00000000000000000000000000ef0000000000000039b000de00000000000000000000002240000000000000000000000000000000000000000000000000000000000000002140000000000000000000000000000000000000000000000000000201800000000000000000000000000000000000000001ef8000000000000000000000000000001dd8000000000000000111dcd000000001bb8000000000000000000000000000000000000000000000000000000427000000000000000000000000000000000000000000000000000000000100800000000000000000000000000000000000000000000003de000000000000000000000000000223000000ee800000000000000000000000039900000000000000dd800356000000000000000021300000000000000000000000000000000000000000000000000000000000000020080000000000000000000000000000000000000000000000000001ee800001114000000000000000000000000000000001dc8000000000000000000000000000001cc00000000000425000001ba800000001aa800000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000222000000000003dc00000000000000000000000000000000000000000000000ee0000000000000000000000212000000000003970000000000000000000000000dd00000000000000354000cd400000000001ff800000000000000000000000000110c000000000000000000000000000000001ed80000000000000000000000000000000000000000000000000001dbc23000000000000000000000000000000000000001cb0000000000000000000000000000001b9800000ff800000000001a98000000019a000000000000000000000000000000000000000000003da0000000000000000000000000000000000000021100000000000000000ed8000000000000000000000000000000000000000000000039500000000000001109fe80000000000000000dc800000000000000000000000035200000000000000ccc00310000001ec8000000000000000000000421000000000000000000000000000000000000001da80000000000000000000000000000022080000000000000000ff1ca000000000000000000000000000000000000000001b88000000000000000000000000000001a8bd8000002100000000019900000000187800000000000000000000000000000000000000ed0000000000000000000000000000000001fd800000000000000000000039300000000000000000000000000000000000000000000000dc00041f000001eb80000000000000000000003500000000000000000220000000cc4000000000000030e000bc5d980000000000000000fe800000000000000000000000000000000000000000001c9000000000000000000020f00000000000000000000003d6000001b78000010fc000000000000000000000000000000001a78000000000000000000000000000ec998000000000000000000018680000000178000000000000000000000041d00000000391000000000000000021f000000001ea8000000000000000000000000000db800000000000000000000000000000000000000000fe40034e000001d88000000000000000000000000000cbe0e000000000000000010f40030c00000000000000bbdc82d2000000003d400000000000000000000000000000000000000000000000001b6800000001fc0000000000000000000000000000ec00041b000001a68000000000000000000000000000000000000000019700000000000000000001e9b8f00000185800000000000000000017700000000168800000fdc0000000000000000000db20d00000000000000000001d780000000000000000000000000000000034c0000000000000000000000000000003d200000000000000cb5c700000000000000000001fb0000000000030a0000000000000000000000000bb400000000001b5ad0000ac40000000000000000000000000000000000000000000000000000001a58000010f00000000000000000000fd60cb8d000000000000000019600000000000000000000000000000000000000000184800000001d7000000da800000000001760000000000000000000167bd100000158418000001fa0000000000034a00000000000000001c6000000000000000000000000000000000000000cac0000000000000000000eb40000000000000000000001b4b08000001e8000000fcc0000000000000000000bac00000000000000000000021dace000001a4b8b000abc00295000000000000000000000000000000417000001d600000000195000000001f93cf00000000000000da000000000000000000000018380000000000000000000000000000000000000000175000000000003480000000000000000166800000eac00000000001570000000014a00000000000000000ca400000000001b380000000000416000000000000010e800000000000003060000000038a000001f880000000000000000001a3bce000ba400000000000000000000020a800000000002cc0000000000000000000000000ab594000000000002930009cc00000000000000000010e5c4800000001e6c14000ea9828000000000000000000000346000000000000000000000000000174000000001f800000000000000000001b300000000165800000c9c003cc000000003880010e156000000000000000000014900000000139000000fbc00304000001a28000000021b8000000000000000000000000000001e5800000b9c0000000000000000000ea5c380000000193000000000002ca00000000000000000000000000021b000000aac000000000000034400000181a91000000000000009c400256000001b280000000000386000000000000000017300000000000000000c9400000000001e50000010d5f70000000016480000000000413000001a1800000ea00000000000155302000d91c280000000000000000fb5483c9000000000000010d1380000000012a800000b959200000000000412000001d3800000001f600000000000342000001e42c8000001b1800000000000000000018080000000000000000aa40041100000000000000e98000000000000028f000c8e08000000001720000009bdc2000000001a0a540008e800000000000000000000020780000000163800000fac0030000000000000000002070000000000040d0000015438300000191000000000003c7000001b1340000b8d4700000000000000000fa8000000000013700000000000000000001298000000011cac600000000000000001d280000000000000000c84000000000019fbc6000a9c00000000001f48000000017100000000000382000e900028d000001e2800000001f4000000000002ff0009b5b080000000162800000f9d90252000001d18000008e1c0a1e000000000000000000000000000153000000b840000000000000000000d8000000000000003c4000001463800000019f000000c7c00000000001e1ac40000013600000000000000000000003c200000128800000001bf8000000011b800000a950e8000000000033d000000002fe0000018f000000000003c1000001d128b000d7c000000000016180000000000000000000000000009ac000000000019e000000b81bf00000000000250000c7552000000000000000008d8000000000000021c0008000037d00000000000000001452c2000001d0800000d780000000000000000000e816f800000001352fd000001cf80000000000000000a8c0000000000127b7c000e7800000000000000000000011a80000000160800000c710da89000000ff800000b797e0000000000033b0000000037b000000000000009a40000000000151000000001ae8000000018d8000000000024e0000019d2c0000000002fb0000016e8000008d144000000000000000000000021a000000000000007f9bd1e4000001ae379000a8534000000000000000000017d0000000015f800000b7000000000001268000000018d00000000000287000001ad8000000011980000000000000000000002f9000d690c8000000000000000099cfeabe000000f1800000000000000000019c800000d64000000000000024c000001430000000018c800000d6000338000001ab8000008c8000000000015e8000000000000000000133218000c60002f8000000000000007f000000000000001e200073000285000001258000000018b800000001502bc0000017b8000000000000000000118b3700000000000000994000000000019b000000b6d0b800000000002f600000142000000000fd800000a7c0024a000000f0800000000e580000000000000000c596d000000000000000008c132000000000000000000018aabb000000002830000014f21600000000000000b6400000000001248000007e8000000000018a0000000017a9e00000015d000000728001b200000117800000a7541000000000002f4000c4c0000000000189000000c450a80000000000248000b617980000000000000000000fc8000000013180000000000281000000ef8000008b96b800000000e4800000000d8800000000000000000000000000000123a14000a700000000000000000000989402b9000000000000007e0002f20000016b00000000116800000000001de0000014d8000000015c00000072000246000000001b000066509800000000000000000016a800000000002b7000a6800000000000fb8000008b000000000000000000000013f800000000ee800000984000000000014c800000b50e3a1200000000000000000d7ab6000000cc000000b4c0027e000001158000007d800000000001302450000000000000000000000000000001dc000000002b50000010880000000000000000718000000000015a0000008a8001ae0000012200000065cfa9830000000027d000000000000000015980000000000000000000eda100000012f8000000015900000000114a43000000e2800000a6000000000000000000007d0d680000000000000000978cb27c000000c100000000107800000001211da0008a000000000000000000000013d8000000012e80000071000000000000f9800000a5c00000000000001ac0000014b20e0000011380000065400000000000ec9810005a53d0000000000000000000000000000001208000007c8e1a79000000000000008990680000000000000000000d580000000000000000970001d8000000ca27800000000000000000c0000000000b40000000012da0c00070800277000001200000000013b000000000002750009693a1aa000000eb800000894000000000000023f00064d05800000000000000000000017f000000e080000059c0015300000112000000000000000000012c9d6000000d4a0a000000f88000009600023e0000000000000088cc90000000000000000070000000000000bf00000095d04800000000b30000007c0a9000000000001a80000000000000000000000000000000000000011ea08000644df80000000000000000000f79d50000000017d0000000000000000111000000594d3800000000001510004f4000000000011e0000006f80023b000000c8000000000002070000000000000000110800000000be000000000001a6000000f7000000880b2000000000de9d4000000a80000000009e00000063c00000000000002060007b40000000000000000000000d297b000000e98000006f1028000000010f80000058cf600000000000000000000c714f000000000000004ec00128000000001a40007acdd800000000bd000000000000000000000020400000000000000000b100000063501800000000000000006e8a7202000000000000007a89d000000000939790000010080000000000000000000f4800000000c6000000584001a3000000e90000007a0000000000000014d00000000000000000bc0000004e4001d10000000012600044cd100000000000000000000b0000000000e800000079cdc800000000f3000000794a6177000000001a1000000c58000000009c0000006e0000000000009280000057c8900000000000000000000d01cf000000bb0000006280014b000000e700000000000000000000001cd0004dc0019f000000af00000000000124000000c4975000444db8fe00000000000000000a5000000000000000006d800000000000000000005749b000000000ba19e00000000000000000918000006d400000000000881490000007e800000000000000006d0ae173000000d98000004d40019d000000000000006200000000000000122000000a4000000000b900000043c00000000000c38fc0003a8000000000009a000000000ce000000000001710006180014700000090800000000cd8000000000019a00000087000000000b80000004cc7d8000000007480000056ca30000000000000000000000120000000c2800000000000000000000000000043499000000000b7945000000c20fa000000000000003a0000da0000008f96e00056800000000000000000004c4a20000000008600000000000000000000ac8000000007c96d0000000011e000000739430000006c800000560000000000000016c00042c00000000000b5800000000a116a0000008e8f80004c0000000000000000000039800000000000000d800032085000000000ab8000000009791c000000000000005587b80000000000000000000aa80000000072800000424001410000006b8000005506380000000000000000000a00f600000097000000000000000000008411b00039000000000000000000004b49f8d6000000000000003187a8b70000008d00000041c960000000000013e00000071800000000000000004ac001190000006a8f400000083000000000628000000005b0000000008c000000388000000000000000000041479800000000000d40004a8000000000009480000031000000000000708b5000294000f2000000000000000000011700000069800000410000000000008b00000038061800000000001150000005a00000000052000000000000d20000008a0f100040c6f800000000000000003080000000000081000000000780b30000006880000028c0009700000000000000000808ef00000060800000400000000000006f0d00003fc5900000000000000000000510000000004b0ee000300000000000006780000000076800000000000b10000006e8ec000000000000002845f8ce0000000009500021c758000000000000000000058000000000668000002f80000000000050000000370000000000004a0cc000000430af0000005e80000036c000000000006580000027c00000000000000000002f057093000000000000002140007a000000650000000004f000000000000ad00000000000000000490000002ec000c9000000420000002743c8000000005d00000000000000000000000910002e4000ac0000004e00000020c5c000000000000780001b0558000000004800000026c00000000000000aa00000041000000000000000000003b88f00000035800000000000a90000000000000020454000000000470a7000000530760000004d0000001a80005e0000004008d00026400000000000000000000003a800000000460000001fc348000000002e8000002600008b000000000740000003f000000000450000001a0000000000000005c00014c39800000000448000000000008800000033800000000000720000002d8000001f4290000000000000000019838800000000000000001f00005a0000003d8700001443284800000000000000000378000000002c8000001900006e000000280000000002380000000031858000000368000000000000000013c000000000002b8460000f43100000000000000000184270560000003000000017c228000000001e000000134000000000000005500000000044000000260000000ec000340000002a00000012c21800000000000000000001d0000000001984200012800000000000248000000e420800000000000320000a8000400000001c0000000001f8000000001883e0000dc14800000000000000000001b030000000000000000a000022000000178000000d4000000000001382e00000010800000000168000000980002c0000001582000006c12800000000000000000900f8000000000d00000008c0001e000000000000000640e8150000000001c0000000c0000000000a00000005c000000000000b01300003c000000000000900000000007011000000080000000340000a0000000600000002c04800000000000080000180380000000002800000010000030000000100000000400000
def slot (T : Table) (d j : ℕ) :=
  readAt T.slots T.slotBits (readAt rankWord 11 d*T.arity+j)
def handle (T : Table) (z : ℕ) := readAt T.handles T.indexBits z
def count (n : ℕ) (T : Table) := if T.a < n ∧ T.many = true then n else 1
def atK (n : ℕ) (T : Table) (k : ℕ) := if T.a < n ∧ T.many = true then k else 0
def stake (n : ℕ) (T : Table) (z : ℕ) := readAt T.entries T.width (handle T z*(count n T+1))
def share (n : ℕ) (T : Table) (z k : ℕ) :=
  if stake n T z = 0 then 0 else readAt T.entries T.width (handle T z*(count n T+1)+1+k)
def toll (n : ℕ) (T : Table) (d : ℕ) :=
  total (fun j => stake n T (slot T d j)) T.arity
def vote (n : ℕ) (T : Table) (z k : ℕ) :=
  if T.a < n ∧ k = opp n T.a then 0 else share n T z (atK n T k)

def book (n : ℕ) (T : Table) : Ledger where
  a := T.a
  tag := T.tag
  B := fun i b => stake n T (i*n+b)
  M := fun i b => vote n T (i*n+b)
  Q := toll n T
  W := fun k => readAt T.weights 16 (atK n T k)
  H := readAt T.losses 16
  r := readAt T.rows 16
  s := readAt T.cols 16
  u := readAt T.lefts 16
  v := readAt T.rights 16
  shift := T.shift

def testBlock (n : ℕ) (T : Table) (i b : ℕ) : Bool :=
  let d := d2 i b
  let z := i*n+b
  (decide (i = 0 ∨ b = 0 ∨ toll n T d ≤ readAt T.rows 16 i + readAt T.cols 16 b)) &&
  (decide (stake n T z = 0) ||
    ((!allN (fun j => decide (slot T d j ≠ z)) T.arity) &&
      (decide (T.a < n ∨ share n T z 0 ≤ readAt T.losses 16 i)) &&
      allN (fun k => decide (total (fun j => share n T (slot T d j) k) T.arity ≤
        readAt T.weights 16 k)) (count n T)))

def testPrices (n : ℕ) (T : Table) : Bool :=
  decide (toll n T 0 = 0) && allN (fun i => allN (testBlock n T i) n) n

def earned (n : ℕ) (A : Ledger) (i x : ℕ) : ℕ := total (offer n A i x) n

def spent (n : ℕ) (A : Ledger) (i x : ℕ) : ℕ :=
  star n A i x + anti n A i x +
    total (fee n (root n A) A.r i) n + total (fee n A.a A.s x) n + 4*A.H i

def allowance (n : ℕ) (A : Ledger) :=
  total A.W n - A.W A.a - A.W (opp n A.a)

def testTotal (n : ℕ) (A : Ledger) : Bool :=
  decide (n*A.shift + 24 * allowance n A <
    total (fun i => A.u (side n i)) n + total (fun x => A.v (side n x)) n)

end RookCredit

namespace RookCredit

open Finset
variable {n : ℕ}


def key (z : Fin n × Fin n) := z.1.val*n + z.2.val

theorem key_inj (n : ℕ) : Function.Injective (key (n := n)) := by
  have lt (i j k l : Fin n) (h : i < j) : key (i,k) < key (j,l) := by
    have e := Nat.mul_le_mul_right n (show i.val+1 ≤ j.val from h)
    rw [Nat.succ_mul] at e
    simp only [key]
    omega
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  rcases lt_trichotomy i j with hl|rfl|hg
  · exact False.elim ((lt i j k l hl).ne h)
  · simp only [key] at h
    have e : k = l := Fin.ext (Nat.add_left_cancel h)
    rw [e]
  · exact False.elim ((lt j i l k hg).ne h.symm)

variable {T : Table}

def Listing (n : ℕ) (T : Table) : Prop :=
  ∀ i b : ℕ, i < n → b < n → stake n T (i*n+b) ≠ 0 →
    ∃ j < T.arity, slot T (d2 i b) j = i*n+b

/-- The supplied list for a radius only has to cover every active pair.
Extra positions and repetitions make the subsequent upper bound larger. -/
theorem cover_sum (lst : Listing n T) (w : ℕ → ℕ)
    (hz : ∀ z, stake n T z = 0 → w z = 0) (d : ℕ) :
    (∑ z : Fin n × Fin n, if rad z = d then w (key z) else 0) ≤
      total (fun j => w (slot T d j)) T.arity := by
  let t : Finset (Fin n × Fin n) := univ.filter (fun z => rad z = d ∧ stake n T (key z) ≠ 0)
  have eq : (∑ z : Fin n × Fin n, if rad z = d then w (key z) else 0) =
      ∑ z ∈ t, w (key z) := by
    unfold t
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : stake n T (key z) = 0
    · simp [h,hz _ h]
    · simp [h]
  rw [eq, total_spec, ← sum_image (key_inj n).injOn]
  have sub : t.image key ⊆ (range T.arity).image (slot T d) := by
    intro z hz'
    obtain ⟨⟨i,b⟩,h,rfl⟩ := mem_image.mp hz'
    obtain ⟨e,hn⟩ := (mem_filter.mp h).2
    obtain ⟨j,hj,hj'⟩ := lst i b i.isLt b.isLt hn
    refine mem_image.mpr ⟨j,mem_range.mpr hj,?_⟩
    rw [← e]
    exact hj'
  exact (sum_le_sum_of_subset (f := w) sub).trans
    (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _))

theorem priced {n : ℕ} {T : Table} (h : testPrices n T) (i b : ℕ) (hi : i < n) (hb : b < n) :
    testBlock n T i b = true :=
by
  rw [testPrices, Bool.and_eq_true] at h
  have row := allN_spec.mp h.2 i hi
  exact allN_spec.mp row b hb

theorem block_info (h : testPrices n T) {i b : ℕ} (hi : i < n) (hb : b < n)
    (hn : stake n T (i*n+b) ≠ 0) :
    (∃ j < T.arity, slot T (d2 i b) j = i*n+b) ∧
    (T.a < n ∨ share n T (i*n+b) 0 ≤ readAt T.losses 16 i) ∧
    (∀ k < count n T,
     total (fun j => share n T (slot T (d2 i b) j) k) T.arity ≤ readAt T.weights 16 k) := by
  have e := priced h i b hi hb
  simp only [testBlock, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨cover,loss⟩,ok⟩ := e.2.resolve_left hn
  refine ⟨?_,loss,fun k hk => of_decide_eq_true (allN_spec.mp ok k hk)⟩
  by_contra! bad
  have hall : allN (fun j => decide (slot T (d2 i b) j ≠ i*n+b)) T.arity = true :=
    allN_spec.mpr (fun j hj => decide_eq_true (bad j hj))
  simp only [hall, Bool.not_true] at cover
  contradiction

theorem listed (h : testPrices n T) : Listing n T :=
  fun _ _ hi hb hn => (block_info h hi hb hn).1

theorem vote_off (n : ℕ) (T : Table) (z k : ℕ) (hz : stake n T z = 0) :
    vote n T z k = 0 := by simp [vote,share,hz]

theorem atK_lt (T : Table) (k : Fin n) : atK n T k < count n T := by
  unfold atK count
  split
  · exact k.isLt
  · decide

theorem quota_of_test (h : testPrices n T) : Quota n (book n T) where
  zero := by
    rw [testPrices,Bool.and_eq_true] at h
    exact of_decide_eq_true h.1
  price := by
    intro i b pi hi pb hb
    have hp := priced h i b hi hb
    rw [testBlock,Bool.and_eq_true] at hp
    have v := of_decide_eq_true hp.1
    exact (v.resolve_left pi.ne').resolve_left pb.ne'
  old := fun d => cover_sum (listed h) (stake n T) (fun _ e => e) d
  move := by
    intro k d
    by_cases has : ∃ z : Fin n × Fin n, rad z = d ∧ stake n T (key z) ≠ 0
    · obtain ⟨⟨i,b⟩,e,hn⟩ := has
      subst d
      have ht := (block_info h i.isLt b.isLt hn).2.2 (atK n T k) (atK_lt T k)
      have le := cover_sum (listed h) (fun z => vote n T z k)
        (fun z hz => vote_off n T z k hz) (d2 i b)
      apply le.trans
      apply le_trans _ ht
      rw [total_spec,total_spec]
      apply sum_le_sum
      intro j _
      unfold vote
      split
      · exact Nat.zero_le _
      · exact le_rfl
    · have eq (z : Fin n × Fin n) :
          (if rad z = d then (book n T).M z.1 z.2 k else 0) = 0 := by
        split
        · rename_i e
          have hz : stake n T (key z) = 0 := by
            by_contra hz
            exact has ⟨z,e,hz⟩
          exact vote_off n T (key z) k hz
        · rfl
      simp only [eq,sum_const_zero,Nat.zero_le]

theorem loss_of_test [NeZero n] (h : testPrices n T)
    {p : Equiv.Perm (Fin n)} (hf : fits p (book n T)) (i b : Fin n) :
    (book n T).M i b (p 0).rev ≤ (book n T).H i := by
  by_cases hz : stake n T (i.val*n+b.val) = 0
  · change vote n T (i.val*n+b.val) (p 0).rev ≤ _
    rw [vote_off _ _ _ _ hz]; exact Nat.zero_le _
  have h1 := (block_info h i.isLt b.isLt hz).2.1
  change vote n T (i.val*n+b.val) (p 0).rev ≤ readAt T.losses 16 i
  rw [vote]
  by_cases ha : T.a < n
  · have e : (p 0).val = T.a := hf.1 ha
    rw [if_pos (And.intro ha (show (p 0).rev.val = opp n T.a by rw [← e]; rfl))]
    exact Nat.zero_le _
  · simp only [if_neg (not_and_of_not_left _ ha),atK]
    exact h1.resolve_left ha

end RookCredit

namespace RookCredit

def once (A : Ledger) (i b : ℕ) : ℕ :=
  if i = 0 ∨ b = 0 then 0 else min (A.B i b) (A.M i b 0)

def twice (A : Ledger) (i b : ℕ) : ℕ :=
  if i = 0 ∨ b = 0 then 0 else min (A.B i b) (A.M i b 0+A.M i b 0)

def boost (A : Ledger) (i b : ℕ) : ℕ := twice A i b - once A i b

def quick (n : ℕ) (A : Ledger) (i x : ℕ) : ℕ :=
  total (once A i) (max x (opp n x)+1) + total (boost A i) (min x (opp n x)+1)

def takes (n : ℕ) (A : Ledger) (i x : ℕ) :=
  if A.a < n then earned n A i x else quick n A i x

def inspectCell (n : ℕ) (A : Ledger) (i x : ℕ) : Bool :=
  !allowed n A i x || decide (
    A.u (side n i) + A.v (side n x) + spent n A i x + spent n A (opp n i) (opp n x) ≤
    4 * takes n A i x + 4 * takes n A (opp n i) (opp n x) + A.shift)

def checkRows (n : ℕ) (T : Table) (lo len : ℕ) : Bool :=
  allN (fun i => allN (inspectCell n (book n T) (lo+i)) n) len

open Finset
variable {n : ℕ} {T : Table}

theorem prefix_total (f : ℕ → ℕ) {m : ℕ} (h : m ≤ n) :
    total f m = ∑ j ∈ range n, if j < m then f j else 0 := by
  have e : (range n).filter (fun j => j < m) = range m := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [total_spec, ← sum_filter,e]

theorem takes_eq {x : ℕ} (hx : x < n) (i : ℕ) :
    takes n (book n T) i x = credit n (book n T) i x := by
  unfold takes
  split
  · exact total_fin _ _
  rename_i ha
  have h : ¬T.a < n := ha
  have uniform (b k : ℕ) : (book n T).M i b k = (book n T).M i b 0 := by
    simp [book,vote,atK,h]
  rw [credit,Fin.sum_univ_eq_sum_range (offer n (book n T) i x),quick,
    prefix_total _ (show max x (opp n x)+1 ≤ n by unfold opp; omega),
    prefix_total _ (show min x (opp n x)+1 ≤ n by omega),← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  unfold boost twice once offer
  rw [uniform b (x+b),uniform b (x-b)]
  unfold opp
  split_ifs <;> omega

theorem flip_dual {A : Ledger} (i x : Fin n)
    (h : dual n A (opp n i) (opp n x)) : dual n A i x := by
  have rev (j : Fin n) : opp n (opp n j) = j.val := by unfold opp; omega
  have same (j : Fin n) : side n (opp n j) = side n j := by
    unfold side; rw [rev j,min_comm]
  unfold dual at *
  rw [rev i, rev x, same i, same x] at h
  omega

theorem allow_flip {A : Ledger} (i x : Fin n) (h : allowed n A i x) :
    allowed n A (opp n i) (opp n x) := by
  rw [allowed,decide_eq_true_eq] at h ⊢
  unfold side opp at *
  omega

end RookCredit

namespace RookCredit

open Finset
variable {n : ℕ}

variable {T : Table}

/-- This formulation lets successive ranges of rows be checked separately. -/
def RowSpan (n : ℕ) (T : Table) (a b : ℕ) : Prop :=
  ∀ i, a ≤ i → i < b → ∀ x < n, inspectCell n (book n T) i x = true

theorem joinSpan {a b c : ℕ} (left : RowSpan n T a b)
    (right : RowSpan n T b c) : RowSpan n T a c := by
  intro i lo hi
  by_cases h : i < b
  · exact left i lo h
  · exact right i (Nat.le_of_not_lt h) hi

theorem fromSpan (a b : ℕ) (h : checkRows n T a (b-a) = true) : RowSpan n T a b := by
  intro i lo hi x hx
  have e := allN_spec.mp (allN_spec.mp h (i-a) (by omega)) x hx
  rwa [show a + (i-a) = i by omega] at e

structure Receipt (n : ℕ) (T : Table) : Prop where
  price : testPrices n T = true
  surplus : testTotal n (book n T) = true
  spans : RowSpan n T 0 (n/2)

theorem check_cell {i x : ℕ} (hx : x < n)
    (h : inspectCell n (book n T) i x = true)
    (ok : allowed n (book n T) i x = true) : dual n (book n T) i x := by
  simp only [inspectCell,ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
  have ax : opp n x < n := by unfold opp; omega
  rw [takes_eq hx,takes_eq ax] at h
  simpa only [dual,charge,payable,spent,total_fin] using h

theorem row_sound (he : Even n) (h : Receipt n T)
    (i x : Fin n) (ok : allowed n (book n T) i x) : dual n (book n T) i x := by
  by_cases hi : i.val < n/2
  · exact check_cell x.isLt (h.spans i (Nat.zero_le _) hi x x.isLt) ok
  have lo : opp n i < n/2 := by
    obtain ⟨m,hm⟩ := he
    unfold opp
    omega
  exact flip_dual i x (check_cell x.rev.isLt
    (h.spans _ (Nat.zero_le _) lo x.rev x.rev.isLt) (allow_flip i x ok))

variable [NeZero n] {p : Equiv.Perm (Fin n)}

theorem weight_sum (he : Even n) (A : Ledger) (p : Equiv.Perm (Fin n)) :
    total A.W n =
      (∑ k, netWeight p A k) + A.W (p 0) + A.W (p 0).rev := by
  have eq (k : Fin n) : A.W k = netWeight p A k +
      (if k = p 0 then A.W (p 0) else 0) +
      (if k = (p 0).rev then A.W (p 0).rev else 0) := by
    by_cases h : k = p 0
    · subst k; simp [netWeight,neq_rev he (p 0)]
    by_cases h' : k = (p 0).rev
    · subst k; simp [netWeight,h]
    simp [netWeight,h,h']
  have e := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun k _ => eq k)
  rw [total_fin]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using e

theorem strict_of_table (he : Even n) (hf : fits p (book n T))
    (h : testTotal n (book n T) = true) :
    surplus n (book n T) (∑ k, netWeight p (book n T) k) := by
  have eq : (book n T).W T.a = (book n T).W (p 0) ∧
      (book n T).W (opp n T.a) = (book n T).W (p 0).rev := by
    by_cases lt : T.a < n
    · have q : (p 0).val = T.a := hf.1 lt
      rw [← q]
      exact ⟨rfl,rfl⟩
    · simp [book,atK,lt]
  have totalEq : allowance n (book n T) = ∑ k, netWeight p (book n T) k := by
    unfold allowance
    rw [weight_sum he (book n T) p]
    change _ - (book n T).W T.a - (book n T).W (opp n T.a) = _
    rw [eq.1,eq.2]
    omega
  rw [testTotal,decide_eq_true_eq,totalEq,total_fin,total_fin] at h
  exact h

theorem receipt_sound (he : Even n) (ht : Turn p) (hf : fits p (book n T))
    (h : Receipt n T) : Success p :=
  by_ledger he ht hf (quota_of_test h.price) (loss_of_test h.price hf)
    (row_sound he h)
    (strict_of_table he hf h.surplus)

theorem fitted (ht : Turn p) (ha : T.a < n → (p 0).val = T.a)
    (cut : T.tag = 0 ∨ (T.tag = 1 ↔ side n (p.symm 0) < 6)) :
    fits p (book n T) := by
  refine ⟨ha, fun i => ?_⟩
  rw [allowed,decide_eq_true_eq]
  change (T.a < n → ((i.val = 0 ↔ (p i).val = T.a) ∧
      (i.val = opp n 0 ↔ (p i).val = opp n T.a))) ∧
    (T.tag = 0 ∨ side n (p i) ≠ 0 ∨ (T.tag = 1 ↔ side n i < 6))
  constructor
  · intro h
    rw [← ha h]
    change (i.val = (0 : Fin n).val ↔ (p i).val = (p 0).val) ∧
      (i.val = (0 : Fin n).rev.val ↔ (p i).val = (p 0).rev.val)
    simp only [← Fin.ext_iff, ← ht 0,p.injective.eq_iff, and_self, iff_self]
  · rcases cut with z|cut
    · exact Or.inl z
    right
    by_cases hx : side n (p i) = 0
    · right
      have h : p i = 0 ∨ p i = (0 : Fin n).rev := by
        unfold side opp at hx
        simp only [Fin.ext_iff,Fin.val_zero,Fin.val_rev]
        omega
      have e : side n i = side n (p.symm 0) := by
        rcases h with h|h
        · have hi := p.injective (h.trans (p.apply_symm_apply 0).symm)
          rw [hi]
        · have hi : i = (p.symm 0).rev :=
            p.injective (by rw [ht (p.symm 0), p.apply_symm_apply, h])
          rw [hi]
          simp only [side,opp,Fin.val_rev]
          omega
      rw [e]
      exact cut
    · exact Or.inl hx

def AtColumn (n a : ℕ) [NeZero n] : Prop :=
  ∀ p : Equiv.Perm (Fin n), Turn p → (p 0).val = a → Success p

theorem useOne (he : Even n) {a : ℕ} (r : Receipt n T)
    (e : T.a = a) (t : T.tag = 0) : AtColumn n a := by
  intro p ht ha
  exact receipt_sound he ht (fitted ht (fun _ => ha.trans e.symm) (Or.inl t)) r

theorem useTwo {S : Table} (he : Even n) {a : ℕ} (r : Receipt n T) (s : Receipt n S)
    (e : T.a = a ∧ S.a = a) (t : T.tag = 1 ∧ S.tag = 2) : AtColumn n a := by
  intro p ht ha
  by_cases h : side n (p.symm 0) < 6
  · exact receipt_sound he ht
      (fitted ht (fun _ => ha.trans e.1.symm) (Or.inr (iff_of_true t.1 h))) r
  · exact receipt_sound he ht
      (fitted ht (fun _ => ha.trans e.2.symm) (Or.inr (iff_of_false (by omega) h))) s

theorem useFree (he : Even n) (ht : Turn p) (r : Receipt n T)
    (e : n ≤ T.a) (t : T.tag = 0) : Success p :=
  receipt_sound he ht (fitted ht (fun h => False.elim (not_lt_of_ge e h)) (Or.inl t)) r

end RookCredit

/-!
Central symmetry and distinct distances for a rook placement.
Adapted from the order-14 argument and Lean code by @para1lel (PR 269826).
Source: https://github.com/lefttosolve2/open-math-agents/blob/a7a4420068df7471163ef51c4286d643aa2dd24b/proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.lean

Reflect the columns to put the first rook in the left half. Each unsigned
permutation now needs half the usual number of orientations. Pack the
attainable squared lengths into a dense range. Even a collision in this
encoding would be harmless since the proof maps the actual difference
of the two sets of distances to the set of detected bits. The kernel
checks explicitly expanded folds, definitionally equal on lists of
the indicated length. Shared terms keep the search small.
-/

namespace Rook14

private def fill (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => fill f n ||| (f n <<< (84 * n))

private def lows := fill (fun _ => 2^83 - 1) 64
private def flags := fill (fun _ => 2^83) 64
private def units := fill (fun _ => 1) 64
private def coord (i : ℕ) := min i (13 - i)
private def high (s i : ℕ) := (2*s).testBit (coord i) ^^ decide (7 ≤ i)
private def sign (i : ℕ) := fill (fun s => (high s i).toNat) 64

private def sq (a b : ℕ) := (a - b + (b - a)) ^ 2

private def height (u : List ℕ) (i : ℕ) : ℕ := u[coord i]?.getD 0

private def pack (d : ℕ) : ℕ := (0x14800000000000000000000000000000000000000000288000000000000000000000000000000000000014004f0000000000000000000000000000000270000026800000000000000000000000130000000004b0128000000000000024800000000000240000023800118000000000000000450002200010c0420000000010600000000000001f800001f3d00f00000001d8000e9c80000003800dc0360001a800001a0000019b200c5800000000000017ae000000000b402c000158000a800000014a800013800001300009402400011a200850000000000007cf000000e80007001b00000000068c9800000170000b000000a800050000000099200440000000800000078e0000680003000b00005000024400000000700182800000200000c00200000800000000 >>> (7 * d)) % 128 % 83

private def mark (i j x y : ℕ) :=
  let z := sq i j
  let opp := sign i ^^^ sign j
  ((units ^^^ opp) <<< pack (z + sq x y)) ||| (opp <<< pack (z + sq x (13-y)))

private def fresh (k j y : ℕ) :=
  let z := j ^ 2
  (if y = k then 0 else (units ^^^ sign j) <<< pack (z + sq k y)) |||
  (if 13-y = k then 0 else sign j <<< pack (z + sq k (13-y)))

private def oldFast : List ℕ → ℕ
  | [x0,x1,x2,x3,x4,x5,x6] =>
    (((((((0 ||| (0 ||| mark 6 7 x6 x6)) ||| (((0 ||| mark 5 6 x5 x6) ||| mark 5 7 x5 x6) ||| mark 5 8 x5 x5)) ||| (((((0 ||| mark 4 5 x4 x5) ||| mark 4 6 x4 x6) ||| mark 4 7 x4 x6) ||| mark 4 8 x4 x5) ||| mark 4 9 x4 x4)) ||| (((((((0 ||| mark 3 4 x3 x4) ||| mark 3 5 x3 x5) ||| mark 3 6 x3 x6) ||| mark 3 7 x3 x6) ||| mark 3 8 x3 x5) ||| mark 3 9 x3 x4) ||| mark 3 10 x3 x3)) ||| (((((((((0 ||| mark 2 3 x2 x3) ||| mark 2 4 x2 x4) ||| mark 2 5 x2 x5) ||| mark 2 6 x2 x6) ||| mark 2 7 x2 x6) ||| mark 2 8 x2 x5) ||| mark 2 9 x2 x4) ||| mark 2 10 x2 x3) ||| mark 2 11 x2 x2)) ||| (((((((((((0 ||| mark 1 2 x1 x2) ||| mark 1 3 x1 x3) ||| mark 1 4 x1 x4) ||| mark 1 5 x1 x5) ||| mark 1 6 x1 x6) ||| mark 1 7 x1 x6) ||| mark 1 8 x1 x5) ||| mark 1 9 x1 x4) ||| mark 1 10 x1 x3) ||| mark 1 11 x1 x2) ||| mark 1 12 x1 x1)) ||| (((((((((((((0 ||| mark 0 1 x0 x1) ||| mark 0 2 x0 x2) ||| mark 0 3 x0 x3) ||| mark 0 4 x0 x4) ||| mark 0 5 x0 x5) ||| mark 0 6 x0 x6) ||| mark 0 7 x0 x6) ||| mark 0 8 x0 x5) ||| mark 0 9 x0 x4) ||| mark 0 10 x0 x3) ||| mark 0 11 x0 x2) ||| mark 0 12 x0 x1) ||| mark 0 13 x0 x0))
  | _ => 0

private def newFast (k : ℕ) : List ℕ → ℕ
  | [x0,x1,x2,x3,x4,x5,x6] =>
    (((((((((((((0 ||| fresh k 1 x1) ||| fresh k 2 x2) ||| fresh k 3 x3) ||| fresh k 4 x4) ||| fresh k 5 x5) ||| fresh k 6 x6) ||| fresh k 7 x6) ||| fresh k 8 x5) ||| fresh k 9 x4) ||| fresh k 10 x3) ||| fresh k 11 x2) ||| fresh k 12 x1) ||| fresh k 13 x0)
  | _ => 0

private def oldEdge (u : List ℕ) (i j : ℕ) :=
  let x := height u i
  let y := height u j
  let z := sq i j
  let opp := sign i ^^^ sign j
  ((units ^^^ opp) <<< pack (z + sq x y)) ||| (opp <<< pack (z + sq x (13-y)))

private def newEdge (u : List ℕ) (k j : ℕ) :=
  let y := height u j
  let z := j ^ 2
  (if y = k then 0 else (units ^^^ sign j) <<< pack (z + sq k y)) |||
  (if 13-y = k then 0 else sign j <<< pack (z + sq k (13-y)))

private def merge (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => merge f n ||| f n

private def old (u : List ℕ) : ℕ :=
  merge (fun t => let i := 6 - t; merge (fun d => oldEdge u i (i+1+d)) (13-2*i)) 7

private def peel (w : ℕ) : ℕ := w &&& (w + lows)

private def score (u : List ℕ) (k : ℕ) :=
  if height u 0 = coord k then 0 else
  let fresh := merge (fun i => newEdge u k (i+1)) 13
  let gain := (fresh ^^^ (fresh &&& old u)) &&& lows
  (peel (peel (peel gain)) + lows) &&& flags

private theorem pack_lt (d : ℕ) : pack d < 83 := Nat.mod_lt _ (by decide)

private def scoreFast (u : List ℕ) (k : ℕ) :=
  if height u 0 = coord k then 0 else
  let fresh := newFast k u
  let gain := (fresh ^^^ (fresh &&& oldFast u)) &&& lows
  (peel (peel (peel gain)) + lows) &&& flags

private def check (u : List ℕ) : Bool :=
  let v0 := scoreFast u 0
  if v0 = flags then true else
  let v1 := v0 ||| scoreFast u 13
  if v1 = flags then true else
  let v2 := v1 ||| scoreFast u 1
  if v2 = flags then true else
  let v3 := v2 ||| scoreFast u 12
  if v3 = flags then true else
  let v4 := v3 ||| scoreFast u 2
  if v4 = flags then true else
  let v5 := v4 ||| scoreFast u 11
  v5 == flags

private def search (xs tail : List ℕ) : ℕ → Bool
  | 0 => check tail
  | n+1 => xs.all fun i => search (xs.erase i) (i :: tail) n
termination_by structural n => n

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4000 in
private theorem eval_ok (u : List ℕ) (hu : u.length = 7) (k : ℕ) : scoreFast u k = score u k := by
  obtain ⟨x0, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x1, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x2, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x3, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x4, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x5, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x6, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  have nil : u = [] := by apply List.length_eq_zero_iff.mp; omega
  subst u
  have ho : oldFast [x0,x1,x2,x3,x4,x5,x6] = old [x0,x1,x2,x3,x4,x5,x6] := by rfl
  have hn : newFast k [x0,x1,x2,x3,x4,x5,x6] = merge (fun i => newEdge [x0,x1,x2,x3,x4,x5,x6] k (i+1)) 13 := by rfl
  unfold scoreFast score
  rw [ho,hn]

private def lane (w s : ℕ) := w / 2^(84*s) % 2^84

private theorem lane_bit (w s b : ℕ) (hb : b < 84) :
    (lane w s).testBit b = w.testBit (84*s + b) := by
  simp only [lane, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem lane_lt (w s : ℕ) : lane w s < 2^84 := Nat.mod_lt _ (by decide)

private theorem lane_ext {w s x : ℕ} (hx : x < 2^84)
    (h : ∀ b < 84, w.testBit (84*s+b) = x.testBit b) : lane w s = x := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 84
  · exact (lane_bit _ _ _ hb).trans (h b hb)
  · have h' : 2^84 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow ((lane_lt w s).trans_le h')).trans
      (Nat.testBit_lt_two_pow (hx.trans_le h')).symm

private theorem lane_or (x y s : ℕ) : lane (x ||| y) s = lane x s ||| lane y s := by
  apply lane_ext (Nat.or_lt_two_pow (lane_lt x s) (lane_lt y s))
  intro b hb
  rw [Nat.testBit_or, Nat.testBit_or, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_and (x y s : ℕ) : lane (x &&& y) s = lane x s &&& lane y s := by
  apply lane_ext (Nat.and_lt_two_pow _ (lane_lt y s))
  intro b hb
  rw [Nat.testBit_and, Nat.testBit_and, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_xor (x y s : ℕ) : lane (x ^^^ y) s = lane x s ^^^ lane y s := by
  apply lane_ext (Nat.xor_lt_two_pow (lane_lt x s) (lane_lt y s))
  intro b hb
  rw [Nat.testBit_xor, Nat.testBit_xor, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_fill (f : ℕ → ℕ) (hf : ∀ i, f i < 2^84) (n s : ℕ) :
    lane (fill f n) s = if s < n then f s else 0 := by
  induction n with
  | zero => simp [fill, lane]
  | succ n ih =>
    rw [fill, lane_or, ih]
    rcases lt_trichotomy s n with lt | eq | gt
    · have h : lane (f n <<< (84*n)) s = 0 := by
        apply lane_ext (by decide)
        intro b hb
        rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Nat.zero_testBit]
        rfl
      simp [lt, Nat.lt_succ_of_lt lt, h]
    · subst n
      have h : lane (f s <<< (84*s)) s = f s := by
        apply lane_ext (hf s)
        intro b hb
        simp [Nat.testBit_shiftLeft]
      simp [h]
    · have h : lane (f n <<< (84*n)) s = 0 := by
        apply lane_ext (by decide)
        intro b hb
        have h' : 2^84 ≤ (2:ℕ)^(84*s+b-84*n) := Nat.pow_le_pow_right (by decide) (by omega)
        simp [Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow ((hf n).trans_le h')]
      simp [not_lt_of_ge gt.le, show ¬ s < n + 1 by omega, h]

private theorem lane_lows (s : ℕ) (hs : s < 64) : lane lows s = 2^83-1 := by
  rw [lows, lane_fill _ (fun _ => by decide), if_pos hs]

private theorem lane_flags (s : ℕ) (hs : s < 64) : lane flags s = 2^83 := by
  rw [flags, lane_fill _ (fun _ => by decide), if_pos hs]

private def Small (w : ℕ) := ∀ s < 64, lane w s < 2^83

private theorem small_lows : Small lows := by
  intro s hs
  rw [lane_lows s hs]; decide

private theorem small_remainder {w : ℕ} (h : Small w) (s : ℕ) (hs : s < 64) :
    2 * (w % 2^(84*s)) < 2^(84*s) := by
  cases s with
  | zero => simp [Nat.mod_one]
  | succ s =>
    have hw := h s (by omega)
    change w / 2^(84*s) % 2^84 < 2^83 at hw
    rw [Nat.mul_succ, pow_add, Nat.mod_mul]
    have hmod := Nat.mod_lt w (show 0 < (2:ℕ)^(84*s) by positivity)
    have hmul := Nat.mul_le_mul_left ((2:ℕ)^(84*s)) (show _ + 1 ≤ 2^83 from hw)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

private theorem lane_plus {w s : ℕ} (h : Small w) (hs : s < 64) :
    lane (w + lows) s = lane w s + (2^83-1) := by
  have h₁ := small_remainder h s hs
  have h₂ := small_remainder small_lows s hs
  have hg := h s hs
  change (w+lows) / 2^(84*s) % 2^84 = _
  rw [Nat.add_div (by positivity : 0 < (2:ℕ)^(84*s)), if_neg (by omega), add_zero, Nat.add_mod]
  change (lane w s + lane lows s) % 2^84 = _
  rw [lane_lows s hs, Nat.mod_eq_of_lt (by omega)]

private theorem small_peel {w : ℕ} (h : Small w) : Small (peel w) := by
  intro s hs
  rw [peel, lane_and]
  exact lt_of_le_of_lt Nat.and_le_left (h s hs)

private theorem lost_bit {w s : ℕ} (h : Small w) (hs : s < 64) (hne : lane w s ≠ 0) :
    ∃ b, (lane w s).testBit b = true ∧ (lane (peel w) s).testBit b = false := by
  have hg := h s hs
  by_contra! hall
  have he : lane w s + (2^83-1) = 2^83 + (lane w s - 1) := by omega
  have low : lane w s ≤ lane w s - 1 := by
    apply Nat.le_of_testBit
    intro b hb
    have hb' : b < 83 := by
      by_contra! ht
      rw [Nat.testBit_lt_two_pow (hg.trans_le (Nat.pow_le_pow_right (by decide) ht))] at hb
      contradiction
    have he' := hall b hb
    rw [peel, lane_and, lane_plus h hs, Nat.testBit_and, he] at he'
    have hbit : (2^83 + (lane w s - 1)).testBit b = (lane w s - 1).testBit b := by
      have hm : (2^83 + (lane w s - 1)) % 2^83 = lane w s - 1 := by
        rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hm' := congrArg (fun v : ℕ => v.testBit b) hm
      simpa only [Nat.testBit_mod_two_pow, decide_eq_true hb', Bool.true_and] using hm'
    rw [hbit, hb, Bool.true_and] at he'
    simpa using he'
  omega

private theorem peel_sub {w s b : ℕ} (h : (lane (peel w) s).testBit b = true) :
    (lane w s).testBit b = true := by
  rw [peel, lane_and, Nat.testBit_and] at h
  exact (Bool.and_eq_true_iff.mp h).1

private theorem peel_count {w s : ℕ} (h : Small w) (hs : s < 64) (S : Finset ℤ)
    (bits : ∀ b, (lane w s).testBit b = true → (b : ℤ) ∈ S) (n : ℕ)
    (hne : lane (peel^[n] w) s ≠ 0) : n + 1 ≤ S.card := by
  induction n generalizing w S with
  | zero =>
    obtain ⟨b,hb,_⟩ := lost_bit h hs hne
    exact Finset.card_pos.mpr ⟨b,bits b hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hne
    have hw : lane w s ≠ 0 := by
      intro hz
      apply hne
      have z (j : ℕ) : lane (peel^[j] w) s = 0 := by
        induction j with
        | zero => exact hz
        | succ j hj => rw [Function.iterate_succ_apply', peel, lane_and, hj, Nat.zero_and]
      rw [← Function.iterate_succ_apply]; exact z _
    obtain ⟨b,hb,hb'⟩ := lost_bit h hs hw
    have m := bits b hb
    have he (a : ℕ) (ha : (lane (peel w) s).testBit a = true) : (a : ℤ) ∈ S.erase b := by
      apply Finset.mem_erase.mpr
      refine ⟨?_,bits a (peel_sub ha)⟩
      intro h'
      have : a = b := by omega
      subst a; rw [hb'] at ha; contradiction
    have ih' := ih (small_peel h) (S.erase b) he hne
    have := Finset.card_erase_add_one m
    omega

private theorem flag_count {w s : ℕ} (h : Small w) (hs : s < 64) (S : Finset ℤ)
    (bits : ∀ b, (lane w s).testBit b = true → (b : ℤ) ∈ S)
    (ok : lane ((peel (peel (peel w)) + lows) &&& flags) s ≠ 0) : 4 ≤ S.card := by
  apply peel_count h hs S bits 3
  change lane (peel (peel (peel w))) s ≠ 0
  intro he
  apply ok
  rw [lane_and, lane_plus (small_peel (small_peel (small_peel h))) hs, he, lane_flags s hs]
  decide

private theorem lane_shift {w s d : ℕ} (h : ∀ i < 64, lane w i ≤ 1) (hs : s < 64)
    (hd : d < 83) : lane (w <<< d) s = lane w s <<< d := by
  have hh : lane w s <<< d < 2^84 := by
    rw [Nat.shiftLeft_eq]
    have hg := Nat.mul_le_mul_right (2^d) (h s hs)
    rw [one_mul] at hg
    exact hg.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  apply lane_ext hh
  intro b hb
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hd' : d ≤ b
  · rw [decide_eq_true (by omega : 84*s+b ≥ d), decide_eq_true hd',
        Nat.add_sub_assoc hd', lane_bit _ _ _ (by omega)]
  · rw [decide_eq_false (show ¬b ≥ d from hd'), Bool.false_and]
    cases s with
    | zero => simp [show ¬b ≥ d from hd']
    | succ s =>
      have hx : lane w s < 2^(84+b-d) := lt_of_le_of_lt (h s (by omega))
        (one_lt_pow₀ (by decide) (by omega))
      rw [show 84*s.succ+b-d = 84*s+(84+b-d) by omega,
        ← lane_bit w s _ (by omega), Nat.testBit_lt_two_pow hx, Bool.and_false]

private theorem lane_sign (s i : ℕ) (hs : s < 64) : lane (sign i) s = (high s i).toNat := by
  rw [sign, lane_fill _ (fun _ => (Bool.toNat_le _).trans_lt (by decide)), if_pos hs]

private theorem lane_units (s : ℕ) (hs : s < 64) : lane units s = 1 := by
  rw [units, lane_fill _ (fun _ => by decide), if_pos hs]

private theorem lane_mark {w s d : ℕ} {f : ℕ → Bool}
    (h : ∀ i < 64, lane w i = (f i).toNat) (hs : s < 64) (hd : d < 83) (b : ℕ) :
    (lane (w <<< d) s).testBit b = true ↔ f s = true ∧ d = b := by
  rw [lane_shift (fun i hi => (h i hi).le.trans (Bool.toNat_le _)) hs hd, h s hs]
  cases f s <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem lane_neg {w : ℕ} {f : ℕ → Bool}
    (h : ∀ i < 64, lane w i = (f i).toNat) (s : ℕ) (hs : s < 64) :
    lane (units ^^^ w) s = (!f s).toNat := by
  rw [lane_xor, lane_units s hs, h s hs]
  cases f s <;> rfl

private def val (u : List ℕ) (s i : ℕ) := if high s i then 13-height u i else height u i

private theorem sq_rev {i j : ℕ} (hi : i < 14) (hj : j < 14) : sq (13-i) (13-j) = sq i j := by
  unfold sq; congr 1; omega

private theorem sq_flip {i j : ℕ} (hi : i < 14) (hj : j < 14) : sq (13-i) j = sq i (13-j) := by
  unfold sq; congr 1; omega

private theorem old_bit {u : List ℕ} {s i j : ℕ} (hs : s < 64)
    (hx : height u i < 14) (hy : height u j < 14) :
    (lane (oldEdge u i j) s).testBit (pack (sq i j + sq (val u s i) (val u s j))) = true := by
  have hop : ∀ a < 64, lane (sign i ^^^ sign j) a = (high a i ^^ high a j).toNat := by
    intro a ha
    rw [lane_xor, lane_sign a _ ha, lane_sign a _ ha]
    cases high a i <;> cases high a j <;> rfl
  unfold oldEdge
  simp only [lane_or, Nat.testBit_or, Bool.or_eq_true]
  rw [lane_mark (f := fun a => !(high a i ^^ high a j)) (lane_neg (f := fun a => high a i ^^ high a j) hop) hs (pack_lt _),
      lane_mark (f := fun a => high a i ^^ high a j) hop hs (pack_lt _)]
  cases ei : high s i <;> cases ej : high s j <;>
    simp [val, ei, ej, sq_rev hx hy, sq_flip hx hy]

private theorem new_bit {u : List ℕ} {s k j b : ℕ} (hs : s < 64)
    (ht : (lane (newEdge u k j) s).testBit b = true) :
    val u s j ≠ k ∧ pack (j^2 + sq k (val u s j)) = b := by
  have hsign : ∀ a < 64, lane (sign j) a = (high a j).toNat := fun a ha => lane_sign a j ha
  unfold newEdge at ht
  simp only [lane_or, Nat.testBit_or, Bool.or_eq_true] at ht
  rcases ht with ht|ht
  · split at ht
    · simp [lane] at ht
    · rw [lane_mark (f := fun a => !high a j) (lane_neg (f := fun a => high a j) hsign) hs (pack_lt _)] at ht
      have h : high s j = false := by simpa using ht.1
      simpa only [val, h, Bool.false_eq_true, ↓reduceIte] using And.intro (by assumption : height u j ≠ k) ht.2
  · split at ht
    · simp [lane] at ht
    · rw [lane_mark (f := fun a => high a j) hsign hs (pack_lt _)] at ht
      simpa only [val, ht.1, ↓reduceIte] using And.intro (by assumption : 13-height u j ≠ k) ht.2

private theorem merge_bit (f : ℕ → ℕ) (n s b : ℕ) :
    (lane (merge f n) s).testBit b = true ↔ ∃ i < n, (lane (f i) s).testBit b = true := by
  induction n with
  | zero => simp [merge, lane]
  | succ n ih =>
    rw [merge, lane_or, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
      · exact .inl ⟨i,lt,h⟩
      · exact .inr h

private theorem sign_code (n : ℕ) (f : ℕ → Bool) :
    ∃ s < 2^n, ∀ i < n, s.testBit i = f i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih
    cases e : f n with
    | false =>
      refine ⟨s,hs.trans (Nat.pow_lt_pow_right (by decide) (by omega)), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt | rfl
      · exact h i lt
      · exact (Nat.testBit_lt_two_pow hs).trans e.symm
    | true =>
      have hm : (2:ℕ)^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      refine ⟨s ||| 2^n,Nat.or_lt_two_pow (hs.trans hm) hm,fun i hi => ?_⟩
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt | rfl
      · simp [ne_of_gt lt, h i lt]
      · simp [e]

private theorem decode (p : Equiv.Perm (Fin 14)) (low : (p 0).val < 7)
    (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i)) :
    ∃ (u : List ℕ) (s : ℕ), u.Perm (List.range 7) ∧ s < 64 ∧
      (∀ i < 14, height u i < 7) ∧ (∀ i : Fin 14, val u s i.val = (p i).val) := by
  let row (i : Fin 7) : Fin 14 := ⟨i,by omega⟩
  let q (i : Fin 7) := coord (p (row i)).val
  have bound (i : Fin 7) : q i < 7 := by unfold q coord; omega
  have inj : Function.Injective q := by
    intro i j hij
    change coord (p (row i)).val = coord (p (row j)).val at hij
    unfold coord at hij
    have e : p (row i) = p (row j) ∨ p (row i) = (p (row j)).rev := by
      simp only [Fin.ext_iff, Fin.val_rev]; omega
    rw [← hr] at e
    rcases e with e|e <;> replace e := p.injective e <;>
      simp only [Fin.ext_iff, row, Fin.val_rev] at e <;> omega
  let u := List.ofFn q
  have perm_len : u.length = 7 := List.length_ofFn
  have perm : u.Perm (List.range 7) := by
    have nd : u.Nodup := List.nodup_ofFn.mpr inj
    apply List.perm_of_nodup_nodup_toFinset_eq nd List.nodup_range
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
      exact List.mem_toFinset.mpr (List.mem_range.mpr (bound i))
    · rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup List.nodup_range,
          List.length_range, perm_len]
  let f (i : ℕ) := if hi : i < 7 then decide (7 ≤ (p (row ⟨i,hi⟩)).val) else false
  obtain ⟨s,hs,c⟩ := sign_code 6 (fun i => f (i+1))
  have code (i : ℕ) (hi : i < 7) : (2*s).testBit i = f i := by
    rw [show 2*s = s*2^1 by ring, Nat.testBit_mul_two_pow]
    cases i with
    | zero =>
      have z : f 0 = false := by
        change decide (7 ≤ (p 0).val) = false
        exact decide_eq_false (by omega)
      simp [z]
    | succ i => simp [c i (by omega)]
  have read (i : ℕ) (hi : i < 14) : height u i = q ⟨coord i,by unfold coord; omega⟩ := by
    have hc : coord i < u.length := by simp only [u, List.length_ofFn, coord]; omega
    unfold height
    rw [List.getElem?_eq_getElem hc]
    exact List.getElem_ofFn hc
  refine ⟨u,s,perm,hs,fun i hi => (read i hi).trans_lt (bound _),?_⟩
  intro i
  have hi : coord i < 7 := by unfold coord; omega
  let j : Fin 7 := ⟨coord i,hi⟩
  have hs' : (2*s).testBit (coord i) = decide (7 ≤ (p (row j)).val) := by
    rw [code _ hi]
    exact dif_pos hi
  have hu : height u i = coord (p (row j)).val := read _ i.isLt
  unfold val high
  rw [hs', hu]
  by_cases hh : 7 ≤ i.val
  · have he : row j = i.rev := by simp only [row,j,coord,Fin.ext_iff,Fin.val_rev]; omega
    rw [he,hr,Fin.val_rev,decide_eq_true hh]
    unfold coord
    simp; split <;> omega
  · have he : row j = i := by simp only [row,j,coord,Fin.ext_iff]; omega
    rw [he,decide_eq_false hh]
    unfold coord
    by_cases hv : 7 ≤ (p i).val <;> simp [hv] <;> omega

private theorem search_perm {u xs : List ℕ} (h : u.Perm xs) (tail : List ℕ)
    (ok : search xs tail u.length = true) : check (u.reverse ++ tail) = true := by
  induction u generalizing xs tail with
  | nil => simpa [search] using ok
  | cons a u ih =>
    have ha : a ∈ xs := h.mem_iff.mp (by simp)
    have hp : u.Perm (xs.erase a) := (h.trans (List.perm_cons_erase ha)).cons_inv
    rw [List.length_cons, search, List.all_eq_true] at ok
    simpa [List.reverse_cons] using ih hp (a :: tail) (ok a ha)

private theorem search_step {xs tail : List ℕ} {n : ℕ}
    (ok : ∀ i ∈ xs, search (xs.erase i) (i :: tail) n = true) : search xs tail (n+1) = true := by
  rw [search, List.all_eq_true]; exact ok

private def colors (p : Equiv.Perm (Fin 14)) : Finset ℤ :=
  (Finset.univ.filter (fun q : Fin 14 × Fin 14 => q.1 < q.2)).image
    (fun q => ((q.1 : ℤ) - q.2)^2 + ((p q.1 : ℤ) - p q.2)^2)

private theorem sq_int (a b : ℕ) : (sq a b : ℤ) = ((a : ℤ) - b)^2 := by
  unfold sq
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]

private theorem left_old {p : Equiv.Perm (Fin 14)} {u : List ℕ} {s : ℕ}
    (hs : s < 64) (hu : ∀ i < 14, height u i < 7)
    (hv : ∀ i : Fin 14, val u s i.val = (p i).val)
    (i j : Fin 14) (hij : i < j) (hl : i.val+j.val ≤ 13) :
    (lane (old u) s).testBit (pack (sq i j + sq (p i) (p j))) = true := by
  have hi := hu i i.isLt
  have hj := hu j j.isLt
  unfold old
  apply (merge_bit _ _ _ _).mpr
  refine ⟨6-i.val, by omega, ?_⟩
  dsimp only
  rw [show 6-(6-i.val) = i.val by omega]
  apply (merge_bit _ _ _ _).mpr
  refine ⟨j.val-(i.val+1), by omega, ?_⟩
  rw [show i.val+1+(j.val-(i.val+1)) = j.val by omega, ← hv i, ← hv j]
  exact old_bit hs (by omega) (by omega)

private theorem covers {p : Equiv.Perm (Fin 14)} {u : List ℕ} {s : ℕ}
    (hs : s < 64) (hu : ∀ i < 14, height u i < 7)
    (hv : ∀ i : Fin 14, val u s i.val = (p i).val) (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i))
    {b : ℕ} (hb : (b : ℤ) ∈ colors p) : (lane (old u) s).testBit (pack b) = true := by
  obtain ⟨⟨i,j⟩,hij,he⟩ := Finset.mem_image.mp hb
  have lt : i < j := (Finset.mem_filter.mp hij).2
  have eq : sq i j + sq (p i) (p j) = b := by
    apply Int.ofNat_injective
    change ((sq i j + sq (p i) (p j) : ℕ) : ℤ) = (b : ℤ)
    rw [Nat.cast_add, sq_int, sq_int]; exact he
  rw [← eq]
  by_cases hl : i.val + j.val ≤ 13
  · exact left_old hs hu hv i j lt hl
  have hrev (a b : Fin 14) : sq b.rev a.rev = sq a b := by
    rw [Fin.val_rev, Fin.val_rev]; unfold sq; congr 1; omega
  have h := left_old hs hu hv j.rev i.rev
    (by simp only [Fin.lt_def, Fin.val_rev]; omega) (by rw [Fin.val_rev, Fin.val_rev]; omega)
  rwa [hr,hr,hrev,hrev] at h

private theorem score_ok {p : Equiv.Perm (Fin 14)} {u : List ℕ} {s : ℕ}
    (hs : s < 64) (hu : ∀ i < 14, height u i < 7)
    (hv : ∀ i : Fin 14, val u s i.val = (p i).val) (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i))
    (k : ℕ) (hk : k < 14) (win : lane (score u k) s ≠ 0) :
    ∃ y : Fin 14, 0 ≠ y ∧ (∀ i : Fin 14, (i = 0 ∨ i = y) → ¬ (i.rev = 0 ∨ i.rev = y)) ∧
      4 ≤ (colors (p * Equiv.swap 0 y) \ colors p).card := by
  unfold score at win
  split at win
  · simp [lane] at win
  rename_i he
  let y := p.symm ⟨k,hk⟩
  have hy : (p y).val = k := by simp [y]
  have h0 : height u 0 = coord (p 0).val := by
    have b := hu 0 (by decide)
    rw [← hv]
    change height u 0 = coord (val u s 0)
    unfold val coord
    split <;> omega
  have hne : y ≠ 0 := by
    intro e
    rw [e] at hy
    exact he (by rw [h0,hy])
  have hlast : y ≠ (0 : Fin 14).rev := by
    intro e
    rw [e,hr,Fin.val_rev] at hy
    apply he
    rw [h0]; unfold coord; omega
  refine ⟨y,hne.symm,?_,?_⟩
  · have good : ∀ a : Fin 14, a ≠ 0 → a ≠ (0 : Fin 14).rev →
        ∀ i : Fin 14, (i = 0 ∨ i = a) → ¬ (i.rev = 0 ∨ i.rev = a) := by decide
    exact good y hne hlast
  let hash (z : ℤ) : ℤ := (pack z.toNat : ℤ)
  refine le_trans (b := ((colors (p * Equiv.swap 0 y) \ colors p).image hash).card)
    ?_ Finset.card_image_le
  apply flag_count _ hs _ _ win
  · intro r hr'
    rw [lane_and, lane_lows _ hr']
    exact Nat.and_lt_two_pow _ (by decide)
  intro b hb
  rw [lane_and, lane_xor, lane_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and] at hb
  have bit := (Bool.and_eq_true_iff.mp hb).1
  have proj : ∀ a c : Bool, (a ^^ (a && c)) = true → a = true ∧ c = false := by decide
  obtain ⟨new,not_old⟩ := proj _ _ bit
  obtain ⟨j,hj,hit⟩ := (merge_bit _ _ _ _).mp new
  obtain ⟨ne,eq⟩ := new_bit hs hit
  let i : Fin 14 := ⟨j+1,by omega⟩
  have hi : 0 < i := by change 0 < j+1; omega
  have hpi : val u s (j+1) = (p i).val := hv i
  rw [hpi] at ne eq
  rw [← eq] at not_old ⊢
  apply Finset.mem_image.mpr
  refine ⟨(((j+1)^2 + sq k (p i) : ℕ) : ℤ),Finset.mem_sdiff.mpr ⟨?_,?_⟩,by simp only [hash, Int.toNat_natCast]⟩
  · have ne' : i ≠ y := by intro h; rw [h,hy] at ne; contradiction
    apply Finset.mem_image.mpr
    refine ⟨(0,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hi.ne' ne', hy, Fin.val_zero, Nat.cast_zero]
    simp only [Nat.cast_add, sq_int, Nat.cast_pow, i]
    ring
  · intro h
    rw [covers hs hu hv hr h] at not_old; contradiction

private theorem pick {u : List ℕ} {s : ℕ} (hu : u.length = 7) (hs : s < 64) (ok : check u = true) :
    ∃ k < 14, lane (score u k) s ≠ 0 := by
  by_contra! fail
  have hf := lane_flags s hs
  unfold check at ok
  dsimp only at ok
  simp only [eval_ok _ hu] at ok
  have nf : lane flags s ≠ 0 := by rw [hf]; decide
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [fail 0 (by decide)]
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 13 (by decide)]
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 13 (by decide), fail 1 (by decide)]
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 13 (by decide), fail 1 (by decide), fail 12 (by decide)]
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 13 (by decide), fail 1 (by decide), fail 12 (by decide), fail 2 (by decide)]
  have e := eq_of_beq ok
  apply nf
  rw [← e]
  simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 13 (by decide), fail 1 (by decide), fail 12 (by decide), fail 2 (by decide), fail 11 (by decide)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last0 : search ((List.range 7).erase 0) [0] 6 = true := by
  apply search_step
  intro j hj
  simp [List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last1 : search ((List.range 7).erase 1) [1] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last2 : search ((List.range 7).erase 2) [2] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last3 : search ((List.range 7).erase 3) [3] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last4 : search ((List.range 7).erase 4) [4] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last5 : search ((List.range 7).erase 5) [5] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last6 : search ((List.range 7).erase 6) [6] 6 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

private theorem checked : search (List.range 7) [] 7 = true := by
  apply search_step
  intro i hi
  change i ∈ [0,1,2,3,4,5,6] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact last0
  · exact last1
  · exact last2
  · exact last3
  · exact last4
  · exact last5
  · exact last6

private theorem normalized (p : Equiv.Perm (Fin 14))
    (low : (p 0).val < 7) (hr : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin 14, x ≠ y ∧
      (∀ i : Fin 14, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (p * Equiv.swap x y) \ colors p).card := by
  have rev (i : Fin 14) : p i.rev = (p i).rev := by
    have h := DFunLike.congr_fun hr i.rev
    simpa [Equiv.Perm.mul_apply] using h.symm
  obtain ⟨u,s,hp,hs,hu,hv⟩ := decode p low rev
  have len : u.reverse.length = 7 := by rw [List.length_reverse, hp.length_eq, List.length_range]
  have ok := search_perm ((List.reverse_perm u).trans hp) [] (len.symm ▸ checked)
  rw [List.reverse_reverse, List.append_nil] at ok
  obtain ⟨k,hk,win⟩ := pick (by rw [hp.length_eq,List.length_range]) hs ok
  exact ⟨0,score_ok hs hu hv rev k hk win⟩

private theorem reflected (p : Equiv.Perm (Fin 14)) : colors (Fin.revPerm * p) = colors p := by
  unfold colors
  apply congrArg (Finset.image · _)
  funext q
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp only [Nat.cast_add]
  ring

theorem exchange (p : Equiv.Perm (Fin 14))
    (hr : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin 14, x ≠ y ∧
      (∀ i : Fin 14, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (p * Equiv.swap x y) \ colors p).card := by
  by_cases low : (p 0).val < 7
  · exact normalized p low hr
  have lo : ((Fin.revPerm * p : Equiv.Perm (Fin 14)) 0).val < 7 := by
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have rot : Fin.revPerm * (Fin.revPerm * p) * Fin.revPerm = Fin.revPerm * p := by
    rw [mul_assoc,hr]
  obtain ⟨x,y,hxy,leg,hc⟩ := normalized (Fin.revPerm * p) lo rot
  rw [mul_assoc, reflected, reflected] at hc
  exact ⟨x,y,hxy,leg,hc⟩

end Rook14

namespace Rook16

private def fill (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => fill f n ||| (f n <<< (109 * n))

private def lows := fill (fun _ => 2^108 - 1) 128
private def flags := fill (fun _ => 2^108) 128
private def units := fill (fun _ => 1) 128
private def coord (i : ℕ) := min i (15 - i)
private def high (s i : ℕ) := (2*s).testBit (coord i) ^^ decide (8 ≤ i)
private def sign (i : ℕ) := fill (fun s => (high s i).toNat) 128

private def sq (a b : ℕ) := (a - b + (b - a)) ^ 2

private def height (u : List ℕ) (i : ℕ) : ℕ := u[coord i]?.getD 0

private def pack (d : ℕ) : ℕ := (0x1ac000000000000000000000000000000000000000000000000350000000000000000000000000000000000000000000001a40680000000000000000000000000000000000000033800003300000000000000000000000000000001940000000064018c0000000000000000000031000000000000308000030000000000017c0000000000000005e00000000176e5b000000000000000002d0001640000002c000002b800002b5500000000000000015000000029d201468000000000013e74d0002600012e5000002480012000000000470000046000228001100430002100010600000000000001f800001f3d00f00000001d8000e9c80000003800dc0360001a800001a0000019b200c5800000000000017ae000000000b402c000158000a800000014a800013800001300009402400011a200850000000000007cf000000e80007001b00000000068c9800000170000b000000a800050000000099200440000000800000078e0000680003000b00005000024400000000700182800000200000c00200000800000000 >>> (7 * d)) % 128 % 108

private def mark (i j x y : ℕ) :=
  let z := sq i j
  let opp := sign i ^^^ sign j
  ((units ^^^ opp) <<< pack (z + sq x y)) ||| (opp <<< pack (z + sq x (15-y)))

private def fresh (k j y : ℕ) :=
  let z := j ^ 2
  (if y = k then 0 else (units ^^^ sign j) <<< pack (z + sq k y)) |||
  (if 15-y = k then 0 else sign j <<< pack (z + sq k (15-y)))

private def oldFast : List ℕ → ℕ
  | [x0,x1,x2,x3,x4,x5,x6,x7] =>
    ((((((((0 ||| (0 ||| mark 7 8 x7 x7)) ||| (((0 ||| mark 6 7 x6 x7) ||| mark 6 8 x6 x7) ||| mark 6 9 x6 x6)) ||| (((((0 ||| mark 5 6 x5 x6) ||| mark 5 7 x5 x7) ||| mark 5 8 x5 x7) ||| mark 5 9 x5 x6) ||| mark 5 10 x5 x5)) ||| (((((((0 ||| mark 4 5 x4 x5) ||| mark 4 6 x4 x6) ||| mark 4 7 x4 x7) ||| mark 4 8 x4 x7) ||| mark 4 9 x4 x6) ||| mark 4 10 x4 x5) ||| mark 4 11 x4 x4)) ||| (((((((((0 ||| mark 3 4 x3 x4) ||| mark 3 5 x3 x5) ||| mark 3 6 x3 x6) ||| mark 3 7 x3 x7) ||| mark 3 8 x3 x7) ||| mark 3 9 x3 x6) ||| mark 3 10 x3 x5) ||| mark 3 11 x3 x4) ||| mark 3 12 x3 x3)) ||| (((((((((((0 ||| mark 2 3 x2 x3) ||| mark 2 4 x2 x4) ||| mark 2 5 x2 x5) ||| mark 2 6 x2 x6) ||| mark 2 7 x2 x7) ||| mark 2 8 x2 x7) ||| mark 2 9 x2 x6) ||| mark 2 10 x2 x5) ||| mark 2 11 x2 x4) ||| mark 2 12 x2 x3) ||| mark 2 13 x2 x2)) ||| (((((((((((((0 ||| mark 1 2 x1 x2) ||| mark 1 3 x1 x3) ||| mark 1 4 x1 x4) ||| mark 1 5 x1 x5) ||| mark 1 6 x1 x6) ||| mark 1 7 x1 x7) ||| mark 1 8 x1 x7) ||| mark 1 9 x1 x6) ||| mark 1 10 x1 x5) ||| mark 1 11 x1 x4) ||| mark 1 12 x1 x3) ||| mark 1 13 x1 x2) ||| mark 1 14 x1 x1)) ||| (((((((((((((((0 ||| mark 0 1 x0 x1) ||| mark 0 2 x0 x2) ||| mark 0 3 x0 x3) ||| mark 0 4 x0 x4) ||| mark 0 5 x0 x5) ||| mark 0 6 x0 x6) ||| mark 0 7 x0 x7) ||| mark 0 8 x0 x7) ||| mark 0 9 x0 x6) ||| mark 0 10 x0 x5) ||| mark 0 11 x0 x4) ||| mark 0 12 x0 x3) ||| mark 0 13 x0 x2) ||| mark 0 14 x0 x1) ||| mark 0 15 x0 x0))
  | _ => 0

private def newFast (k : ℕ) : List ℕ → ℕ
  | [x0,x1,x2,x3,x4,x5,x6,x7] =>
    (((((((((((((((0 ||| fresh k 1 x1) ||| fresh k 2 x2) ||| fresh k 3 x3) ||| fresh k 4 x4) ||| fresh k 5 x5) ||| fresh k 6 x6) ||| fresh k 7 x7) ||| fresh k 8 x7) ||| fresh k 9 x6) ||| fresh k 10 x5) ||| fresh k 11 x4) ||| fresh k 12 x3) ||| fresh k 13 x2) ||| fresh k 14 x1) ||| fresh k 15 x0)
  | _ => 0

private def oldEdge (u : List ℕ) (i j : ℕ) :=
  let x := height u i
  let y := height u j
  let z := sq i j
  let opp := sign i ^^^ sign j
  ((units ^^^ opp) <<< pack (z + sq x y)) ||| (opp <<< pack (z + sq x (15-y)))

private def newEdge (u : List ℕ) (k j : ℕ) :=
  let y := height u j
  let z := j ^ 2
  (if y = k then 0 else (units ^^^ sign j) <<< pack (z + sq k y)) |||
  (if 15-y = k then 0 else sign j <<< pack (z + sq k (15-y)))

private def merge (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => merge f n ||| f n

private def old (u : List ℕ) : ℕ :=
  merge (fun t => let i := 7 - t; merge (fun d => oldEdge u i (i+1+d)) (15-2*i)) 8

private def peel (w : ℕ) : ℕ := w &&& (w + lows)

private def score (u : List ℕ) (k : ℕ) :=
  if height u 0 = coord k then 0 else
  let fresh := merge (fun i => newEdge u k (i+1)) 15
  let gain := (fresh ^^^ (fresh &&& old u)) &&& lows
  (peel (peel (peel gain)) + lows) &&& flags

private theorem pack_lt (d : ℕ) : pack d < 108 := Nat.mod_lt _ (by decide)

private def scoreFast (u : List ℕ) (k : ℕ) :=
  if height u 0 = coord k then 0 else
  let fresh := newFast k u
  let gain := (fresh ^^^ (fresh &&& oldFast u)) &&& lows
  (peel (peel (peel gain)) + lows) &&& flags

private def check (u : List ℕ) : Bool :=
  let v0 := scoreFast u 0
  if v0 = flags then true else
  let v1 := v0 ||| scoreFast u 15
  if v1 = flags then true else
  let v2 := v1 ||| scoreFast u 1
  if v2 = flags then true else
  let v3 := v2 ||| scoreFast u 14
  if v3 = flags then true else
  let v4 := v3 ||| scoreFast u 2
  if v4 = flags then true else
  let v5 := v4 ||| scoreFast u 13
  v5 == flags

private def search (xs tail : List ℕ) : ℕ → Bool
  | 0 => check tail
  | n+1 => xs.all fun i => search (xs.erase i) (i :: tail) n
termination_by structural n => n

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4000 in
private theorem eval_ok (u : List ℕ) (hu : u.length = 8) (k : ℕ) : scoreFast u k = score u k := by
  obtain ⟨x0, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x1, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x2, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x3, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x4, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x5, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x6, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  obtain ⟨x7, u, rfl⟩ := List.exists_cons_of_ne_nil (show u ≠ [] by intro h; simp [h] at hu)
  simp only [List.length_cons] at hu
  have nil : u = [] := by apply List.length_eq_zero_iff.mp; omega
  subst u
  have ho : oldFast [x0,x1,x2,x3,x4,x5,x6,x7] = old [x0,x1,x2,x3,x4,x5,x6,x7] := by rfl
  have hn : newFast k [x0,x1,x2,x3,x4,x5,x6,x7] = merge (fun i => newEdge [x0,x1,x2,x3,x4,x5,x6,x7] k (i+1)) 15 := by rfl
  unfold scoreFast score
  rw [ho,hn]

private def lane (w s : ℕ) := w / 2^(109*s) % 2^109

private theorem lane_bit (w s b : ℕ) (hb : b < 109) :
    (lane w s).testBit b = w.testBit (109*s + b) := by
  simp only [lane, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem lane_lt (w s : ℕ) : lane w s < 2^109 := Nat.mod_lt _ (by decide)

private theorem lane_ext {w s x : ℕ} (hx : x < 2^109)
    (h : ∀ b < 109, w.testBit (109*s+b) = x.testBit b) : lane w s = x := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < 109
  · exact (lane_bit _ _ _ hb).trans (h b hb)
  · have h' : 2^109 ≤ (2:ℕ)^b := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow ((lane_lt w s).trans_le h')).trans
      (Nat.testBit_lt_two_pow (hx.trans_le h')).symm

private theorem lane_or (x y s : ℕ) : lane (x ||| y) s = lane x s ||| lane y s := by
  apply lane_ext (Nat.or_lt_two_pow (lane_lt x s) (lane_lt y s))
  intro b hb
  rw [Nat.testBit_or, Nat.testBit_or, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_and (x y s : ℕ) : lane (x &&& y) s = lane x s &&& lane y s := by
  apply lane_ext (Nat.and_lt_two_pow _ (lane_lt y s))
  intro b hb
  rw [Nat.testBit_and, Nat.testBit_and, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_xor (x y s : ℕ) : lane (x ^^^ y) s = lane x s ^^^ lane y s := by
  apply lane_ext (Nat.xor_lt_two_pow (lane_lt x s) (lane_lt y s))
  intro b hb
  rw [Nat.testBit_xor, Nat.testBit_xor, lane_bit _ _ b hb, lane_bit _ _ b hb]

private theorem lane_fill (f : ℕ → ℕ) (hf : ∀ i, f i < 2^109) (n s : ℕ) :
    lane (fill f n) s = if s < n then f s else 0 := by
  induction n with
  | zero => simp [fill, lane]
  | succ n ih =>
    rw [fill, lane_or, ih]
    rcases lt_trichotomy s n with lt | eq | gt
    · have h : lane (f n <<< (109*n)) s = 0 := by
        apply lane_ext (by decide)
        intro b hb
        rw [Nat.testBit_shiftLeft, decide_eq_false (by omega), Nat.zero_testBit]
        rfl
      simp [lt, Nat.lt_succ_of_lt lt, h]
    · subst n
      have h : lane (f s <<< (109*s)) s = f s := by
        apply lane_ext (hf s)
        intro b hb
        simp [Nat.testBit_shiftLeft]
      simp [h]
    · have h : lane (f n <<< (109*n)) s = 0 := by
        apply lane_ext (by decide)
        intro b hb
        have h' : 2^109 ≤ (2:ℕ)^(109*s+b-109*n) := Nat.pow_le_pow_right (by decide) (by omega)
        simp [Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow ((hf n).trans_le h')]
      simp [not_lt_of_ge gt.le, show ¬ s < n + 1 by omega, h]

private theorem lane_lows (s : ℕ) (hs : s < 128) : lane lows s = 2^108-1 := by
  rw [lows, lane_fill _ (fun _ => by decide), if_pos hs]

private theorem lane_flags (s : ℕ) (hs : s < 128) : lane flags s = 2^108 := by
  rw [flags, lane_fill _ (fun _ => by decide), if_pos hs]

private def Small (w : ℕ) := ∀ s < 128, lane w s < 2^108

private theorem small_lows : Small lows := by
  intro s hs
  rw [lane_lows s hs]; decide

private theorem small_remainder {w : ℕ} (h : Small w) (s : ℕ) (hs : s < 128) :
    2 * (w % 2^(109*s)) < 2^(109*s) := by
  cases s with
  | zero => simp [Nat.mod_one]
  | succ s =>
    have hw := h s (by omega)
    change w / 2^(109*s) % 2^109 < 2^108 at hw
    rw [Nat.mul_succ, pow_add, Nat.mod_mul]
    have hmod := Nat.mod_lt w (show 0 < (2:ℕ)^(109*s) by positivity)
    have hmul := Nat.mul_le_mul_left ((2:ℕ)^(109*s)) (show _ + 1 ≤ 2^108 from hw)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

private theorem lane_plus {w s : ℕ} (h : Small w) (hs : s < 128) :
    lane (w + lows) s = lane w s + (2^108-1) := by
  have h₁ := small_remainder h s hs
  have h₂ := small_remainder small_lows s hs
  have hg := h s hs
  change (w+lows) / 2^(109*s) % 2^109 = _
  rw [Nat.add_div (by positivity : 0 < (2:ℕ)^(109*s)), if_neg (by omega), add_zero, Nat.add_mod]
  change (lane w s + lane lows s) % 2^109 = _
  rw [lane_lows s hs, Nat.mod_eq_of_lt (by omega)]

private theorem small_peel {w : ℕ} (h : Small w) : Small (peel w) := by
  intro s hs
  rw [peel, lane_and]
  exact lt_of_le_of_lt Nat.and_le_left (h s hs)

private theorem lost_bit {w s : ℕ} (h : Small w) (hs : s < 128) (hne : lane w s ≠ 0) :
    ∃ b, (lane w s).testBit b = true ∧ (lane (peel w) s).testBit b = false := by
  have hg := h s hs
  by_contra! hall
  have he : lane w s + (2^108-1) = 2^108 + (lane w s - 1) := by omega
  have low : lane w s ≤ lane w s - 1 := by
    apply Nat.le_of_testBit
    intro b hb
    have hb' : b < 108 := by
      by_contra! ht
      rw [Nat.testBit_lt_two_pow (hg.trans_le (Nat.pow_le_pow_right (by decide) ht))] at hb
      contradiction
    have he' := hall b hb
    rw [peel, lane_and, lane_plus h hs, Nat.testBit_and, he] at he'
    have hbit : (2^108 + (lane w s - 1)).testBit b = (lane w s - 1).testBit b := by
      have hm : (2^108 + (lane w s - 1)) % 2^108 = lane w s - 1 := by
        rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      have hm' := congrArg (fun v : ℕ => v.testBit b) hm
      simpa only [Nat.testBit_mod_two_pow, decide_eq_true hb', Bool.true_and] using hm'
    rw [hbit, hb, Bool.true_and] at he'
    simpa using he'
  omega

private theorem peel_sub {w s b : ℕ} (h : (lane (peel w) s).testBit b = true) :
    (lane w s).testBit b = true := by
  rw [peel, lane_and, Nat.testBit_and] at h
  exact (Bool.and_eq_true_iff.mp h).1

private theorem peel_count {w s : ℕ} (h : Small w) (hs : s < 128) (S : Finset ℤ)
    (bits : ∀ b, (lane w s).testBit b = true → (b : ℤ) ∈ S) (n : ℕ)
    (hne : lane (peel^[n] w) s ≠ 0) : n + 1 ≤ S.card := by
  induction n generalizing w S with
  | zero =>
    obtain ⟨b,hb,_⟩ := lost_bit h hs hne
    exact Finset.card_pos.mpr ⟨b,bits b hb⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hne
    have hw : lane w s ≠ 0 := by
      intro hz
      apply hne
      have z (j : ℕ) : lane (peel^[j] w) s = 0 := by
        induction j with
        | zero => exact hz
        | succ j hj => rw [Function.iterate_succ_apply', peel, lane_and, hj, Nat.zero_and]
      rw [← Function.iterate_succ_apply]; exact z _
    obtain ⟨b,hb,hb'⟩ := lost_bit h hs hw
    have m := bits b hb
    have he (a : ℕ) (ha : (lane (peel w) s).testBit a = true) : (a : ℤ) ∈ S.erase b := by
      apply Finset.mem_erase.mpr
      refine ⟨?_,bits a (peel_sub ha)⟩
      intro h'
      have : a = b := by omega
      subst a; rw [hb'] at ha; contradiction
    have ih' := ih (small_peel h) (S.erase b) he hne
    have := Finset.card_erase_add_one m
    omega

private theorem flag_count {w s : ℕ} (h : Small w) (hs : s < 128) (S : Finset ℤ)
    (bits : ∀ b, (lane w s).testBit b = true → (b : ℤ) ∈ S)
    (ok : lane ((peel (peel (peel w)) + lows) &&& flags) s ≠ 0) : 4 ≤ S.card := by
  apply peel_count h hs S bits 3
  change lane (peel (peel (peel w))) s ≠ 0
  intro he
  apply ok
  rw [lane_and, lane_plus (small_peel (small_peel (small_peel h))) hs, he, lane_flags s hs]
  decide

private theorem lane_shift {w s d : ℕ} (h : ∀ i < 128, lane w i ≤ 1) (hs : s < 128)
    (hd : d < 108) : lane (w <<< d) s = lane w s <<< d := by
  have hh : lane w s <<< d < 2^109 := by
    rw [Nat.shiftLeft_eq]
    have hg := Nat.mul_le_mul_right (2^d) (h s hs)
    rw [one_mul] at hg
    exact hg.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  apply lane_ext hh
  intro b hb
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hd' : d ≤ b
  · rw [decide_eq_true (by omega : 109*s+b ≥ d), decide_eq_true hd',
        Nat.add_sub_assoc hd', lane_bit _ _ _ (by omega)]
  · rw [decide_eq_false (show ¬b ≥ d from hd'), Bool.false_and]
    cases s with
    | zero => simp [show ¬b ≥ d from hd']
    | succ s =>
      have hx : lane w s < 2^(109+b-d) := lt_of_le_of_lt (h s (by omega))
        (one_lt_pow₀ (by decide) (by omega))
      rw [show 109*s.succ+b-d = 109*s+(109+b-d) by omega,
        ← lane_bit w s _ (by omega), Nat.testBit_lt_two_pow hx, Bool.and_false]

private theorem lane_sign (s i : ℕ) (hs : s < 128) : lane (sign i) s = (high s i).toNat := by
  rw [sign, lane_fill _ (fun _ => (Bool.toNat_le _).trans_lt (by decide)), if_pos hs]

private theorem lane_units (s : ℕ) (hs : s < 128) : lane units s = 1 := by
  rw [units, lane_fill _ (fun _ => by decide), if_pos hs]

private theorem lane_mark {w s d : ℕ} {f : ℕ → Bool}
    (h : ∀ i < 128, lane w i = (f i).toNat) (hs : s < 128) (hd : d < 108) (b : ℕ) :
    (lane (w <<< d) s).testBit b = true ↔ f s = true ∧ d = b := by
  rw [lane_shift (fun i hi => (h i hi).le.trans (Bool.toNat_le _)) hs hd, h s hs]
  cases f s <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem lane_neg {w : ℕ} {f : ℕ → Bool}
    (h : ∀ i < 128, lane w i = (f i).toNat) (s : ℕ) (hs : s < 128) :
    lane (units ^^^ w) s = (!f s).toNat := by
  rw [lane_xor, lane_units s hs, h s hs]
  cases f s <;> rfl

private def val (u : List ℕ) (s i : ℕ) := if high s i then 15-height u i else height u i

private theorem sq_rev {i j : ℕ} (hi : i < 16) (hj : j < 16) : sq (15-i) (15-j) = sq i j := by
  unfold sq; congr 1; omega

private theorem sq_flip {i j : ℕ} (hi : i < 16) (hj : j < 16) : sq (15-i) j = sq i (15-j) := by
  unfold sq; congr 1; omega

private theorem old_bit {u : List ℕ} {s i j : ℕ} (hs : s < 128)
    (hx : height u i < 16) (hy : height u j < 16) :
    (lane (oldEdge u i j) s).testBit (pack (sq i j + sq (val u s i) (val u s j))) = true := by
  have hop : ∀ a < 128, lane (sign i ^^^ sign j) a = (high a i ^^ high a j).toNat := by
    intro a ha
    rw [lane_xor, lane_sign a _ ha, lane_sign a _ ha]
    cases high a i <;> cases high a j <;> rfl
  unfold oldEdge
  simp only [lane_or, Nat.testBit_or, Bool.or_eq_true]
  rw [lane_mark (f := fun a => !(high a i ^^ high a j)) (lane_neg (f := fun a => high a i ^^ high a j) hop) hs (pack_lt _),
      lane_mark (f := fun a => high a i ^^ high a j) hop hs (pack_lt _)]
  cases ei : high s i <;> cases ej : high s j <;>
    simp [val, ei, ej, sq_rev hx hy, sq_flip hx hy]

private theorem new_bit {u : List ℕ} {s k j b : ℕ} (hs : s < 128)
    (ht : (lane (newEdge u k j) s).testBit b = true) :
    val u s j ≠ k ∧ pack (j^2 + sq k (val u s j)) = b := by
  have hsign : ∀ a < 128, lane (sign j) a = (high a j).toNat := fun a ha => lane_sign a j ha
  unfold newEdge at ht
  simp only [lane_or, Nat.testBit_or, Bool.or_eq_true] at ht
  rcases ht with ht|ht
  · split at ht
    · simp [lane] at ht
    · rw [lane_mark (f := fun a => !high a j) (lane_neg (f := fun a => high a j) hsign) hs (pack_lt _)] at ht
      have h : high s j = false := by simpa using ht.1
      simpa only [val, h, Bool.false_eq_true, ↓reduceIte] using And.intro (by assumption : height u j ≠ k) ht.2
  · split at ht
    · simp [lane] at ht
    · rw [lane_mark (f := fun a => high a j) hsign hs (pack_lt _)] at ht
      simpa only [val, ht.1, ↓reduceIte] using And.intro (by assumption : 15-height u j ≠ k) ht.2

private theorem merge_bit (f : ℕ → ℕ) (n s b : ℕ) :
    (lane (merge f n) s).testBit b = true ↔ ∃ i < n, (lane (f i) s).testBit b = true := by
  induction n with
  | zero => simp [merge, lane]
  | succ n ih =>
    rw [merge, lane_or, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i,hi,h⟩ | h)
      · exact ⟨i,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt|rfl
      · exact .inl ⟨i,lt,h⟩
      · exact .inr h

private theorem sign_code (n : ℕ) (f : ℕ → Bool) :
    ∃ s < 2^n, ∀ i < n, s.testBit i = f i := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,h⟩ := ih
    cases e : f n with
    | false =>
      refine ⟨s,hs.trans (Nat.pow_lt_pow_right (by decide) (by omega)), fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt | rfl
      · exact h i lt
      · exact (Nat.testBit_lt_two_pow hs).trans e.symm
    | true =>
      have hm : (2:ℕ)^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      refine ⟨s ||| 2^n,Nat.or_lt_two_pow (hs.trans hm) hm,fun i hi => ?_⟩
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with lt | rfl
      · simp [ne_of_gt lt, h i lt]
      · simp [e]

private theorem decode (p : Equiv.Perm (Fin 16)) (low : (p 0).val < 8)
    (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i)) :
    ∃ (u : List ℕ) (s : ℕ), u.Perm (List.range 8) ∧ s < 128 ∧
      (∀ i < 16, height u i < 8) ∧ (∀ i : Fin 16, val u s i.val = (p i).val) := by
  let row (i : Fin 8) : Fin 16 := ⟨i,by omega⟩
  let q (i : Fin 8) := coord (p (row i)).val
  have bound (i : Fin 8) : q i < 8 := by unfold q coord; omega
  have inj : Function.Injective q := by
    intro i j hij
    change coord (p (row i)).val = coord (p (row j)).val at hij
    unfold coord at hij
    have e : p (row i) = p (row j) ∨ p (row i) = (p (row j)).rev := by
      simp only [Fin.ext_iff, Fin.val_rev]; omega
    rw [← hr] at e
    rcases e with e|e <;> replace e := p.injective e <;>
      simp only [Fin.ext_iff, row, Fin.val_rev] at e <;> omega
  let u := List.ofFn q
  have perm_len : u.length = 8 := List.length_ofFn
  have perm : u.Perm (List.range 8) := by
    have nd : u.Nodup := List.nodup_ofFn.mpr inj
    apply List.perm_of_nodup_nodup_toFinset_eq nd List.nodup_range
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp ha)
      exact List.mem_toFinset.mpr (List.mem_range.mpr (bound i))
    · rw [List.toFinset_card_of_nodup nd, List.toFinset_card_of_nodup List.nodup_range,
          List.length_range, perm_len]
  let f (i : ℕ) := if hi : i < 8 then decide (8 ≤ (p (row ⟨i,hi⟩)).val) else false
  obtain ⟨s,hs,c⟩ := sign_code 7 (fun i => f (i+1))
  have code (i : ℕ) (hi : i < 8) : (2*s).testBit i = f i := by
    rw [show 2*s = s*2^1 by ring, Nat.testBit_mul_two_pow]
    cases i with
    | zero =>
      have z : f 0 = false := by
        change decide (8 ≤ (p 0).val) = false
        exact decide_eq_false (by omega)
      simp [z]
    | succ i => simp [c i (by omega)]
  have read (i : ℕ) (hi : i < 16) : height u i = q ⟨coord i,by unfold coord; omega⟩ := by
    have hc : coord i < u.length := by simp only [u, List.length_ofFn, coord]; omega
    unfold height
    rw [List.getElem?_eq_getElem hc]
    exact List.getElem_ofFn hc
  refine ⟨u,s,perm,hs,fun i hi => (read i hi).trans_lt (bound _),?_⟩
  intro i
  have hi : coord i < 8 := by unfold coord; omega
  let j : Fin 8 := ⟨coord i,hi⟩
  have hs' : (2*s).testBit (coord i) = decide (8 ≤ (p (row j)).val) := by
    rw [code _ hi]
    exact dif_pos hi
  have hu : height u i = coord (p (row j)).val := read _ i.isLt
  unfold val high
  rw [hs', hu]
  by_cases hh : 8 ≤ i.val
  · have he : row j = i.rev := by simp only [row,j,coord,Fin.ext_iff,Fin.val_rev]; omega
    rw [he,hr,Fin.val_rev,decide_eq_true hh]
    unfold coord
    simp; split <;> omega
  · have he : row j = i := by simp only [row,j,coord,Fin.ext_iff]; omega
    rw [he,decide_eq_false hh]
    unfold coord
    by_cases hv : 8 ≤ (p i).val <;> simp [hv] <;> omega

private theorem search_perm {u xs : List ℕ} (h : u.Perm xs) (tail : List ℕ)
    (ok : search xs tail u.length = true) : check (u.reverse ++ tail) = true := by
  induction u generalizing xs tail with
  | nil => simpa [search] using ok
  | cons a u ih =>
    have ha : a ∈ xs := h.mem_iff.mp (by simp)
    have hp : u.Perm (xs.erase a) := (h.trans (List.perm_cons_erase ha)).cons_inv
    rw [List.length_cons, search, List.all_eq_true] at ok
    simpa [List.reverse_cons] using ih hp (a :: tail) (ok a ha)

private theorem search_step {xs tail : List ℕ} {n : ℕ}
    (ok : ∀ i ∈ xs, search (xs.erase i) (i :: tail) n = true) : search xs tail (n+1) = true := by
  rw [search, List.all_eq_true]; exact ok

private def colors (p : Equiv.Perm (Fin 16)) : Finset ℤ :=
  (Finset.univ.filter (fun q : Fin 16 × Fin 16 => q.1 < q.2)).image
    (fun q => ((q.1 : ℤ) - q.2)^2 + ((p q.1 : ℤ) - p q.2)^2)

private theorem sq_int (a b : ℕ) : (sq a b : ℤ) = ((a : ℤ) - b)^2 := by
  unfold sq
  rcases le_total a b with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_pow, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_pow, Nat.cast_sub h]

private theorem left_old {p : Equiv.Perm (Fin 16)} {u : List ℕ} {s : ℕ}
    (hs : s < 128) (hu : ∀ i < 16, height u i < 8)
    (hv : ∀ i : Fin 16, val u s i.val = (p i).val)
    (i j : Fin 16) (hij : i < j) (hl : i.val+j.val ≤ 15) :
    (lane (old u) s).testBit (pack (sq i j + sq (p i) (p j))) = true := by
  have hi := hu i i.isLt
  have hj := hu j j.isLt
  unfold old
  apply (merge_bit _ _ _ _).mpr
  refine ⟨7-i.val, by omega, ?_⟩
  dsimp only
  rw [show 7-(7-i.val) = i.val by omega]
  apply (merge_bit _ _ _ _).mpr
  refine ⟨j.val-(i.val+1), by omega, ?_⟩
  rw [show i.val+1+(j.val-(i.val+1)) = j.val by omega, ← hv i, ← hv j]
  exact old_bit hs (by omega) (by omega)

private theorem covers {p : Equiv.Perm (Fin 16)} {u : List ℕ} {s : ℕ}
    (hs : s < 128) (hu : ∀ i < 16, height u i < 8)
    (hv : ∀ i : Fin 16, val u s i.val = (p i).val) (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i))
    {b : ℕ} (hb : (b : ℤ) ∈ colors p) : (lane (old u) s).testBit (pack b) = true := by
  obtain ⟨⟨i,j⟩,hij,he⟩ := Finset.mem_image.mp hb
  have lt : i < j := (Finset.mem_filter.mp hij).2
  have eq : sq i j + sq (p i) (p j) = b := by
    apply Int.ofNat_injective
    change ((sq i j + sq (p i) (p j) : ℕ) : ℤ) = (b : ℤ)
    rw [Nat.cast_add, sq_int, sq_int]; exact he
  rw [← eq]
  by_cases hl : i.val + j.val ≤ 15
  · exact left_old hs hu hv i j lt hl
  have hrev (a b : Fin 16) : sq b.rev a.rev = sq a b := by
    rw [Fin.val_rev, Fin.val_rev]; unfold sq; congr 1; omega
  have h := left_old hs hu hv j.rev i.rev
    (by simp only [Fin.lt_def, Fin.val_rev]; omega) (by rw [Fin.val_rev, Fin.val_rev]; omega)
  rwa [hr,hr,hrev,hrev] at h

private theorem score_ok {p : Equiv.Perm (Fin 16)} {u : List ℕ} {s : ℕ}
    (hs : s < 128) (hu : ∀ i < 16, height u i < 8)
    (hv : ∀ i : Fin 16, val u s i.val = (p i).val) (hr : ∀ i, p (Fin.rev i) = Fin.rev (p i))
    (k : ℕ) (hk : k < 16) (win : lane (score u k) s ≠ 0) :
    ∃ y : Fin 16, 0 ≠ y ∧ (∀ i : Fin 16, (i = 0 ∨ i = y) → ¬ (i.rev = 0 ∨ i.rev = y)) ∧
      4 ≤ (colors (p * Equiv.swap 0 y) \ colors p).card := by
  unfold score at win
  split at win
  · simp [lane] at win
  rename_i he
  let y := p.symm ⟨k,hk⟩
  have hy : (p y).val = k := by simp [y]
  have h0 : height u 0 = coord (p 0).val := by
    have b := hu 0 (by decide)
    rw [← hv]
    change height u 0 = coord (val u s 0)
    unfold val coord
    split <;> omega
  have hne : y ≠ 0 := by
    intro e
    rw [e] at hy
    exact he (by rw [h0,hy])
  have hlast : y ≠ (0 : Fin 16).rev := by
    intro e
    rw [e,hr,Fin.val_rev] at hy
    apply he
    rw [h0]; unfold coord; omega
  refine ⟨y,hne.symm,?_,?_⟩
  · have good : ∀ a : Fin 16, a ≠ 0 → a ≠ (0 : Fin 16).rev →
        ∀ i : Fin 16, (i = 0 ∨ i = a) → ¬ (i.rev = 0 ∨ i.rev = a) := by decide
    exact good y hne hlast
  let hash (z : ℤ) : ℤ := (pack z.toNat : ℤ)
  refine le_trans (b := ((colors (p * Equiv.swap 0 y) \ colors p).image hash).card)
    ?_ Finset.card_image_le
  apply flag_count _ hs _ _ win
  · intro r hr'
    rw [lane_and, lane_lows _ hr']
    exact Nat.and_lt_two_pow _ (by decide)
  intro b hb
  rw [lane_and, lane_xor, lane_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and] at hb
  have bit := (Bool.and_eq_true_iff.mp hb).1
  have proj : ∀ a c : Bool, (a ^^ (a && c)) = true → a = true ∧ c = false := by decide
  obtain ⟨new,not_old⟩ := proj _ _ bit
  obtain ⟨j,hj,hit⟩ := (merge_bit _ _ _ _).mp new
  obtain ⟨ne,eq⟩ := new_bit hs hit
  let i : Fin 16 := ⟨j+1,by omega⟩
  have hi : 0 < i := by change 0 < j+1; omega
  have hpi : val u s (j+1) = (p i).val := hv i
  rw [hpi] at ne eq
  rw [← eq] at not_old ⊢
  apply Finset.mem_image.mpr
  refine ⟨(((j+1)^2 + sq k (p i) : ℕ) : ℤ),Finset.mem_sdiff.mpr ⟨?_,?_⟩,by simp only [hash, Int.toNat_natCast]⟩
  · have ne' : i ≠ y := by intro h; rw [h,hy] at ne; contradiction
    apply Finset.mem_image.mpr
    refine ⟨(0,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hi.ne' ne', hy, Fin.val_zero, Nat.cast_zero]
    simp only [Nat.cast_add, sq_int, Nat.cast_pow, i]
    ring
  · intro h
    rw [covers hs hu hv hr h] at not_old; contradiction

private theorem pick {u : List ℕ} {s : ℕ} (hu : u.length = 8) (hs : s < 128) (ok : check u = true) :
    ∃ k < 16, lane (score u k) s ≠ 0 := by
  by_contra! fail
  have hf := lane_flags s hs
  unfold check at ok
  dsimp only at ok
  simp only [eval_ok _ hu] at ok
  have nf : lane flags s ≠ 0 := by rw [hf]; decide
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [fail 0 (by decide)]
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 15 (by decide)]
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 15 (by decide), fail 1 (by decide)]
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 15 (by decide), fail 1 (by decide), fail 14 (by decide)]
  split at ok
  · rename_i e
    apply nf
    rw [← e]
    simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 15 (by decide), fail 1 (by decide), fail 14 (by decide), fail 2 (by decide)]
  have e := eq_of_beq ok
  apply nf
  rw [← e]
  simp only [lane_or, Nat.zero_or, fail 0 (by decide), fail 15 (by decide), fail 1 (by decide), fail 14 (by decide), fail 2 (by decide), fail 13 (by decide)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last0 : search ((List.range 8).erase 0) [0] 7 = true := by
  apply search_step
  intro j hj
  simp [List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last1 : search ((List.range 8).erase 1) [1] 7 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last2 : search ((List.range 8).erase 2) [2] 7 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last3 : search ((List.range 8).erase 3) [3] 7 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last4 : search ((List.range 8).erase 4) [4] 7 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last5 : search ((List.range 8).erase 5) [5] 7 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last6 : search ((List.range 8).erase 6) [6] 7 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 2200 in
private theorem last7 : search ((List.range 8).erase 7) [7] 7 = true := by
  apply search_step
  intro j hj
  simp [List.erase, List.range_succ] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals as_aux_lemma => decide +kernel

private theorem checked : search (List.range 8) [] 8 = true := by
  apply search_step
  intro i hi
  change i ∈ [0,1,2,3,4,5,6,7] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact last0
  · exact last1
  · exact last2
  · exact last3
  · exact last4
  · exact last5
  · exact last6
  · exact last7

private theorem normalized (p : Equiv.Perm (Fin 16))
    (low : (p 0).val < 8) (hr : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin 16, x ≠ y ∧
      (∀ i : Fin 16, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (p * Equiv.swap x y) \ colors p).card := by
  have rev (i : Fin 16) : p i.rev = (p i).rev := by
    have h := DFunLike.congr_fun hr i.rev
    simpa [Equiv.Perm.mul_apply] using h.symm
  obtain ⟨u,s,hp,hs,hu,hv⟩ := decode p low rev
  have len : u.reverse.length = 8 := by rw [List.length_reverse, hp.length_eq, List.length_range]
  have ok := search_perm ((List.reverse_perm u).trans hp) [] (len.symm ▸ checked)
  rw [List.reverse_reverse, List.append_nil] at ok
  obtain ⟨k,hk,win⟩ := pick (by rw [hp.length_eq,List.length_range]) hs ok
  exact ⟨0,score_ok hs hu hv rev k hk win⟩

private theorem reflected (p : Equiv.Perm (Fin 16)) : colors (Fin.revPerm * p) = colors p := by
  unfold colors
  apply congrArg (Finset.image · _)
  funext q
  simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp only [Nat.cast_add]
  ring

theorem exchange (p : Equiv.Perm (Fin 16))
    (hr : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x y : Fin 16, x ≠ y ∧
      (∀ i : Fin 16, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (p * Equiv.swap x y) \ colors p).card := by
  by_cases low : (p 0).val < 8
  · exact normalized p low hr
  have lo : ((Fin.revPerm * p : Equiv.Perm (Fin 16)) 0).val < 8 := by
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  have rot : Fin.revPerm * (Fin.revPerm * p) * Fin.revPerm = Fin.revPerm * p := by
    rw [mul_assoc,hr]
  obtain ⟨x,y,hxy,leg,hc⟩ := normalized (Fin.revPerm * p) lo rot
  rw [mul_assoc, reflected, reflected] at hc
  exact ⟨x,y,hxy,leg,hc⟩

end Rook16


namespace RookCredit

private def T18_0_0 : Table where
  a := 0
  tag := 0
  many := true
  shift := 520
  width := 8
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xa09f9e9d9c9b9a99989796959493929100000082908f8e8d8c8b8a898887868584830000008281807f7e7d7c7b7a79787776757400000000737271706f6e6d6c6b6a69686766000000006564636261605f5e5d5c5b5a59580000005700565554535251504f4e4d4c4b4a000000004948004700464500444337004241000000403f3e3d3c003b3a393800373635340000000033003231302f002e2d2c2b002a290000002800272600250024232221201f1e000000001d1c1b09001a00001900181700160000000015140013121100000010000f0e0d0c0000000000000000000000000b000a00000000000000000009000000000000000800070000000000000000000006050403000100000000000002000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000
  slots := 0x5080000a08000140000027e00004f800009e800013c000027600004e800009b800013500002680000000000097800012e000025a00004b0000095800012a000025200004a00136938000126000024a0000490000090800011d0000238000046c011a7380001199c46186000045c01164f8022a8d00450f600004480000888022033000021e000042801097c00001080041da8008330801055800245040040d1800811e800008000000fd004e5ee007b39666f569801e8c10044de6007927400f145801fef000001de00003b400007600000e40048dc6007130000e157001c09c0037d14006f1e000006e801b85400001b6000036800006880202bf0033d5a007733800007580198770000196000032800006380000fe002f558005e26800bb440017476000019000002e000005b80000b6000016a00002ac00006c80000a90000150000029c000053000003f0000146000026000004b8000096000012a000025000931f0000092000010a00002900000418000082000007a0000200000039000006000000e000378f0000037000006d0000000000017800000000000000000000000013000001d000004a000002c00000000000000000000000000000000000000000000000
  entries := 0x3600360000000000000000000000000000003000003000000000000000000000000000003a0000003a000000000000000000000000003500000000350000000000000000000000003a00000000003a00000000000000000000003700000000000037000000000000000000003a000000000000003a0000000000000000003a00000000000000003a00000000000000003a0000000000000000003a000000000000003a000000000000000000003a0000000000004200000000000000000000004200000000004a0000000000000000000000004a000000004a000000000000000000000000004a0000005200000000000000000000000000005200005200000000000000000000000000000052005200000000000000000000000000000000520052520000000000000000000000003026005200525252000000000000000000000030360052005252524a0000000000000000353a30360052005252524a4a0000000000003a353a30360052005252524a4a4200000000373a353a30360052005252524a4a423a00003a373a1b3a30360052000052524a4a423a3a1c3a373a353a1f000052003a3a00003a3a3a3a3a3a373a353a0000003a0052523b4a00423a3a3a3a373a2e0030360080002c52434a4a423a3a3a3a370035303036007b00524200424a423a3a2a3a373a323a3036007d00351a00464631363a3a25253a35312c2b006b0011373b3a353834353a37373a35382a35006f00003a3a3a3a3a3a3a3a3a373a353a30360074005200000000000000000000000000003600520052520000000000000000000000003036005200525252000000000000000000003a03360052002252524a0000000000000000353a30070052005050504a4a0000000000003a353a30360050003d2c524a4a0000000000373a353a30310052005252524a4a423a000027373a273a30360052000052524a4a423a3a3a3a193a353a30000052002c42004242423a3a3a3a373a353a00000042002f2a334a00423a3a3a3a373a353a3017006400001e30282821183737373718000e0f16003700214548454a423a3a3a3a373a353a3036007f00352000364a20253a3a24003a35202036005a003a37373a373a3a373a37373a353a302f007100223a523a223a3a3a3a3a373a353a30360074005252000000000000000000000000303600d500323152000000000000000000003a301b0052005252524a0000000000000000353a00360052004e38524a4a0000000000003a353a301c0052003b3b524a4a4200000000373a2f3a18250052004b2a524a4a423a00003a373a353a3000005200000505050505050500030000000105010005003b35004a4a423a3a3a3a373a353a1c22005800474f524a00423a3a3a3a373a351e30330083000200261e1e3a3a3a3a3a370e091b0400003a00523235324a423a3a1a3a373a222a3032006d002b30302640190e1010100027323030300040003a30373a303a33303a30373a303a3030006a00354d351d353a3530353a3530353a3030006a001f21000000000000000000000000001b002100525252000000000000000000003a30360052003e22223e000000000000000035132f06003e00002c2c2c2c0000000000002c2c2c292c002c00384a314a4a4200000000373a353a0036004a0021212121212121000002002121212120002100004a3a4a4a423a3a3a3a373a353a0e02004a00201b004a4a42223a3a3a373a3532292f004a00272121230029292929292912020800050029001815504a4a423a3a3a3a373a0005050d0050001700001737281f1f1f37371f000f1617003700351515174a151a3a3a38053a351515170050001a14413a353a0e151a15373a353a1815005000353701003537010035370100353701000037002f00000000000000000000000000002f002f00132f2f0000000000000000000026002f002f005252524a0000000000000000353a30360074000404040404000000000000000004040400040025422534424200000000373a1f1b04350042003a363a393a3a3a00003a373a2028301a003a00003e424242423a3a3a3a373a213a1c0b0042003a05003a3a3a3a3a3a3a373a33380035003a001f37241e003a3a3a3a3a373a1a00161b003a00023a3a3a093a3a3a3a3a370000003000003a00000003003b3b3a3a3a3a373a00000000003b00350000003a11043a3a3a002835000000003a003a00373a003a02003a00373a003a0200003a000839300008393000083930000839300000390003190000000000000000000000000019001900000707000000000000000000000007070007004a4a4a4a4a0000000000003a353a3036004a0023351f2d303535000035351f351f142f003500001a1a00121a1a1a1a02001a1a191a00001a001a153a34003a3a3a3a3a37001f240000003a0000351a00043535353535350000353000003500350035350035000035003535003500000035000334300003343000033430000334300000340015000000000000000000000000000004001500161600000000000000000000000016110016001a0720000000000000000000000030000030002c0f2c150000000000000000151f2c00002c002b2b2b2b2b0000000000002b2b1e2b2b002b002344443d3d423a00003a2a3a35362a36004400003a3a323a3a3a3a043a213a233a2700003a0000230035353535353535353535352a0000350016003a34003a3a3a3a3a2b241f270005003a003700000037373737003737370000000000370035000035352000353500001435000035003500000035353535000000003535353500000035000035350000353500003530000435300000350006280000000000000000000000000034003400171c171000000000000000001511001c001c001c1c1c1c1a0000000000001a001a1c07001c00060d0d0d0d00000000000d0000030600000d00383838383838380000383738353830360038000000001e1e1e1e1e1e1e1e1e1e1e1c1e001e0037370600003737373737373700003036003700001c001c001c1c1c1c1c1c0000001c00001c001e0000001e1e1e1e001e1e1e00000000001e0000001c1c1c1c000000001c1c1c1c0000001c001c1c00001c1c00001c1c00001c1c0000001c002d00000000000000000000000000002d002d002207180000000000000000000000222200220014140f0700000000000000001400141400140017171717100800000000160011000817001700003939393939393939393739353919360039001e0000101e1e1e1e1e1e1e1e1e1e0000001e003737060000373737373737370000302400370000001c1c001c1c1c1c1c1c1c00001c00001c00000000001f1f1f1f1f1f1f1f00000000001f00010000010101000101000000010000010001001c001c1c001c00001c001c1c001c0000001c001f00000000000000000000000000001f001f00141400000000000000000000000014140014000707070000000000000000000007070700070001010101010100000000010100010101000100000000030303030303030303030303030003000001000000010101010101000001010000010000000000030303030303030300000000000300000001010101000000000101010100000001001e00000000000000000000000000001e001e00020200000000000000000000000000020002001a1a1a1a00000000000000001a1a1a1a001a0016161616160000000000001616161600001600151515151508000000000b151512151500150035353535003535353535353500000000003500000000001c1c1c1c1c1c1c1c00000000001c000000001717171717170000000000001700170000001a1a1a1a000000001a1a1a1a0000001a00001a1a00001a1300071a1300071a1300001a001a1a1a00001a1a1a1a1a1a1a0000001a001a00020000000202020200020202000000000002000101010100000000000000000101010100010004000000040404040004040400000000000400020002020002000002000202000200000002001c1c1c1c1c1c1c00001c1c1c1c1c1c1c001c00001b1b1b1b1b1b1b1b1b1b1b1b1b1b1b001b0001010001010101010101010101010000000100030300030003030303030303000003000003000600000000000000000000000000000600060000000000020202020202020200000000000200000000000000000000000000000000000000
  weights := 0x5200520052004a004a0042003a003a003a003a0037003a0035003a003000360000
  losses := 0x0
  rows := 0x900083007e006b0051003b00360036001d001d0002001b000000030000000000000000
  cols := 0x900083007e006b0051003b00360036001d001d0002001b000000030000000000000000
  lefts := 0x4800372042404cc0426066a05f206480fe8
  rights := 0xe8018a018c020801d6013a009600000208

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_0_0 : Receipt 18 T18_0_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_1_0 : Table where
  a := 1
  tag := 0
  many := true
  shift := 274
  width := 7
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0x9e009d9c9b9a99989796959493929190008f00808e8d8c8b8a898887868584838281000000807f7e7d7c7b7a797877767574737200030071706f6e6d6c6b6a6968676665646300000000626160005f5e5d5c5b5a595857560003005554535251504f4e4d4c4b4a4948470003004645000044434241403f3e313d3c3b000300003a39383736353433320031302f2e002d002c2b002a29282700002625242322000003002100201f001e001d1c1b1a19181700000000161500000000000014001312111000000f000e0d00000c0b0000000a090807060000050000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000002000001000000000000000000000000000000000000000000000000
  slots := 0xa14c4000000002810d000027e009f3a4013d6b80278c5004ed66009d2840137358000135004d06a0000000000097800012e000025a00004b0000095800012a000025200004a00136938000126000024a0000490000090800011d0047216000046c011a7380232d59c460fa008bac401164f8022a8d00450f600004480000888000110000021e000042801097c00210e60041da8008330801055800245040040d1800811e800008000000fd004e5ee007b394000099801e8c10044de60079274000078801fef0003bcce00003b400007600000e40048dc6007130000e157001c09c00001be000037800006e80000dc00001b60000368000068c05a0bf0033d5a007733800eb66801987700001960000328000063801fcbe002f558005e26800005d8017476000019000002e000005b80000b6000016a00002ac00006c80000c90000150000029c00005300000a50000036000026000004b8000096000012a00002500000498000092000010a0000290000041800008200001020000200000039000007100000e000001bc0000370000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x387000000000000000000000000000780003c000000000000000000000000190000019000000000000000000000006c0000000d8000000000000000000001a0000000006800000000000000000007c00000000003e00000000000000000200000000000002000000000000000007c00000000000000f8000000000000020000000000000000080000000000000840000000000000000042000000000021000000000000000000021000000000840000000000000000000010800000026000000000000000000000009800000a000000000000000000000000050880200000000000000000000000000042440000000000000000000000000000011220001100000000000000000064000308910040011000000000000001b007801c44880205001080000000000680003c00e2844010264c00a00000001f006c01e007132200814264201080000001a3664f0038a110040a1321420101f007cd1b327801c50000204c990a14280fa03e10d993c00e26420000442010a1407d01f340801e00710a2008140042850a03e80f9a2c64f003918f8040a1321008501f407cd04327801c7e7401d3c990a14280fa03e5cd993600e3d3400398405cca13e6c99c3448a18005d98e00680193664da03680f193664d8038e40004085121428501f407cd1b327800086880200000000000000000000003c00e222000028000000000000000000c80001eca20080026000000000000003600f00389818040a002100000000000d00027000c7468020509802100000003e00d991c006a844010284c840000000100346cb0e004541b006d42642840203e00f9a3664b8038a000040a1321428501f407cd1b322c00d6e600001c850a14280fa03e68d8928009212c0092800850a1407d01f346cc900039d0000005910800d043468c9a1e209000069100346d31e4284c1f407ca1b326401b746801a3c68e204280e203c68c993c00e3a400101c346cd1e407901c346cc9e0071d000074f1d3674f1a3680f1a3664f0000e89002a000000000000000000000540152a880005000000000000000000190000e68240100040000000000000006c01e000101500814004200000000001a0030f0038a0f0040413004200000007c01b16780054c88020489108042000200014d913c00aa444010214c85080406c01f346c90d007130000183060c18300060000100001000018680004d0a1428501f4078d1b087800d426c02036010a14280fa03e68d993c00c3900006182458016407d0161e206890025022004ca2630850913e80f8d364890028d04802848a14003c0000000a00285000a287401b2c44e0e30749202c44d8e30009af0000c9e3458c9e3458c9e3458c9e0001a10000140000000000000000006400038a100040010000000000000001b007801c40200204401080000000000680193c00e221600427228402100010003424c9d001539c0070e14387001b08002801840580387000040a10a1428501f407cb94323800d502000008850a14280fa03e68d993c00e2132006160030f923e7cf9f0a6c2890048f8500292a242010a03e80f9a00081800694d800000c802850012366c11b0e1c00936680193c98e0e423c50218683993c00e28400100a106c41e403100a106c41e003140000009120000912000091200009000048f8000000000000000000000000040103e3000000000000000000000000c000000c34000004c000000000000006c000000132000814004200000000001a0064f0038f82800a142800a0000000080050a140050a6c0002e84a8042000200028d893c006a1400101a404d000407c01f186c6900055000006132642850853e80f923644b0030983800011020408101f407cc9b307401b404401f4e010a14280fa03e68d8b080052b00002033e7c01f3e7cf9f346c0000000f80000001f067cf9f3e7cf803600000007cd00327801c087c2813e08d00327801c3e7c01f0200d803c7c19f0200d803c0019f000019d340019d340019d340019d0000e8700000000000000000000000007801e3c200005c000000000000000001a000172e84020428402100000003e00d993c00e211600587162c00b0000000162c58a0028599004cd98366c01b360089a3630800326c0001830606183060c080c600080000c180000000244891224489122048912004890c00d2100010a1407d01f3458300002908000000003400d1a3468d1a346400000688002040710004000000008002040010206801a0000d00346801a0000d00340001a000000a1400000142800014280000000500000020000000000000000001c0000e1cb802e00a000000000000001200000172e1801020005800000000004001000007901000408100040000000080020008002040500142810a00280000000500142800a14b802a74e963a00e9d00748102c7400a3a0001f3c70f9f3e7cf9f3e68990180099f0400000366cd9b366cd9b346cc9b006cd8c0060f80147cf9f3e68f922818000287c0000000d003468d1a346801a000000034680190668d003400b0000680190600d1a0000d00346801a0000d00346801a0000d000000d1a0000d1a0000d1a0000d000068600000000000000000000000000000c18180040000000000000000000000c000060000006000000000000000000300000030200006801a00000000000d00306800e344801a306800a0000000340001a340031a2c0081620580160000b0028582000058b3c00f1e3c78f003c7801e346cc9e0070f010070e003870e1c3870e1a36000000070000003c78f003c78f1e3c78000000001e3c000003c00f1e0078f1e00780000000f1e0060f003c00f00007801e0078f003c78f003c0001e0078f003c0001e00780003c900000000000000000000000004800f243c0000014000000000000003801e0078f0e00381000000000000000e003870010380000448904001000004000102048012240001274e9d3a74e9d3a74d1b327401c3a00000204081020408102040810200001036000000000d9b366cd9b006cc9b006cd8000007001c0070e1c3870e0038000003800000007001c3870e1c3800e00000001c3800e1c007001c0000e003800e1c0070e00007001c3800e00007001c3800e000070900240000000000000000000004801224a00005000000000000000000280000e280c000000c183060c183060c180060018300000000204001020408102040000000081000000100040800204080020000000040800204081000400000000800204001020000100040800200001000408002000010000000000000000000000000000002c58b00340000000000000000000006801a34380001c0000000000000000000000040e140050a14000000000000002850a002850e003870e1c00200003000e1c387001c39a00000003468d1a3468d003464d000068000000068d003468d1a3468d00000001a00000003400d1a3468d1a00680000000d1a0068d1a3400d00000001a006800034680003400d1a00680003400d1a006800034e00000000000000000000000000001c380c003000c0000000000000018006001834400000000000000000000000000007110f000078f1e3c0061e0078f1e3c7801e3c000000000d1a0068d1a3468d1a340001a000000000000000000000000000000000
  weights := 0x2200000020002800260021002100210020001f0020001f001a001b0019001e0000001c
  losses := 0x0
  rows := 0x4b0044003b003500290020001b001b0010000f0002000e000000000000000000000000
  cols := 0x4b0044003b003500290020001b001b0010000f0002000e000000000000000000000000
  lefts := 0x234019c021e026c01c8023402c6036807e4
  rights := 0x11200cc00f8010000f8009e007401120000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_1_0 : Receipt 18 T18_1_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_2_0 : Table where
  a := 2
  tag := 0
  many := true
  shift := 422
  width := 8
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0x4a900a8a7a6a5a4a3a2a1a09f9e9d00299c9b9a999897969594939291908f8e8d008c8b278a898887868584838281807f7e7d00297c7b7a797877767574737271706f6e6d00006c006b6a69006867666564636261605f00295e5d5c5b5a595857565554535251504f004e4d004c00004b4a4948004746454400360029434241403f00003e3d3c3b3a393837360035340033003231302f002e2d2c002b002a00292827002625002400230022210020001f000c001e001d1c0000001b1a191800000000000017161500141312110000100f000e000d000c0000000b0000000000000000000000000000000000000000000a090008000000000000000000000000000007060500000000000000040000000000000000030201000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x4c401418f802810d0000000009f3a4013d6b80278c5004ed66009d2840137358000135004d06a00004c0012f8f0025d0c004b5f400963a0012b6b00254c4004a56400942800136938024c7c000024a0000490000090800011d0047216000046c011a7380001199c46186000045c01164f8022a8d00450f600004480000888000110000021e000042801097c00210e60041da800833080105580024504000020600811e800008000000fd9cbdd1e007b394000099801e8c10044de6007927400f145801fef0003bcce00003b400007600000e40048dc6007130000e157001c09c0037d14006f1e000006e80000dc00001b6000036800006880202d00033d5a007733800007580198770000196000032800006380000fe002f558005e26800005d8017476000017200002e000005b80000b6000016a00002ac00006c80192a9002a0ea000029c0000288014a3f000014600002600000430000096000012a000014000931f000002c000010a00002100000418000091000007a00000ac0000390000071000009c00001bc000015000006d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3b003b00000000000000000000000000003f0000003f000000000000000000000000003700000000370000000000000000000000004000000000004000000000000000000000003600000000000036000000000000000000003f000000000000003f0000000000000000003f00000000000000003f00000000000000003d0000000000000000003d000000000000004000000000000000000000400000000000003f00000000000000000000003f00000000003f0000000000000000000000003f54000000430000000000000000000000000097003f003f00000000000000000000000000007f543f00000000000000000000000000003b3f54002400000000000000000000000000000000241a00003f000000000000000000003f00000ba71720003f4300000000000000002f1000000043473f0000433f00000000000040370000021a8c0903003f003f3f000000003640003f000000681b3b003f43003f4000003f3600373f000026782f3f003f433f00403d3f3f0040373f003b3f785432003f433f3f003d3f003640373f0000005a4300003f433f00403d3f3f36403700003b0343383f0000433f3f403d3f3f3640373f003b237e403f003f433f3f403d3f3f3640373d003b3f80433f003f3f3f3f403d3f3f3640373f003b3f8033360033303134302834383633373f00303168003c003b3e3f3c403b3b3f3640373c003b007c543f003f403f3f403d3f3f3640373f003b008010000000000000000000000000000000000010541b0000000000000000000000000000073f545400003f000000000000000000003f00003f543f3f003f3f0000000000000000373f003b3f3f54360000433f000000000000403700003b3f543f3f003f003f3f000000003621003f003b3f3f4320003f43003f4000003f3600370000003f43403f003f403f00403d3f3f0040373f003b3f403d00003f3f3f3f003d3f00363f373f00003f3f00000000403f3f40003f3f0040353f00283f4000240000433b3f403d3f3f3640373f00383f7b3f09001926193f19163f00363f11190000263f293f003f3f3f3f403d3f3f3640373f003b3f7f1237003f3b3f3f3e3d373a36363739003b3f76003f003f423f3f403d3f3f3640373f003b007f543f003d3d3f3f3d3d3f3f363d373f003b007d393f00000000000000000000000000003b343f003f000000000000000000000000000027003f5400003f000000000000000000003f00002bce343f00004300000000000000003700003b2543483f0000433f000000000000403700003b3f48383f000c003f3f0000000036000039003b0c3f0e3f000b43003f4000003f3600370000371f43353f003f403f00403d3f3f0040372f003b3f4004000003040003000104000000000300000404000000003f3f3f3f3d3f3f363f373f003b3f3f2d360000433f3f403d3f3f3640373f002b176e2d0900181b3f18193d3f12363f27240027263f2a27003f262f3f003d3f3f27403727002a276727370037273010000d00100727372a00272037002f00352b363f303a2f26352b363f003a0066543f00363d302a363d302a363d302a003b00673c1f00000000000000000000000000003b3f891f00003f000000000000000000003f00001a3f433f003f430000000000000000373f003b2e434c000000173f000000000000400000001c3f4c4d3f001a1d003f4000003f3600231a003b3f4d142600261c26002626002600002626002619264e15003f3f3f3f003d3f00364021380000384e0a00000a383f3f403d3f3f3640373500313540160800001b0f2f2f2f2f2f2f19001500141f2f0009003f0c3f3f403d3f3f36400034000000400e0c003700000137282b3700373735000e0c370c37003f3b153f141b0c10360a3730003b154c0014002c10373f1f3b140c2c10373f003b004c363600363600003636000036360000003600360d000000000000000000000000000000332533000900000000000000000000000000000000090b00003f000000000000000000003f0000003f083f003f2b0000000000000000373f001f003f543f0000433f000000000000403700003b3f800b09000b000b0b00000000000b0000000b0b0b473f003f34003f4000003f36000b3f00151347363f003f252c00403d3f220022193f003423403b26003f29183f003d3f003626373f0004163f00000003403d3f403d3f3f3640353f00393d40363d000024213d3d3d3d3d3606003d00181b3d0000003f003f3f403d3f3f3640003f000000400300003f00083f403d3f3f00403700000300400037003f40093f080000003600373f003b0940003f003f04003f003b3f003604003f003b00403737000037370000373700003737000037003747000000000000000000000000000000003f474b3c00000000000000000000000000003b3f4b1c000033000000000000000000000600003333403f003f003f3f000000003640003f003b004027270027270027270000270000101b001419273f3f002e3f2e003f3d3f3f003b372e00383f3f14000008141414001414001409000a000014140e3100000f313f3f3d3f3f36310e3f00300a3f00000000003333333333333333333300000033000000000007333333333333332b000000003300020002020002000000000200020200020002390400000000000000000000000000003b193b001f00000000000000000000000000001f001f46000034000000000000000000003f00002046060000252500000000000000001425000000250d0000000e2c0000000000002c2c0000262c2c0f1c002a2a2a002a2a2a1c002a0b2a0017002a00000020202013002020000a200b13000b20203600000036363636363636363636000036363600170000043f3f3f3d3f3f363f2831003b003f000000333333330033333333330000000033330000000000113333333333333322000000003300330033330033003100003300330100330033003300333300330000330000330033000000333333000033330000333300003333000033003309000000000000000000000000000000000909250000000000000000000000000000000000251f00000000000000000000000000100000001f1d0000001d130000000000001d1d0000071c1d11000011001111000000001104001100030011272300151800271600002327002715002327273b3b003b3b3b003b3b3b3b003b373b003b3b3b1d0000001d1d1d1d1d1d1d1d1d1d00001d001d363600002f36363636363636000036000000361d0000001d1d1d1d1d1d001d1d1d000000001d000400040400040000000004000404000400041d1d001d1d00001d1d00001d1d0000001d001d54000000000000000000000000000000003f54000d00000000000000000000000000003b3f3f003f00000000000000000000000000003b003f00160000030000000000000000160700160716191900001919000000000000190000001919192c2c001f22002c2c00002c2c002c2c002c1f2c0000000732323200323200323232320032323200340000343434343434343434003400000034190000001919190019190019191900000019190008000808000800000000080008080008000802020002020000020200000202000000020002001200000000000000000000000000001200120a0a000a0a0000000000000000000a000a0a0a02020000020200000000000000020000020202001b00001b1b1b001b1b001b1b1b1b001b001b000000000305050505050505050505000505051d1d000000001d1d1d1d1d1d00001d001d1d1d000000020202020002020202020000000002021c000000000000000000000000000000001c1c001b000000000000000000000000000003001b090000090000000000000000000000000009091e0000001e1e0000000000001e1e00001e1e1e0e0e000e000e0000000000000e0000000b0e0e0e0e000e0e00000000000000000e0e00000e0e02020002020200020202020002020200020202003600000036363636363636360036003600361b000000001b1b001b1b001b1b1b1b00001b1b001b001b1b001b000000001b001b1b0000001b1b1b001b1b00001b1b00001b1b0000001b001b110000000000000000000000000000000011110b0b00000b00000000000000000b0b000b0b0b1d1d001d1d1d001d1d1d1d001d1d1d001d1d1d191900191919190019190019191919000000191b1b00001b001b1b1b1b1b1b00001b00001b1b19190019191900191919190019191900191919110000111111110011110011111111000011110200000202020202020202020202000002000200000000000000000000000000000000003f3f19000019191919001919001919191900001919000000000202020202020202020202000202021b1b00001b1b1b1b1b1b1b1b00001b0000001b00000000000000000000000000000000000000
  weights := 0x54003f0000003f0043003f003f0040003d003f003f003600400037003f0000003b003f
  losses := 0x0
  rows := 0xd8008100800068004d004100340034001e001a0003001c000000000000000000000000
  cols := 0xd8008100800068004d004100340034001e001a0003001c000000000000000000000000
  lefts := 0x2ca0400039404da04ee0568073e055c0fd0
  rights := 0x142019c013e01a600ea00dc01a600100000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_2_0 : Receipt 18 T18_2_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_3_0 : Table where
  a := 3
  tag := 0
  many := true
  shift := 480
  width := 8
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xa9a8a700a6a5a4a3a2a1a09f9e9d00049c9b9a999897969594939291908f7e8e008d8c8b8a898887868584838281807f7e7d007c7b7a79787776757400737271706f6e6d00046c6b6a69680067666564636261605f5e00045d5c5b5a595857565554535251504f4e00004d4c4b00004a494847004638450000440004434241403f3e3d3c3b3a393837363534003300323100302f2e2d002c2b2a00290028000427260025240023002221201f0000001e0000001d1c1b1a0000000019181700000000000016151400131211000000100f0000000e00000000000d0c000000000000000000000000000000000000000b0a090008000000000000000000000000000000070605000000000000040000000000000000030201000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x4c400008f802810d004fdf6009f3a400000000278c5004ed66009d28400009b8000135004d06a00004c0012f8f0025d0c004b5f400963a0012b6b00254c4000025200942800136938024c7c000024a0000490000090800011d0047216008dbe4011a7380232d59c46186008bac401164f8022a8d00450f600004480000888000110000021e000042801097c00210e60041da8008330801055800001220040d1800811e800008000000fd004e5ee007b394000099801e8c10044de6007927400f145801fef0003bcce00003b400007600000e40048dc6007130000e157001c09c0037d14006f1e000dd3300000dc00001b60000368000068c05a0bf0033d5a0077338000075801987700001960000328000063801fcbe002f558005e26800005d80174760000172005c14800005b80000b6000016a00002ac00006c80000a90000150000029c00002880000a50000146000026000004b8000096000012a000014000001f000002c000010a00002100000418000091000007a00000ac0000390000071000009c00000f0000015000006d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x4343000000000000000000000000000000003d003d00000000000000000000000000000040000040000000000000000000000000003d000000003d0000000000000000000000003d00000000003d00000000000000000000003d0000000000003d000000000000000000003d000000000000003d0000000000000000003d00000000000000003d00000000000000003d0000000000000000003d000000000000003d000000000000000000003d4d00000000003d00000000000000000000008a004c0000003d0000000000000000000000008a00003d003d000000000000000000000000007b4d4c00000000000000000000000000003d434d3b0d3d00000000000000000000000040300140004c3d000000000000000000000000403d00b339003d003600000000000000003d0040000076482d00003d3d0000000000003d3d0000370883001e3d003d3d3d000000003d3d3d004000054010083d00003d3d3d00003d3d3d0000400043684d4c3d003d003d3d3d3d3d3d003d00403d43993c393d003d3d003d3d3d3d003d3d0040191e6d000003003d3d3d003d3d3d3d3d3d00403d4040414c00003d3d3d3d3d3d3d3d3d3d0040313c8a3d173d00003d3d3d3d3d3d3d3d3d003d3d3d7b3d3d3d003d3d3d3a3d3d3d3d3d3d00403d3d7b003d380038383732383d3838393d00323800703d4c3d003d3d3d3d3d3d3d3d3d3d00373d437b41000000000000000000000000000000004141113f00000000000000000000000000000c41414d4c3d000000000000000000000000403d434d004c3d000000000000000000000000001600923d0033003d00000000000000003d0030003d3d341600003d3d0000000000003d3d00000a0581343d3d003d3d3d000000003d3d3d0027242a3d433c3d00003d3d3d00003d3d3d0000302d43433d3d37003d003d3d3d3d3d3d003d003a393d3d191925003d3d003d3d3d3d003d3d004009325d002225003d3d3d3d3d3d3d3d3d3d001b18323d1b2700003d3d3d3d3d3d3d3d3d3d000e27156400000000003d2c2c3d3d3d3d3d3d000010103d3d3d3d003d3d3d3d3d3d3d3d3d3d00373d3d7b003d3d003d3d3d3d3d3d3d3d3d3d003d3d007b3d003d003d3d3d3d3d3d3d3d3d3d003d003d7b344c3d003d3d3d3d3d3d3d3d3d3d00403d3a7b4d00000000000000000000000000000000004d2b000000000000000000000000000000002b2b4d00000000000000000000000000004026434d004c3d000000000000000000000000403d00c84d0009003d000000000000000000000000434d431600003d3d0000000000003d3d00003c43433d3d3d003d3d3d000000003d3d3d0026233d3d2e002300003d3d3d0000093d3d0000002543434d1707003d003d3d3d3d3d3d003d000a22434d002515003d3d3d3d3d3d3d3d3d3d0018273d3d4d2800003d223d3d3d3d3d3d183d0040234365030f250000251a323d3d3c301a25001a250d3f26263d0026261a3d3d3d263d3d3d002626266400262600263600000f250f0036360011260036360026001720263d362c260f1720003d002c4d264c3d0026263d3d26263d3d262600203d4364144c00000000000000000000000000003d434c0f120a0000000000000000000000000f120512004c33000000000000000000000000403d004c210021002100000000000000002100210021213d3d00003d3d0000000000003d0700003d1c3d1f3d2b00003d3d3d00003d3d3d00003d3d2b3d101010001000101000000000000000101010102b3d32001b3d003d3d3d2d003d2a001e12003d003d00003d3d3d3d3d3d3d3d3d2e00003d343d2526000016002d2d2d182d2d0606002d162d2d02020200003d3d3d3d3d3d3d3d3d00020202400b0b00000b000b080000000b000b00020b0b0b003d0b003d3d0b0b3d3d0b0b3d3d000b3d00483d003d000b3d0b3d3d0b3d080b3d0040000b4800353500003535000035350000350000353535041f0000000000000000000000000000053a3a18363d0000000000000000000000003d323d3d00363d000000000000000000000000400100400f003d0000000000000000000036003d00273d4d4c00003d3d0000000000003d3d00003d438705050500050505000000000504000005000505153d3d0000283d3d00003d3d0500003d0f283d283d3d0037003d3d3d3d3d020018003d2c3d3d1c303d002039003d3d3d3d002001003d200d3d003d09003d3d3d3d3d3d3d3d3333000033393d212b0000211c3d3d3d3d3d3d1c11003b1c213d00000000003d3d3d3d3d3d3d3d37000000003d06063d0006063d033d3d063d3d3d0040060643003d06003d3d06063d3d06063d3d00063d004306003d003d3d063d06063d033d3d0040000643353500000035350000213514002100353500354d2e00000000000000000000000000003d3e6c190f0000000000000000000000000019191919000f00000000000000000000000000191900193c4c3d003d3d3d000000003d3d3d00403d2c640b0b000000000b0b000000000b000000000b0b3d3d2c003c002a3d3d3d3d2a003d00003d303d3d3d3d00323d00343d3d3d003d32003d00003d3d3d00000f003d3d3d3d3d3d000000302d333d00000000000032323232323232320000000032003232000032320000323200003200323200323c4400000000000000000000000000003d004409100000000000000000000000000010100010004c1a0000000000000000000000004018004c2d0011003d00000000000000003d000200173d380f00003815000000000000383800002d1b3818181800181818000000000d18180018181818161616000016160000001616160000021616162e3b28003b0028283b3b3b28003b000b323b3b1d1d10001d1d001d1d1d1100111d001900001d0035350035353535353535352a3500000035353d3d0000000a3d3d3d3d2d3d000000303d333d00000000003232323232323232320000000032000018000018180018180018180000180000180032320032320000003200003232000032003232003200003200323200140000320032000032323200000032320000323200003200003232324300000000000000000000000000000000434306060600000000000000000000000006030606003535000000000000000000000000351b0035240f0000062400000000000024240000100524000f1100001313000000001313000013001313001115000015151500000115150000150a00153d3d3d003d003d3d3d3d3d3d003d003d3d3d3d00222200222222222222222222220000001e223a0000003a3a3a3a3a3a3a3a003a003a00003a00000000001e1e1e1e1e1e1e1e1e000000001e001e00001e1e00001e1e00001e1e00001e001e001e1e00001e1e00001e1e00001e001e1e001e111300000000000000000000000000002424243333170000000000000000000000000033103322000a002200000000000000001200220022221c1c00001c030000000000001c1c00001c1c1c282b2b0000202b2000002b2b2b0000260b2b2b00002d00192d002d2d2d2d002d2d002d2d2d2d001a1a001a1a1a1a1a1a1a1a1a1a0000001a1a00000000000032323232323232320032323232000000000016161616161616161600000000160003030000030300000303000003000303000325251800000000000000000000000025251025002727000000000000000000000000271500270e000e000000000000000000000e000e000e0e09050000000000000000000009090000090909000006000606060606060606060600060006061e1e00001e001e1e1e1e1e1e0000001e001e1e000000000003030300030303030000000000030b0000000000000000000000000000000b060b31253100000000000000000000000031162e3100191900000000000000000000000000190019132100001c21000000000000212100002121210f000f000f0f0000000000000f0f000f0f0f0f0f0f0000000f000000000f000f00000f000f0f0000000000363636363636363636003636003600000000001b1b1b1b1b1b1b1b1a000000001b1b1b0000001b1b00001b1b00001b00001b1b1b0800080008000000000000000000000800080806060000060000000000000000060000060606191919000019191900001919190000191919191e1e1e001e001e1e1e1e1e1e001e001e1e1e1e16161600161600001616160016160016000016000000001b001b1b1b1b1b1b1b1b001b001b1b16001600161600161616160016160016001616000000000303030303030303030300030303031b00000000001b1b1b1b1b1b001b001b1b1b1b4d00000000000000000000000000000000434d16161600161600161616160016160016000016000300000302030303030303030300000303031b1b000000001b1b1b1b1b1b0000001b1b1b1b00000000000000000000000000000000000000
  weights := 0x4d004c003d0000003d003d003d003d003d003d003d003d003d003d00000040003d0043
  losses := 0x0
  rows := 0xd8007c007c00650049004400330033001f00170004001c000000000000000000000000
  cols := 0xd8007c007c00650049004400330033001f00170004001c000000000000000000000000
  lefts := 0x3c8044a03a0050e042804d2071c05fe0fe0
  rights := 0x15401e0013801a8019c01e000b000800000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_3_0 : Receipt 18 T18_3_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_4_0 : Table where
  a := 4
  tag := 0
  many := true
  shift := 388
  width := 8
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xa6a5a4a300a2a1a09f9e9d9c9b00019a999897969594939291908f8e8d8c8b004b8a898887868584838281807f7e7d7c7b00017a79787776757473007271706f6e6d6c006b6a69686766006564636261605f5e5d5c00015b5a595857565554535251504f4e4d4c004b4a494800004700464500443643000042000141403f3e3d3c3b3a3938373635343332000031302f002e2d2c2b002a212900001e280001002700262500240023222120001f1e1d0000001c1b1a1900181716150014000013000000121110000f000e0000000d0c00000b0a00090000000000000000000000000000000000000800000000000005070006000000000000000000000000000005040302000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x4c400008f800010d004fdf6009f3a4013d6b80278c50000000009d2840137358000135004d06a00004c0012f8f0025d0c004b5f400963a0012b6b00254c4004a56400004a00136938024c7c000024a0092160000090800011d0047216008dbe4011a7380232d59c46186008bac401164f8022a8d00450f600004480000888000110000021e000042801097c00210e60041da8008330801055800001220040d1800811e800008000000fd004e5ee007b394000099801e8c10044de6007927400f145801fef000001de00003b400007600000e40048dc6007130000e157001c09c0037d14006f1e000006e80000dc00001b6000036800006880202bf0033d5a007733800007580000cc00001960000328000063801fcbe002f558005e26800bb440017476000017200002e000005b80000b6000016a00002ac00006c80152870000150000029c000028800003f000014600002600097430000096000012a000014000931f0000092000010a00002900000418000091000007a00002000000390000071000009c00000f0000037000006d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x4141000000000000000000000000000000004300430000000000000000000000000000003c00003c00000000000000000000000000003e0000003e0000000000000000000000003e00000000003e00000000000000000000003c0000000000003c000000000000000000003e000000000000003e0000000000000000003e00000000000000003e3a000000000000003c00000000000000000077004300000000003e0000000000000000000081000057000000400000000000000000000000980000003c0039000000000000000000000000763a4300000000000000000000000000004341433a00570000000000000000000000003c1033573a43433c000000000000000000003e3c193e430043573c000000000000000000003e3c1d00952800573c00390000000000003e003e3c0041890009003c003940000000003c3e003e000841823a00570000393e3e00003e3c3e0000000041793a204d3c0039403e3c3e3e3c3e003e3c171f4d3a43573c0000403e3c3e3e3c00003e3c4341ae000000000024002400242400240024242424243400573c0039403e3c3e3e3c3e003e3c4338983a4350000039403e3c3e3e3c3e003e3c43418e003e4c3c0039403e3c3e3e3c3e003e3c43008a35003e3800342900292f3e323e003e380034673a41573c00393e3d3c3e3c3c3d003e3c3c007a3743573c0039403e3c3e3e3c3e003e3c43418e00430000000000000000000000000000330e433a43430000000000000000000000003c4341433a431d3c000000000000000000003e3c324043003e3e3c000000000000000000003e2a3e003e1f00373c00390000000000003e003e36003c741533003c00393c000000003c3c003c001e1c3c3a1c3d000039403e0000003c3e0000151c4141222d403c0039403e3c3e3e3c3e003e25342a402f00143c0000403e3c3e3e3c00003e0f001755172035360039003e3c3e3e003e003e35201e552500383c0039403e3c3e3e3c3e003e2e432c770001070000391816193e3e3c36003e0425243e003b2c3c0039403e363e3e3c3e00393b4300793a003e3c00393b003b3c3e3c3e003e3c003c793a40573c00393e3c3c3e3b3c3c003e3c3c00792143573600393e3c3b3c3e3c3b00363c433c79000000000000000000000000000000002a03a600003a000000000000000000000000001001913a43573c000000000000000000003e3c4341b600274d0b00000000000000000000000b01004d1a00140200390000000000003e0000060041411306001c003940000000003c3e000100430d43114345000039403e00003e3c3e0000113026451b3e1b0100393e3e3c3e3e3c3e0002001c3d3e1e2a3c250039003e3c3e3e003e002d210f264c0c002f0f0039403e3c3e3e3c3300103115064000021300001c233e3c3e3e3b2a003e211a003e001c1c1e0039403e173e3e3c3e001a1c43005b19001e1e001e0000000001001e001e1e001e1e3a21452a00262d1e3b21152a0c00323c3b00480343571700393e211c393e211c00173c431e5b380000000000000000000000000000000000383a000000000000000000000000000000254141120512000000000000000000000000120512123a1b0a31000000000000000000003e30414141003d3d3c000000000000000000003d3c3d003d3a003e2700390000000000003e003e0e003e3e3a402a000039403e00003e3c3e000038354040272727270000272723000000070000271e1d27241a2e3c00003e3e3c3e3e3c000014131a243e162c3e260039003e3c3e3e003e00271100183e1c001c1e00193c3c3c3c3c3c1f001f1e3c233c0a0b0a000039403e3c3e3e3c3e003e0f080a480038000000382f2d000038383800000a3800383a003e3c00390a000a0b3e0f3e003e3c0039483a0f483c00393e0b3c0f0a3c0b003e3c3c0048003a3a0000003a3a00003a19000000003a3a3a114300000000000000000000000000004300431b4320000000000000000000000000064305431f43433a000000000000000000003e364300430043191500000000000000000000002e4300433a00573c00390000000000003e003e3c00417c040400040004040000000004000000000404040c3e3800000b3e3e00003e3c1000000f3e3d3e2d3e3e3c001a3e3e3c3e3e3c1f002d223e2d3e1900373c00003c3c3c3c3c3c00001d06233c3c0c3c3c2e0039003c3c3c3c0031003000000d3c3a00122c0028403e3c3e3e3c06002d144017400001000000393e3e3c3e3e3c3e003e0400003e003e000100393e3e00003e3c3e0000003e003e3a003e3c0039000000013e043e003e3c00393e3a043e3c00393e013c04003c01003e3c3c003e003e3e0000013e3c00013e3c000000003e3e3e3a000000000000000000000000000000003a3a3a3a00000000000000000000000000003a003a250f2500000000000000000000000025252525263c3c20000000000000000000003c3c00333c0140003c003940000000003c3e003e004040403a4040300032403e3c3e3e3031002d01403a40050010100000101010100604000010100b10100000003c00393e3e3c3e3e3c3e003e013e043e002d0000002d2d2d00002d2d2d0000002d002d002d2d0000002d2d00002d2d000000002d2d2d0043000000000000000000000000000043004300271a000000000000000000000000272700272800123c000000000000000000003e2b121b3e00032d350000000000000000000035040d00352d001f2d002d0000000000002d002d2d00042d1c1c001c001c1c0000000001130000001c1c1c001212000012121200001212120000000712123a3c3c3c002f302e3c3c2e2c2e003c30333a3c3a033c3c0000302e3c3c2e2c00003c3302383c0000303000300030303030003000303000003036003c3c00353c3a3c3c3c3c060000003c063c00000000002d2d2d2d2d2d2d2d002d0000002d002d0000002d2d2d2d002d2d2d00000000002d2d002d2d002d000000002d002d002d2d002d2d2d002d2d002d2d002d00002d00002d2d2d002d002d2d00002d2d00002d2d00000000002d2d2d002300000000000000000000000000002b2261171517000000000000000000000000170f17171e053c3b000000000000000000003c3c27043c0d001900001f0000000000001f00101a00141f0003000c000600000000000c0c000c0003070c00060c0000090f0f00000f0f0f00000c0f070f3a3e3e3c00393e3e3c3e3e3c3e003e3c3e3e3e1000001000100010101010001000001010001000000000001f1f1f1f1f1f1f1f001f0000001f001f1f00001f1f00001f1f00000000001f1f1f0a43430000000000000000000000002d432a430029290000000000000000000000292929002920002000002000000000000020002020000520000f0f00000f0f0f00000f0f0f0000090f090f003e3e3c00003e3e3c3e3e3c00003e3c3e003e1e00001e001e001e1e1e1e001e00001e1e001e0000310000313131313131313100003131003100000000001f1f1f1f1f1f1f1f001a0000001f0a000a0a000a000000000a000a000a0a000a0a1f001f1f001f1f001f00001f00001f1f1f001f000c0c00000c0c00000c0c00000000000c0c0c222222000000000000000000000000072222221b181b1700000000000000000000101b1b1b1b001616160000000000000000000016161600160d000d0d00000000000000000d000d0d000d0d090909000008090900000909090000090909091b1b1b1b001b1b1b1b1b1b1b1b001b1b1b1b1b000d0d0d00000d0d0d0d0d0d00000d0d0d000d1818000000180018181818001800000018181800000000000c0c0c0c0c0c0c0c000c0000000c0c000c0c000c0c000c00000c00000c0c0c000c060900000000000000000000000000000009091415150000000000000000000000000e0015152d2d282d000000000000000000002d0b2d2d2d000010100010000000000000100010100010100303030000030303000001000300000303030300002525000025252525252525000000252525000000000012121212121212120012000000121200121200121200120000120000121212001200121200000012120000121200000012120012120000000000000000000000000000000012120404000000000000000000000000000000040400001f1f00001f1f1f1f1f1f00001f1f1f1f1f000000000012121212121212120012121200121f1f1f1f001f1f1f1f1f1f1f1f001f1f1f1f1f001414140000141414141414000014141400140c0c000c000c000c0c0c0c000c0000000c000c120000120012121212121212000012001200123a00000000000000000000000000000000414100000000000000000000000000000000000000
  weights := 0x3a00430057003c000000390040003e003c003e003e003c003e0000003e003c00430041
  losses := 0x0
  rows := 0xdb008f007a005c0049003f002e002e00200020000d0013000000000000000000000000
  cols := 0xdb008f007a005c0049003f002e002e00200020000d0013000000000000000000000000
  lefts := 0x3dc054e024804ca051e03ac05a205500fdc
  rights := 0x1840172013401640184013c00a6000000c0

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_4_0 : Receipt 18 T18_4_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_5_0 : Table where
  a := 5
  tag := 0
  many := true
  shift := 360
  width := 8
  arity := 4
  slotBits := 9
  indexBits := 8
  handles := 0xabaaa9a8a700a6a5a4a3a2a10004a09f9e9d9c9b9a9998979695949392910004908f8e8d8c8b8a8988878685848382810004807f7e7d7c7b7a7978777675747372710004706f6e006d006c6b6a69686766656463006261605f5e5d005c5b5a59585756555453003752515000004f4e4d4c4b4a49480047460004454443424100403f3e3d3c003b3a393800370036353433323130002f2e002d002c2b00042a2900282700260025242300002221200000001f1e1d1c001b00001a00000000190000181716150014000000000013000000000000001200001100000007100f0e000000000000000d000c000000000b0a0009000000000000080000000000000007060501000000000000040000000000000000000003000000000000000000000000000002000001000000000000000000000000000000000000000000000000
  slots := 0x13100000011f00000010d0000000fb000027ce9000027ad70000278c50000276b30000274a1000000137000026a47000026835000000130000025f1e000025d0c000025afa0000258e80000256d60000254c40000001290000250a0000026d27000024c7c000024a6a00002485800000012100000011d00002390b0000236f90000234e70000232d59c461867d000022eb1000022c9f000022a8d00002287b00000011200000011100000011000000010f00000010a0000212f80000210e6000020ed4000020cc2000020ab000002450400002068c00002047a0000200560000000fd00000000000001ece500000013300001e8c10044de6af00001e49d00001e28b00001fef000001de670000000ed0000000ec0000000e400000012300001c4c000001c2ae00001c09c00001be8a00001bc780000000dd0000000dc0000000db0000000da0000000d10000202d0000019ead00001dcce00001d6cd0000000cc0000000cb0000000ca0000000c700001fcbe000017aac00001789a0000176880000000ba0000000c80000000b80000000b70000000b60000000b50000000ab0000000d90000000a90000000a8000000063000014c5100000003f00001461b00000009800000009700000009600000006200000005000001263e0000000920000000850000000a400000006100000009100000003d00000008000000007200000006000000004e00000003c00000002a000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x4444000000000000000000000000000000004300430000000000000000000000000000004500004500000000000000000000000000003d0000003d0000000000000000000000000041000000004100000000000000000000003d0000000000003d450000000000000000003d00000000000000820039000000000000003d00000000000000007600004500000000003d00000000000000000082000000440000003d0000000000000000000082000000003b003d000000000000000000000078453900000000000000000000000000004344450010450000000000000000000000004520004545344544000000000000000000003d45433245000e45443b0000000000000000413d45001d45002f45443b0000000000000000413d45000081000045443b003d000000003d00413d45000071452400443b003d3d00003d2300413d002e44a2453945003b003d3d343d3d3d004100454344a61c39454400003d3d3d3d3d3d00003d45411e7f00000023230023232300232300232323230023002a45443b003d3d3d3d3d3d00413d4543368a003900443b003d3d3d3d3d3d00413d45430087450045443b003d3d253d3d3d00413d45003d82453900443b0025292d262f3d00413d003b2d6a311a38373b00303c303d3c30002f3638003d6c443945443b003d3d3d3d3d3d00413d45434489452800000000000000000000000000002344454339430000000000000000000000004343434345003244000000000000000000003d451a054539393939390000000000000000393939393839002e45443b0000000000000000413d450000723300444416003d000000003d00413d270044442738003d3b003d3d00003d00003d3d00233d3d3d313d003b003d3d3d3d3d3d003d003d3b3b3d332d3a4400003d3d3d3d3d3d00003d313630851e163e3e3b003d3d3d3d3d3d00413d451d1d5c00393a443b003d3d3d3d3d3d00413d3a43387f000a00191e003d33333d333300241e3200003d45003d3d3b003d3d31363d3d00413d3d00447a393900443b003d3639323b3d00413d003b39773f393d443b003d3d3d3d3d3d003d3d3d003d7a3539454135003d3d3d3d3d3d0035374543357a0004000000000000000000000000000000119f00391300000000000000000000000000283e9045394544000000000000000000003d454344b63e003a003b000000000000000041001f004141000006413b00000000000000004100030000412a0016053b003d000000003d00410045004445333900003b003d3d00003d3d004106001743431c000a003b003d3d3d3d3d3d003d000a083d3d00060c0c00000c000c00000c0000060c0c060c2e2527273b003d3d3d3d3d3d00411f2725264d0000221727003d3d3d3d3d3d003d1a2615163d001b00261d001f1f3d3d1f2100161f3d1d003d2b0003033b003d3d15173d3d00410303002a41342a00342c00000a00000817002a34002c1d341f39403f360015381f3d3d1d00183d38003d551539452115001d3d3d1d1d3d0015174543155b452a000000000000000000000000000043268f0b000b0000000000000000000000000b0a0b0b06390a44000000000000000000003d25430244001f2d43010000000000000000353d324300430922003a00003d3d00003d3d001404003d193d0a0a0a000a00000a0a000a0a000a00000a0a0a180c1d1800003d3d3d3d3d3d000010180e0c3d261618261d003d3d3d3d3d3d0022162725163d000f260f0f0026262626262600160016172626000000392f003d3d3d3d3d3d00030d3d00003d3d0000003b003d2f00003d3d003d000e003d3d0e3900443b003d110e06103d00393d003b0e4b103945443b00053d103d3d05000e3d45003d4b00000f0f0000000e0e00000e0000000f0f000f4500000000000000000000000000000000004545090000000000000000000000000000434445450a000000000000000000000000000043444545393f03000000000000000000003d42434445451a17013900000000000000000c0013004445003945443b0000000000000000413d4543007a3d2800370d003d3d00003d3d00130f003d3d3d3d263d001e003d3d3d3d3d3d0023003d3d3d3d3d003d3d00003d3d3d3d3d3d00003426003d3d3d080a343b003d3d3d3d3d3d0030003533083d00290f0709003d3d3d3d3d3d00132d35333d3d000000003b003d3d3d3d3d3d003d013d00003d000000003b003d3d3d003d3d003d0000003d3d3d39003d3b0000000000013d003d3d003b003d01393d3d3b00003d013d3d0000003d3d003d3d00003b3b0000003b3b00003b0000003b3b003b45390000000000000000000000000000434345111e010000000000000000000000001e1e001e1b392e3f000000000000000000003d00430043450045443b003d000000003d00413d45002d451d00001d1d001d1d00001d1b00031d001d1d1d3c3937002d003d3d3d3d3d2f003d00373d3d3d00070e000000000e0e0e000000000e0e0e060e26002e2a2e002e2e2e2e2e2e0000002d00002e00393d0000003d3d3d3d3d3d0003003d3d223d0000002d2d002d2d2d2d2d2d0000002d00002d000000002d002d2d2d002d2d002d0000002d2d002d2d2d2d00002d002d2d0000002d2d002d2d001e2d0f0000002d2d00002d0000002d2d002d0015000000000000000000000000000015001510002000000000000000000000000020200620110045440000000000000000000036452c00453b163b0a3b00000000000000002c383b062a3b00102d0c2d00000000000000002d2d2d06002d050000050500050500000005000500000505052a393d003b002f3d3d3d312f003d003d39363d36083d3d00002e3d3d3d2e2e00002c3d00353d00393b003b003b3b3b3b3b3a003b3a00003b3b0039003d3b003d3d3d3d3d3d00033d00013d3d2d0000002d002d2d002d2d2d002d000000002d002d002d2d002d000000002d002d2d002d002d002d2d2d2d00002d002d2a0000002d2d002d2d002d2d000000002d2d00002d0000002d2d002d440000000000000000000000000000000044440808080000000000000000000000000808080828393b3b000000000000000000003b3b3b063b121212121200000000000000001212121212120012081d1d00000000000000001d1d0806001d09000d0d0d0000000000000d00030d0d00060d0d00000d00000d0000000c0d00030d000a0d0d3a393a003a003a3a3a3a3a3a003a0025343a3a2d00002d2d00002d2d2d2d2d002d002d2d002d002d2d2d00002d2d2d2d2d2d000000002d2d2d0f0000000f000f0f00000f0f000f0000000f0f00171d1d1d00001d001d1d0000001d1d001d1d0001010000000000010100000000000101000129000000000000000000000000000000012529110b0b000000000000000000000000130c13132c2c282c2c00000000000000002c2c2c2c262c001e08071e00000000000000001e081e1e001e0e0e00070e000e0000000e0e000e0e000e0e0e3d393d3d00003d3d3d3d3d3d00003d3d00033d2e002e2e2e002e2e2e2e2e2e002e002e00002e002e002e2e002e2e2e2e2e2e00002e00002e2e00110011110011000000001100111100110011001e1e1e1e00001e00191e0000041e1e00191e001010000000001010000010000000101000102622060000000000000000000000000026262604131d1d000000000000000000001d1d1d1d1d1e1e1e1e1e00000000000000001e1e1e1e1e1e001010100000000000000000001010101000100200000200000101000001020002020002020200000000200020202020202000202020202020001010101000001000101000000010100010100d00000000000000000000000000000000000d0e0e0000000000000000000000000000000d0e0b000b0000000000000000000000000b000b0b2d2d232d00000000000000000000221f2d2d2d000f0f0f0f00000000000000000f0f0f0f000f00001f001f001f1f1f1f1f1f001f001f001f1f010000000000000000000000000000000001010b050b0b0b00000000000000000b0b080b0b0b1e1e1e1e00001e1e1e1e1e1e00001e1e00001e10001010100010101010101000100010000010000f0f0f0f000f0f0f0f0f0f00000000000f0f000600000000000000000000000000000606061a1a1a1a000000000000000000001a1a1a1a1a0e0e0e000e000e0e0e0e0e0e000e000e0e0e0e1e001e1e00001e1e1e1e1e1e00001e1e001e1e000f0f0000000f0f0f0f0f0f0000000f0f0f0f090000000000000000000000000000000009091d1d1d001d001d1d1d1d1d1d001d001d1d1d1d00000c0c00000c0c0c0c0c0c00000c0c0c0c0c1000001010001010101010100010001010001045000000000000000000000000000000004445000000000f000f0f0f0f0f0f000f0f0f000f0f1b1b1b001b001b1b1b1b1b1b001b001b1b1b1b00000f000f000f0f0f0f0f0f000f000f000f0f00000000000000000000000000000000000000
  weights := 0x45003900450044003b0000003d003d003d003d003d003d00000041003d004500430044
  losses := 0x0
  rows := 0xc8008a007b005c004c003e002e002e001e001f00110010000000000000000000000000
  cols := 0xc8008a007b005c004c003e002e002e001e001f00110010000000000000000000000000
  lefts := 0x39804260302069c02fa0416072606120fe8
  rights := 0x12e0168011e016800cc0062009800120000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_5_0 : Receipt 18 T18_5_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_6_1 : Table where
  a := 6
  tag := 1
  many := true
  shift := 724
  width := 9
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xafaeadacabaa00a9a8a7a60002a5a4a3a2a1a09f9e9d9c9b9a99989796009594939291908f8e8d8c8b8a8988878685000284838281807f7e7d7c7b7a797877767500747300727170006f6e6d6c6b6a6968676600026564636261605f5e5d5c5b5a595857560000025554000053525150004f4e4d4c4b4a00004900484746450044434241403f3e3d3c00003b003a3938373635340033003231003000002f2e002d2c002b002a0029000028272600000025242322002100201f1e00001d1c0000001b1a190018171615140013120011100f00000e00000d0c00000b040a00000000000000000908000706000005040003000000000000020000000000000000000000000000000000020000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x4c400008f800010d00001f600003a400009e800013c000027600004e80000000026a47004d06a00004c0012f8f0025d0c004b5f400963a0012b6b00254c4004a56400942800136938024c7c00494d40092160000090800011d0047216000046c011a7380232d5004e230000045c01164f8022a8d00450f6008915c0000888000110000021e000042801097c00210e60041da8008330801055800245040040d1800811e800008000000fd004e5ee007b394000099801e8c189bcd5e007927400f145801fef0003bcce00003b400007600000e40048dc6007130000e157001c09c0037d14006f1e000dd33001b85400001b60000368000068c05a0bf0033d5aee6715400007580198770000196000032800006380000fe002f558005e26800bb440017476003217200002e000005b80000b6000016a00002ac00d95500000c9002a0ea000018c00a62880000a5000014600002600000430012c7400000c40000140000049801242c000010a00002100000308000091000010200002000000390000071000009c00001bc000037000006d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x1f0f80000000000000000000000000000000000008800220000000000000000000000000000000000204000040800000000000000000000000000000008a00000008a000000000000000000000000000001d0000000000e87c00000000000000000000000007c000000000003e400004500000000000000003a00000000000000007f00000004a800000000000fa000000000000000001130000000004500000003e80000000000000000000210000000000003e800e800000000000000000000003c8f87400000000000000000000000000000001107c4408c008a00000000000000000000000000040800008a3c8011495000000000000000000000011481171f12a0000229148a0000000000000000003a229020013a28000645255147d00000000000000f8744520400004a800e88a4aa283000000000000000bce88a40a200095000011495451f4007400000e8003e1d11481001f1fa553a0012a8a3e800e87d3e9d0007c3a228008829ca0307445001147d001d0fa7d3a000f87400205102c500000000158005600158ac5600000ac002b158ac002b001d114954500000743e9f4e800001d11481440022c150020914753e800e87d3e9d0007c3a22902003cbfcdc6600001147d001d0fa7d3a000f47445000f46e821f0da83471b0ee0039174cc74001f0da8a3d1b000e0391d110880a84c00000488400003700110810c9f1107c3a2212a8a3e800e87d3e9d0007c3a22902883e44c620000000000000000000000000000000000003118964e80000000000000000000000000000000220f8883e1d11400000000000000000000000000081441f1147c0a12d2a0000000000000000000000228242130a54f87445229140000000000000000007445205107c451f0d6464aa28fa00000000000001f0e88a0a09c00950013d148a451f400000000000003e1d11481310011400001d0e8743a000e800001d000003a1d0e8003a1d0f874001f4fa7d001d0fa7d3a000f8743e800fa7b3e820008a00228fa003a1f4fa74001f0e8004084c10c9218a51467001f400743e9f4e8003e000ce811010d56002a2292a8a00000e87d3e9d000003a229026d00458340000048963f000d8a03f1b000a03602040001a281047000001d4ac003a1f4fa7400154e88a0013098ca3e1d08095441f400493e8f06a003e1d11481440017c7c3a2292a8a3e800e27d3e9d0007c3a22902883e418f87444a48f874001d0fa7d3a000f8743ea05107c8300ce800000000000000000000000000000001640142001807c0000000000000000000000000006f3386e6c7c3a2292a00000000000000000000002290288006243c00301a9140000000000000000007400200d87c451f07c0005a28fa00000000000001f0e80000118a08a0005cc691451f400000000000003e1d1140001001227c000592a8a3e800e800001d0007c3a2281400322546a2a00255147d001d0fa7d3a000f87445000c40f4a8280002001d0d4003a1d0b87400034e800001a4007415168a695001f400743e9f4e8003e001145a310816a000e0452a6b00000e87d3e9d000003a2280e30002701200218b87437001d0fa7d3a0006a4f2191800093e9188c0000120ee003a1f4fa74001f09a8a001188cc41c1449e7d3e9f4002c170b000003e144fa513e800fa7c232292a473e8005e48231d0007c3a141024828310f87421141047400118fa7d23000f84324204f843621e4000000000000000000000000000000000000f2793e1d00000000000000000000000000000000441563a5e3a0a4560000000000000000000000228001c00228f87445229140000000000000000000045205107c450005c0000028fa00000000000001f0004e2108cc07d04000b473441f4007400000e8003e1d02a0c000ad101e178007c3e1f0007c2d1f0f8002b1f0f8003e1f0f85a2539800fa7d001d0fa7d3a000f874000c8a02d3e88478232e800e8003a1d0e874001d000521b9402e740008c7417060000046231188c000008c182f050008c0900004fa0a3e800e87d3e9d0007c001cc0000049f40000000001209000001209000000000048000000049f0e88a4aa28fa001002c260a001f0e88a40a2000950505d1495451f400000c05c62003e060c6810c1f12a743a00000743a00000743a000007400000e874001d0f86d00000000000000000000000000000001107c84000104300000000000000000000000000036180f8fb000d5148a000000000000000000000011481210b1147c22a292a800000000000000000003a0ec7c650e254f87445255147d00000000000000f87445205107c4a8000c06030180c00000000000000000c00030180006000003e203a1d0007400000e8003a000c63500024e8323a000a27c3e800e87d3e9d0007c1510000703e1f4723023000fa7d001d0fa7d3a000f830001f488393e8583e0034000e8003a1d0e874001d0005d2a16c1874000605e3817000005d2e974ba00000605c1f16000ba0900004fa7d3e800e87d3e9d0007c000000000049f4000000000e815001d0e8743a000005e3a00000003a1f0e88a45220fa000a8001001001f0e88a40a20008a3e031148a069f400000683000003e0351481069f114743a00000743a000e47400800007400000e874001d04a25000000000000000000000000000000004a25129f0ba2600000000000000000000000000040a18f886001d1148a451f400000000000003e1d11481440011421000844221108000000000000021000842a0010884e874001d0c656001d000003a000647431800e8743a194ba74001a4e8003a1d0e874001d0ba003a0382e7400170000b3880000743a1d0e80000060e86801000e80000000ba002e800ba5d2e974005d00174000000174000000000005d00174ba5d2e800ba002e80000002e954aa5500154aa0000000aa0000154aa00001540055000000e070381c0000000000000038000e000001c0e5d00000ba5d00000005d2e800000000174ba0000174f8000000000000000000000000000000000000003e000e8730000000000000000000000000003b1d830763a1d05e2100000000000000000000000e8743a144e87c3a1a8e8150000000000000000003a09c987c399f00025128944a25000000000000004a25128944a0012948e8003d9acf6003a000007400148c65f001ecf67b001d0fa003e9f400743e9f4e8002d98000603e824fa003a1d0e8003a000e8743a1d00072001d00000001d00074061c80000001d0e8743a000000033804e8003a000005500000aa002a954aa5500000aa550000000550000000000019c00673399cce0033800ce0000000ce673399c006733800000000000006733800ce670019cce003399c006700000000013800ce002000000673399c00003399c00003399c0000000000067338000067138000000000000000000000000000000000000a45247249b4000000000000000000000000000da26369b4884422110000000000000000000000022110882422128004a21834000000000000000000944a2505c004a000004e201389c0000000000000138004e270a0004e2a000a8321e01000000000000002a088a85400008a8f874001f0f87c001d000003a000f8743e000f87c3e00000010000402000080402010000402000080402010000086002180000432190c86000010c0043000008600000000000038000e070381c00070001c00000001c7c3e1f0007c3e00000003e000007c3e000007c001f0f800001f0f800001f0f8000000000003e1f000003e32000000000000000000000000000000000000140c8743a00000000000000000000000000000000743a1d09c4e0b138000000000000000000000027138704e2710c86432183000000000000000000086430190c8643108001821060000000000000000108504221000844200379bc006f37800de6f379bc006f37800de6f001bc00180006030000006030180c00000000c00000000c0dc6e37000dc6e00000006e00000dc6e00000dc00370000046231188c00000000046001188c0000000004617000002e170000000170b80000000005c2e000005c72390000000000000000000000000000000072391c8983226000000000000000000000000000130984c261b8dc6e37000000000000000000000006e371b8dc6e2c160b0582c000000000000000000160b0582c160b0140005028140900000000000000140a05028000a051389c4e001389c00271389c4e001389c0027000004e170b85c00000b8002e170b85c00170000000000b85c001f0000000000007c3e1f0f80000000f87c3e000f82e17000002e17000002e17000002e17000002e000b85c00170b8002e000000000000005c0017000002e17160000000000000000000000000000000000000b0581f0f800000000000000000000000000000001a0f87cae572b80000000000000000000000000015cae572b970b85a2e170000000000000000000b85c25970b85c0006030180c06000000000000000c06000180c000302200088442211000000000000002211088440011088542a000a8542a000a8000015000542a15000542a15000004e001389c00271389c4e001389c00271389c4e0017cbe5f2f800005f2f97cbe0000000000000000be00000bc0000000005e2f178bc0000178bc5e00000bc5e2f178005e2f00000002f000005e2f000005e0017800002f178bc5e0000000002f000bc0000000005e2f17800002f178000000178bc0000000005e2f000005e130980000000000000000000000000000000130184c2e170b85c2e000000000000000000170b85c2e170b830180c06030000000000000000000180c06030180c1f0f8003e1f0f8003e1f0f87c001f0f87c001f0f87c000005c00000b8002e170b85c00170005c2e000b85c1c0e000000000000000000000000000000001c0e070ec763b0000000000000000000000000001d8ec603b0b85c2a170b80000000000000000005c2e0c0b85c2e150a8542a150a80000000000000150a8542a150a8546c36000d86c36000d86c361b0006c361b0006c361b0dc6e37000dc6e001b8dc6e37000dc6e001b8000037000005e0000000002f178bc5e00000bc002f178005e7c0000000000000000000000000000000000003e1f028140a00028140005028140a00028140005000000a0000000000000000000000000000000000000000000
  weights := 0x7c0074008a0095008a007d00000074007d007d00740000007c0074008a00810088007c
  losses := 0x0
  rows := 0x1910114010700c50096008b005e0068003f003800180030000000000000000000000000
  cols := 0x1910114010700c50096008b005e0068003f003800180030000000000000000000000000
  lefts := 0x4620cec0bec0af0073c08f20ae408741e0c
  rights := 0x16c021802d401f602d4017c0080000002ce

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_6_1 : Receipt 18 T18_6_1 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_6_2 : Table where
  a := 6
  tag := 2
  many := true
  shift := 1578
  width := 9
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xb2b1b0afaead00acabaaa9000035a8a7a6a5a4a3a2a1a09f9e9d9c9b9a0000999897969594939291908f8e8d8c8b8a000089888786858483820081807f7e7d7c7b00007a797877767574737271706f6e6d6c6b00006a69686766006564636261605f5e5d5c005b5a595800005756555400535251504f4e00354d004c4b4a49004847464544004342410035403f3e3d3c003b3a000000390038373600353433323130002f002e2d0000002c2b2a00290028272625002400232200000021201f00001e1d1c001b1a1918170016150014001300000000001211000000100f0e00000d0c0b0000000000000a000908070006050000000000000000000004000000000000000000000000000000000000000003020001000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x13d6b80278c5004ed66009d2840000000000135000026800004c0012f8f0025d0c004b5f400963a0012b6b00254c4004a56400942800136938024c7c000024a0000490000090800011d0047216008dbe4011a7380232d5004e230008bac401164f8022a8d00450f600004480000888000110000021e000042801097c00210e60041da80083308010558002449e0040d1800811e800008000000fd9cbdd1e007b39401337a801e8c189bcd5e007927400f145801fef0003bcce00003b400007600000e40000246007130000e157001c09c0037d14006f1e000dd33001b8540036c840000368000068c05a0bf000019e007733800007580198770000196000032800006380000fe002f558005e26800bb4400174760032172000014800005b80000b6000016a00002ac00006c80000c900000ea000029c00002880000a500001460000260009743000007400000c40000140000049801242c000010a00520b4000030800009100001020000200000039000e260000009c00001bc000015000006d00000fe000013400002e800005c00000b600000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x5fafc00000000000000000000000000000000000130004c00000000000000000000000000000000003e800007d0000000000000000000000000000000108000000108000000000000000000000000000003d8000000001ed6e0000000000000000000000000c4000000000008d000007d0000000000000000620000000000000000e000000008400000000000190000000000000000001d000000000091000000067000000000000000000003e4000000000006400188000000000000000000000063a31080000000000000000000000000000000260d0985ba10fa0000000000000000000000000007d4c2c56e41421f5080000000000000000000000210fa9852a956e843ea10ca0000000000000000007b421f530895b8000e7d42240c80000000000000188f6843e800009046800fa84489900000000000000311ed087d002fdcab03e001089132000c4000018800623da1000915c55866003e801226400188ce6431000c47b001f4287067800000031000c40031188c4000018800623118800620010cfa8448800006233990c400001ed087d2c00204b7001f5089132000c4673218800623da10fa005fc896e8400001226400188ce6431000c47b4200130bc902dcfe7a00244c8003119cc85000188f6003ea4400e11c198b05f48990006233990c400310bcce0033a6994a2421f5089132000c4673218800623da10fa985148056000000000000000000000000000000000000572badd0800000000000000000000000000000002617ebf2b05cfa0000000000000000000000000007d46079187d341f4fa00000000000000000000001f4fa5e3e9f400003ea11080000000000000000007b421f4001042000861d2f97cbe000000000000017cbe5f0e934005f00000c86432190000000000000000190c86400190c87d42001088432000c4000018800623da10008442211641f26001226400188ce6431000c47b0001842716e8e80c0042000c8003119cc86200188004e0006c088900124008448800006233990c400001ed08001a0018a37001002821130005e67320bc00260611480001b99d448400001226400188ce6431000c47b4200130bc90adcf67d00244c80031184c84c00188f6003d24400de5ba10fa8434990006233990c4003118508004c2fe42913a19d089132000c4673218800623da10fa743dbe4000000000000000000000000000000000000000e92184d8000000000000000000000000000000003143505ba10fa0000000000000000000000000007d4c2feee7301001080000000000000000000000210001742211020600a11220000000000000000007b420009a9148801087d00244c80000000000000188f600001b4009148800a400489900000000000000311ec001d00245227b038000c7b32000c4000018800623d8180046321ecb46101828006400188c86431000c4000500c3e5a3200000360691400003119cc86200000ce0d03088006722800722a32028001f321903e00048e4005900114c8542b800005932000c4673218800622ba1000542baecc4592a000c462000241c0000000c45900188c400312dcae7d42010c8001b964ae6200188f6590016480bb488dc5484488dc006233964a8001b8f9087d1b8f976760000000000000000000000000000000000000d450741b00000000000000000000000000000000743a1d111027d0000000000000000000000000003ea04768142210fa8400000000000000000000001087d4221108390007c2c910000000000000000003d9580e0f302440032190c86400000000000000006432190c86400190cc00732b034c80000000000000188000039800ac73190c80032190c80032000006400190c80400190c8643406848002731000c46231188006208800242e2a988bc3f11800006200188c46231000c4000208c7e623100056292c88c00002c964b25900000442f000d80059008008a0032190006232190c4000f190000000004c82c17800001f0d0005e03000bc00100a8bc002c178bd327b3e801226400078381c04000c47b001f522004c8206a7d42244c8000a8886a6200188f636000d83c9941800008341800001e33990360000015067d0001506000000000000000000000000000000000000001b3a96e840000000000000000000000000000000130af8f0d8fa7b0000000000000000000000000003e92c5c7d3f210ba6e000000000000000000000005c764497d12b7421f508910000000000000000003da10fa985fc0c8800361b0d800000000000000000051349b00065361f4fc00421b06e00310000062000a0828400131088431000540031044006231188c400080a4005600188c46221188000011000c4623118800210000040003118800280f90c140000188c46231000003a21800ae00310000000041880c0031188c46200188b4002e000006200000000000188006231188c40031000c40000000c47b3d850007b3200000673200000623d8002e7b001ec001d3ea050264000003c1d00000c400408003c81409c40000389c400003119c1c000000000713880000715b8000000000000000000000000000000000000016eb73e80000000000000000000000000000000985fbc0c0403000000000000000000000000000018096603021000004200000000000000000000000843e8ad088400210fa77429900000000000000311ed087d428010a430010c86172180086000010c00431610c46002190cce670019cce6400188ce6431000c46733800ce6733800a86400190920019990c83300148c800321901e6400018bc0400000006231188c40000170085e31000c40000000c46231000c46231188006200000000000188000000000be00000b4be5f2f800005f2f80000002f980c06030180c00000000c00000180c0600018000600000068341a0d000000000068001a0000034000d0686030000006030000006030000006000000c0600018054840000000000000000000000000000000130004c099082b42000000000000000000000008430220208842210142e420000000000000000001ed080a421a508733984430253200000000000000621506c22732d1cc0016000582c16000000000000002c160b0002c000b0a4c8003218c5a0015990c82b000ac884d00168c86400190c800320e00035321906a001a990005032000c86401800c8002e800c46432188004600000c26400190002f000080000000485e2f178000000178b45e00178000000158ac5600158ac562b000ac000000000002b2e974ba5d2e97400000017400002e974ba002e800ba5d00174ba002e800000000000005d2e974ba0000174ba5d00000ba5d00000ba5d00000ba0000174ba002e81c0e000000000000000000000000000000001c0e071d000740000000000000000000000000003a0a0e8743c3e1f4fa00000000000000000000001f4fa522d9f4783c1e0f0780000000000000000003c1e0f0783c1e0e80c3a000945a00000000000000e874001d0e8743a1b0006c20170d80036000006c001b0d86c36000d86c7a3d000f47a32000c4673218800623d1e800693d1e8000000000003e000f87c3e1f0007c3e1f00000001f0f47a3d1e8f47a00000007a00000f47a3d000f4003d0f8003e1f0007c00000000012000f87c2c1f000003e3d1e800003d1e800003d1e800003d000007a3d000f56e000000000000000000000000000000000000bf5fa110800000000000000000000000000000002109e840299062000000000000000000000000000773b938ee250f0944a00000000000000000000000744a2512894d46a351a8d40000000000000000006a351a8d46a35148a452290b8a40000000000000148a45213948a45216800182d168b0002d000005a001685c5a2d000b45a670019c006732000c46732188006233800ce003399c004c00000004c00130984c26000980026000984c260cc6600198cc6600000cc6600000cc6633000cc0033000002c160b05800000000000000b0002c16000582c121103c0012110004422000000022000004422000886600000000000000000000000000000000000033199f4fa7d0000000000000000000000000003e9f4fa7d2e88cf47a00000000000000000000000f47a3c994f45922964b2590000000000000000002c964b2592c96482410d104824100000000000000824120904824120870001c0e0700e0000000000000070381c0e000381c000001200048240009048241200048240009048241245229140000228008a4522914004500000000022914442200088442200000442200000442211000440011000002211088440000000000000088442211000002202010000002010000402000000002000000402000084020000000000000000000000000000000004020100fa3a3e8000000000000000000000000001f4c87d3e9d8ec473b00000000000000000000000763b1d8ec762010080402010000000000000002010080402010080000f87c001f0f800000000000001f0f87c3e1f0007ca00028140a05000140000019800a0502814000502817cbe002f97cbe002f97cbe5f0017cbe5f00114be5f2a954aa002a95400552a954aa002a954005500000aa0000000002a000008844221100000221108800001100000000140a05000140a05028000a000000000000280044001108844000008800000008844221108800221108800001108800001108800001100000221100044371b8dc6e00000000000000000000000dc6e371b8dc4221108844200000000000000000021108844221108006a35000d46a001a8d46a35000d46a001a8000035000944a00000940025128944a00128004a00000944a0000078001e000003c1e0f07800000f0003c0000078040201000040200000000200000040200000040001000000201008040000000000000008040200000000201000000201000000101000000000000040200000041e0f0783c1e0000000000000000000f0783c1e0f078ba002e974ba5d00000000000000ba5d2e974005d2e8f47a001e8f47a001e800003d000f47a3d000f47a3d000006600198cc0033198cc6600198cc0033198cc6600110004400000004422110880000000880022000880000000000402000080402010000402000000000010140a05028140000000000000000000005028140a050e874001d0e874001d000003a000e8743a000e8743a1d00074001d0e8003a1d0e874001d0e8003a000e8740022110880000000884422110000000000004400110000000000000000000000000000000000000000000
  weights := 0xb70084007d0084009100640000006200670064006200000062007b0084007d009800bf
  losses := 0x0
  rows := 0x15e0121012200bc009a00820061005e003e003400230023000300000000000000000000
  cols := 0x15e0121012200bc009a00820061005e003e003400230023000300000000000000000000
  lefts := 0x9620ae40f9c0de40c4209200dbe0ec21dc4
  rights := 0x6001f4062a029e026201c601100000062a

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_6_2 : Receipt 18 T18_6_2 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_7_1 : Table where
  a := 7
  tag := 1
  many := true
  shift := 2002
  width := 10
  arity := 4
  slotBits := 9
  indexBits := 8
  handles := 0xabaaa9a8a7a6a500a4a30001a2a1a09f9e9d9c9b9a9998979695949300009291908f8e8d8c8b8a8988878685848300018281807f7e7d7c7b7a7978777675747300007271706f6e6d6c6b6a6968676665646300016261605f505e5d5c5b5a5958575655540000530052005150004f4e4d4c4b3f3e4a4900000100484746454443424140003f3e3d3c00003b003a3938373635340033003231302f00002e2d002c2b2a2900280000270026252400000023222120001f001e1d001c001b1a00000000191800171615141300120011100f0e00010d00000c0b00000a090008000000000000000706000504000000030000000000000000000002000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x13100000000000000010d0000000000000000e900000000000000013c00000013b00000013a000026e6b000000000000026835000000130000025f1e000025d0c000025afa0000258e80000256d60000254c40000252b20000250a0000026d27000000126000024a6a00002485800000012100000011d00002390b0000236f90000234e7000000119000027118000000117000022c9f000022a8d00002287b00002245700002224500000011000000010f00000010a0000212f80000210e6000020ed4000020cc2000020ab000002450400002068c00002047a0000001000000000fd0000272f700001ece50000266f500001e8c10044de6af00001e49d00001e28b00001fef000001de670000000ed0000000ec0000000e40048dc6d200001c4c000001c2ae00001c09c00001be8a00001bc7800001ba6600001b8540000000db0000000da0000000d10000202bf000019ead77339365500001d6cd0000198770000000cb0000000ca0000000c700001fcbe000017aac00001789a0000176880000174760000000c80000000b80000000b70000000b60000000b50000000ab00001b2aa0000000c90000150750000000630000000a60000000a50000000a3000000098000000086000000074000012a620000000500000000930000000920000000850000000a400000008300000009100000008100000008000000007200000006000000007000000006f00000006e00000006d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x12348c0000000000000000000000000000000000000000ef000ef0000000000000000000000000000000000000132000004c92400000000000000000000000000000000108000000022c000ef0000000000000000000000000000e4000000000074c000013f000000000000000000000010e00000000000024e0000000103000000000000000000ca00000000000000073800000000000043800000003f4000000000000000000020c000000000000000328003280000000000000000000000655243bc00000000000000000000000000000000000ef48d24000504fc00000000000000000000000000000132001234fc001013240c0000000000000000000000001084c81348d32000004fd033e8000000000000000000001642132244004fd242c53f40cfa4380000000000000010e391084c80041d3f01cef4fd033e90e3280000000000ca438e4421323bc9e4fc003bd3f40cfa438ca00000000003290e391084c8ef001ba36c004fd033e90e32800328fd000ca438e442132000da964333bc0040cfa438ca000ca3f4003290e39108000ee0cd220008e000002388e238002388e000002388e0000023800239240012d40c00438ca000ca3f4003290e001084c80048e36000d1000ef3e90e32800328fd000ca438e44200034523808f630400000e4438ca000ca3f4003290e390004c8c13d5f33b0e54208c30ce127400204fd0009d3b0b24208c000ec628fa399321c438130000008e0ec00000db320464c8571a9323e8ef499033e90e32800000fd000ca438e4421323bcee8852427800000000000000000000000000000000000ef00124490ef4c8000000000000000000000000000001323bd234c9083bcf940c0000000000000000000000001083487b35d08390df390e439000000000000000000000e4390e4280d4390aa0a40040cfa4380000000000000010e3910848c0048d23420ef421033e90812c0000000000ca420e4421083bd0842000000e83a0e83a0ca0000000000328e8000e83a0e8000e843800439033e90e32800328fd000ca438e44210e0010e438600ac0040cfa438ca000ca3f4003290e391080002b249b2000a7158003e8fd32800328fd000ca3f4e40005629c003f4460005c0c800438ca000ca3f4003290e001084c80015965000390002d318dd2c000328d1000a4368b005c000b4dd3750634400000fa438ca000ca3f400328e534400464d1389df3fcca439033e90e32800328d6000ca438e4421030010e765033bd3f40cfa438be0005e3f4003290e391084c8ef465fd3e8ef3f5033e8f432800000fd000ca3bce4421133bce47dd242bc00000000000000000000000000000000000db0026a06c00118000000000000000000000000000000601cc4c9c5243bd3f40c0000000000000000000000001084c8ef48ef844c13388003e800000000000000000000e401d130011344c0d2c8002c4fa4380000000000000010e3903d1806d48521438ef051033e90e3280000000000ca438e4420070bcd643800268df40cfa438ca00000000003290e39108438ef0010e30c00141033e90e32800328fd000ca438e44205c000904382902400244c1304c10003c3040030432070c1000982e0c1000852bc003e90e32800328fd000ca438e40008917800438600000023800278ca000ca3f4003289d000fd1bc0017cfd000000008a1cc5d32800328ca000ca1744015c00000ae328b11f8000008d438ca000ca3f400328ee1b4004c8b11f97c360ef3e8da3e8fa084000002000000360e43e8da000fa3e8811b4c740c812543c0008125c001488c1acd02c47625d033e8ef2048c3e8ef20400000fd000973bce4230973bce45f1243bc000000000000000000000000000000000005d48e180fc0f1380000000000000000000000000000004e1384e1381036c5d40c00000000000000000000000010107cef03d030004010040100000000000000000000004000040100401000033093000004380000000000000010e14c3f038191090e1785e1785e1785e00000000000005e1785e1785e1785e178002e05a078fa438ca00000000003290e39023134aa0010e0d0000d0340d030068000002b000260d0340d034000000d0a418000144fa3f4ca000ca3f400328fd390560003d270fd0004028800354d532800328d5000ca354d5000950cc003544b000000a400050810008120400204360000e160000a08100032000ca304fd32800328fd000ca3f4000f0000c8ea3f40a00000000080000a000000280002802028000280a0000a438ef421033e90e0a0000b83300028438e4421030010e4d83c0a13640cfa438000003c1480000c47391084c8ef149363bcef000003bcef00000000ef000bf3bc2f000bf3bc2f3bc000f400000000000000000000000000000000000ef071e41e4c64fc0000000000000000000000000000000f3bc00779160f13f1440000000000000000000000000cb348820053f490222b1033e8000000000000000000009032124354e04902d0002d0b42d0b42d00000000000b4210a0000b42d0b42d000b13bc3d0a0ef3280000000000ca3bc190d8e03bc003bcad0010e32083438ca000ca3f4003290e1b4d02f0002b10e000580008522cfd32800328fd000ca3f4663f4000e4a43f4001e850000ca328ca000ca32800328ca1bc001407a000ca00000304850002532800328ca000ca3280002445000a53280000000078c1328ca000ca32800328ca2b00900000328ca00000000000541e078000781e0001e024000001e00000079033bd0340cfa40c000000000000001033910340c0040d030240040d033e903000000241e0003540ce440cce0001e40c2f3bcbf0002f3bcbf000003bc002fcef0bc002fcef0bcef47000000000000000000000000000000000000000008467c150012b0000000000000000000000000000004acbf1312b024090240902400000000000000000000090000902408025243bd3f40cfa4380000000000000010e391084c8ef48d3f2bc00000b6328993280000000000ca328ca24c00000af328472380028890328c0000ca32800300ca2d0a7000830f0ca0000002c0002c0b02c0002c0b0000b02c0b0000b0000002c970000025c0025c970009725c0025c0000097000000009700000000be000002f8002f8be000be000002f800000be2f800000be2f8be2f80000000000002f8be2f8be00000000be2f8be000002f8be00000000be00000000be2f800000be2f923154600000000000000000000000000000000900048d2339437394e50000000000000000000000000394e5110e5394d20f450314d20000000000000000000032cd214800348d22c4b12c479218b10000000000000002c4a32c4b12c4742c4001e078000781e07800000000001e0781e0371e078000784200042103354f924c000000000093420ad4210800108420ca00000328ca2885f000ca3280017cca2a0ca00000328ca000bf02c00328ca32800328ca0009b328ca000002fc003280000004000000d418000350d4000d435000000d400000350000000000000be2f8002f8be000be2f800000be000002f8be2f800000be2f800000be2f800000be2f800000002f8be000002f8be2f8be0000000000000be000be2f8002f8002f8002f8be000002f8be000002f8002f800000be2f800000be120000000000000000000000000000000000000000048120603bcef000000000000000000000000000000358ef248ef284a1284a10000000000000000000000000284a128445284761d8310ec76000000000000000000001d8381d8761d8761d0741d04c0bc7400000000000000010c191d0741d0741d0000dc37000250543700000000000dc060dc000a8370003740c0040d033e9033280000000000ca40ce440d030010340c000000002c0b02c0b0000b02c0002c0b02c0b0000002c0b20c00000000000020c0020c83000830000020c830008320c000000000000204810008120400204810000020400000812047d000002048100000204810000020481000000008120400204002048100081000000000020400204810008100081204460003b20446000000008100000000812040000081204f000000000000000000000000000000000000000003c0f0310c400000000000000000000000000000000000310903107f238b12c40000000000000000000000000b12c4b1218b11f87e1f87e1b8000000000000000000007e0287e1f87e1f8411044110441104000000000000000410144110441104410006b1ac380bc6b1ac00000000006b10c3c0f46b1ac001ac02300003c4f13c4ca000ca3c400328f1390f1000ef000f1000000000200000008000080200002000000080000002008781e000000781e000000781e000000781e000000001e078000781e0781e0000000000000000781e0781e000000001e03c0f0000003c0f000000000f0000f0000003c0f0000003c11c470000000000000000000000000000000000011c4711ca91a4900000000000000000000000000000002a4902a4a92749d2749d00000000000000000000000002749d2749d274741d0741d02f000000000000000000001d0741d0741d0740002f0bc2f0bc2f00000000000002f0bc190bc2f0bc000bc002d4002d4b52d4b5000b52d4002d4b52d4b5000b5000b5000001e0001e0781e0001e078000781e07800078000001e000000000f03c0003c0003c0f0000f00000000000000f03c0f03c000000f03c000000f03c000000f03c000000003c0f0000f03c0f03c0000000000000000f0000f03c0003c0003c378de00000000000000000000000000000000000378cc378c330cc300000000000000000000000000000030cc330cc31f47d1f47d1f4000000000000000000007d1f47d1f47d1f46b1ac6b1ac6b1ac0000000000000006b1ac6b1ac6b1ac6b000cd334cd334cd2c8000000000095334cd334cd33400334440004411044110440000000000110441104411000110442f8000008d2f8be2f8002f8be000be2f8be2f800000be2f85e00000000000008a0008a22800228000008a228002288a00000000000004511400114450004511400000450000011445114000004511400000451140000045114000000011445000451144511400000000000000045000451140011400114001144500000114450000011400114000004511400000450781e0000000000000000000000000000000000007800078280e4390e439000000000000000000000e4390e4390e4390e0380e0380e0380000000000000000e0380e0380e0380e08100081204812048100081204002048120481204002048100000000761d8761d8001d876000761d8761d8001d8761d8450004511400114450004511400114000000000000000450b42d000000000000000000000000000000000000b42d0b41e0781e0000000000000000000000000000000641e0781e07c1f07c1f07c000000000000000000001f07c1f07c1f07ce4390e4390e4390000000000000000e4390e4390e4390e400078000781e0781e0001e078000781e0781e0001e0001e02409024000000000000000000000000000000090240502449000000000000000000000000000000000000000012349000000000000000000000000000000000000000000000000
  weights := 0x12400ef013f010300fa010e00ca000000ca00fd000000ca010e00e40108013200ef0123
  losses := 0x0
  rows := 0x373022201fe017d0137010400bf00bf00820079003d0046000000000000000000000000
  cols := 0x373022201fe017d0137010400bf00bf00820079003d0046000000000000000000000000
  lefts := 0x115818ae1ab016340d42121218c8152a3bf0
  rights := 0x15c07d2053407d2046e03a80000016002a8

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_7_1 : Receipt 18 T18_7_1 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_7_2 : Table where
  a := 7
  tag := 2
  many := true
  shift := 784
  width := 8
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xaeadacabaaa9a800a7a6000030a5a4a3a2a1a09f9e9d9c9b9a9998970000969594939291908f8e8d8c8b8a8988870000868584838281807f7e7d7c7b7a7978770000767574737271706f6e6d6c6b6a69685900006766656463006261605f5e5d5c5b5a5900305857565500540053520051504f4e4d4c004b4a49484746450044434241403f3e3d3c00303b3a390038373635000000340033323100302f2e002d2c002b002a0000290028272600000025242322002100201f001e001d1c0000001b1a190018171615140013120011100f00000000000e090d0c0b000a00000000000000000000000009080706050004000000000000000000000000000000000000000000000000000000000000000302010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x6b80278c5004ed66009d28400009b8000000000026800004c0012f8f0025d0c004b5f400963a0012b6b00254c4004a56400942800136938024c7c000024a0000490000090800011d0047216008dbe4011a7380232d59c46186008bac401164f8022a8d00450f600004480000888000110000021e000042801097c00210e60041da8008330801055800245040040d1800811e800008000000fd004e5ee007b39666f569801e8c10044de6007927400f145801fef0003bcce00003b400007600000e40000246007130000e157001c09c0037d14006f1e000dd33001b85400001b6000036800006880202bf0033d5a007733800007580198770032cca006514c00006380000fe002f558005e26800bb440017476642e4c8005c14800005b8016c2e000016a00002ac00006c80000c900000ea005398c00002880000a5000014600002600000430000074000012a0000140000049801242c000010a00520b40083308000091000010200002000000390000071000009c00001bc000037000006d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x5a5a000000000000000000000000000000005300530000000000000000000000000000004600004652000000000000000000000000003e00000091003e00000000000000000000003e000000007d00003d000000000000000000350000000000730000003d00000000000000350000000000007300000000003e000000350000000000000000740000000000003500350000000000000000006b003e0000000000000000000000000000532f53003e3d00000000000000000000000046535a5a1c3e3d3d000000000000000000003e46532e53503e3d3d3600000000000000003e3e46535a5a33003d3d363e000000000000353e3e46084d4d00003d3d363e350000000035353e3e4600004652003d3d363e350000000035353e3e460059595209003d363e2a0035350035353e3e0000345a002f2f002f2f2f002f2f00002f2f000000002f27001e3d003e35003535003535003e1f001e5d003e003d3600350035350035003e3e00535a89523e0000363e350035350035353e0046535a90383e3838153e35003535002f353e3838003e6e463e3d3d2129200035200035203e3e32472968523e3d3d363e350000350035353e3e46534b9152000000000000000000000000000000002b52523e0000000000000000000000000000535a5a403a3d000000000000000000000000462749493b1b3d3d000000000000000000003d3d30383d00013d3d3600000000000000003e3e46002c463e3e213d363e000000000000353e3e2a3e3e3e0000242424242400000000242400242424002435003d3d363d350000000035353d3d28003d3d4000003d363e350035350035353e3e000c4f5d0017150035353500353500353535001e2000351b00003d003835003535003535003e04001850000700130e000d002a2a0022001616001c2a2a523e0000363e350035350035353e0046535389403e3d3d363e350035350035353e3e40004076523e3d3d363e350035350035353e3e462b4a89373e3d36363e350000350035353e3e35353e7452000000000000000000000000000000000099110400000000000000000000000000002b11a1523e3d00000000000000000000000046535ac41d00003d000000000000000000003e001a0c3e20000c3d3600000000000000003e3e2a06223e523e3d00363e000000000000353e0046535454001d1b3d363e350000000035353e003e33003e2a000000363e350000000035353e0007003e3e090000001515150000150000150000000b1515002d1f003636350035350035353600081500361c001107001135003535003519000827002435001400230a000f003535000900122b002635352c2c00002c3e350035350035352300462c2c62323e2c2c363e0c0012120000323e2c2c003e3e2b3e2c3d362335002b230035353e3e2c2c23622c3e35232c3e350000350023233e3e23233e6236000000000000000000000000000000002c9617220000000000000000000000000000222222353e3d00000000000000000000000046384d4d001f1f1f00000000000000000000001f1f1f1f29233b133600000000000000003e3e1c293c3e0b0b0b0b0b0b0000000000000b0b0b0b0b0b0b003a383d003e3500000000353500173e3e003e2700272727272700000000132727272700272720040000003535003535003535010100153135002309000235350035350035350b00122c00352000110900002300232300230300121a001c230000001a1900350035350035001a1c0000353516160000161a23000d0d00230d080023161623353e2222363e220035350019353e2222003e582119223d363e350021190035053e3e2253195802000000000000000000000000000000000074523d0000000000000000000000000000532e80313e300000000000000000000000001b4c374c291b0129000000000000000000000029291e29523e3d3d3600000000000000003e3e46535a7a00383838361a350000000035002611383800383c003c331a223500000000351a2e293c003c3c051c001a281c350035350035133231003019350008240035263500353500351d26002d11003511000800000811001111001100000810000811000000352e003500353500350000060000353500000000003535003535003535000035000035353d0707363d070035350000353d0707003d3d0600073d363d350006000035003d3d073d003d363600003636000000350035000036350000361f3e00000000000000000000000000004a0d7514001c0000000000000000000000001c141c1c0000003d000000000000000000003e0000063e121212121200000000000000001212121212123e3e3d3d363e350000000035353e3e3e343e3e3500272735281f003535001f1f31282f0035350000000e2024120028280012282828002828281700170000001700171700170000001700171700000013131313001313001313000000001313000000000900090009090009000900090000092c2c2c2c2c2c0000000000002c2c2c2c002c2c000909090900000000000000090909090000090031310000313100003100313100003131003152000000000000000000000000000000000052523e0000000000000000000000000000535a7c1800180000000000000000000000001818181852212100000000000000000000003e071f54544a0405003600000000000000003e2607144a4a35060404002400000000000035172c0d1a35352c2a2c192c2c26000000002c2c2c122c2c242c3500293524281f003535001f1f28352f0035350032003120281f003535001f1f2a280035033500323000353535003535002929320003050035350035350000350035350035000000000035350000000f000f0f000f0f000f0f000f00000f0f00000000070007000707000700070007000007310031313131000000000000313131310031310000202020200000000000000020202020002031310000313100000031003131000031310031003e00000000000000000000000000005301531d1d000000000000000000000000001d1d1d1d283e3d3d000000000000000000003e3e3e1c3e161b00091b1b0000000000001b0f14091b1b1b161616160016160000000016160d16161616160016130711161600000000161616081616001636003636363635003535003535363636003636000000190019190019190019190019000019191b1b121b1b1b0000000000001b1b1b1b001b1b00000505050500000000000005050505000005001b1b00001b1b00001b00001b1b00001b1b1b52000000000000000000000000000000005a5a00340000000000000000000000000000522652123e3d00000000000000000000000046460b46323a3d3d3600000000000000003d3d3d3d293d222222220e22000000000000220c0c22222222000c160b16161600000000161614161616001600000035353535003535003535353500353535000000001a1a1a001a1a001a1a1a0000001a1a1a1a1a1a1a1a0000000000001a1a1a1a001a1a0015151515000000000000061515150f00001511110000111100000011000011110000111111272727000000000000000000000000272727273d111d3d000000000000000000003d3d3d3d3d331b333333000000000000000033333326333318181818001800000000000018181818181818000c0c03000800000000000c0c0c0c0c0c000c2c0b00282c2c2c002c2c002c2c2c2c0000002c002200002222220022220022222200002200220000000c0c0c0c000c0c000c0c000000000c0c11111111111100000000000011111111001111000011111111000000000000001111111100112b3e00000000000000000000000000003e3c3e373e3d0000000000000000000000004141414136362b3600000000000000000000361e363636353534353535000000000000353535353535350023232323231e000000001e232323232323230005050505050000000000000505050505000525002525252525002525002525252525002525002400242424240024240024242424002400240000131300001300131300131300000000131300000009000909000909000909000900000909090909090909000000000000090909090009090009090909000000000000000009090909000900090900000909000009000909000009090009222222220000000000000000000022222222221d1d1d1d1d1d0000000000001d1d1d1d1d1d1d0017171717171700000000171717171717001701000101010101000000000101010101000101000505000505050005050005050500000000050707070707000000000000000007070707070727272727272700000000000027272727272727002929292929290000000029292929292900291b001b1b1b1b1b000000001b1b1b1b1b001b1b001a001a1a1a1a001a1a001a1a1a1a001a001a0900000000090900090900090000090900000900101010101010000000001010101010100010150015151515150000000015151515150015150000000505050500050500050505050005050500000000000000000000000000000000000000
  weights := 0x52003e003d003d0036003e0035000000350035000000350035003e003e00460053005a
  losses := 0x0
  rows := 0xb10092008a00630059003e00320032001c001b0012000a000000000000000000000000
  cols := 0xb10092008a00630059003e00320032001c001b0012000a000000000000000000000000
  lefts := 0x43006c005240678069c0512072606dc0f00
  rights := 0x920310014801dc014600ec001800000310

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_7_2 : Receipt 18 T18_7_2 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T18_8_0 : Table where
  a := 8
  tag := 0
  many := true
  shift := 1826
  width := 10
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0x30aaa9a8a7a6a5a40000012fa3a2a1a09f9e9d9c9b9a99989796950094939291908f8e8d8c8b8a8988878685840001838281807f7e7d7c007b7a79787776750074737271706f006e6d6c6b6a6968676665000164636261605f5e5d5c5b5a59585756550001545352000051504f00004e4d4c4b4a4900014800474645444342410040003f3e3d3c003b3a39380037363534000033002625323100302f2e002d2c002b002a292827262524230000002221201f001e00001d001c001b1a00000000191800171615140000131211100f0e00000000000d0c0b000a000009000200000000000008000706000000000000000500040300000000000000000000000000000200000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x4c400008f800010d00001f600003a400006b80000c5004ed66009d28400009b8000135004d06a00004c0012f8f0025d0c004b5f400963a0012b6b00254c4004a56400942800136938000126000024a0000490000090800011d0047216008dbe4011a7380232d5004e230008bac401164f8022a8d00450f6008915c0000888000110000021e000042801097c00210e60041da8008330801055800001220040d1800811e800008000000fd004e5ee007b394000000001e8c10044de6007927400f145801fef0003bcce00003b400007600000e40048dc6007130000e157001c09c0037d14006f1e000dd33001b85400001b60000368000068c05a0bf0033d5a007715400007580198770032cca0000328000063801fcbe002f558005e2680000440017476000019000002e000005b80000b6000016a00002ac00006c80000c9002a0ea000018c00005300000a50000146000026000004b8000096000012a00002500000498000092000010a0000290000041800009100001020000200000039000e26000000e000001bc000037000006d0000000000017800000000000000000000000013000001d000004a000009200000000000000000000000000000000000000000000000
  entries := 0x121000000000000000000000000000000000000012100243000fe000000000000000000000000000000000f0000007bc00000fe0000000000000000000000000000f400000001f2000000011800000000000000000000000fe00000000008580000000000fc000000000000000000f00000000000001ed0000000000000fe0000000000000f00000000000000007bc000000000000000fe00000000f0000000000000000001ef000c23f8000000000000000000000000000000f011919464be310fe4600000000000000000000000000f43c1211e12134400001183f000000000000000000000fe3d0f00bc60461193f8fe460fc3f8000000000000000f03f8f43c06f4651929c593f9183f0fe3f80000000000f03c0fe3d0f020cdf46098000fe460fc3f8fe37800000f03c0f03f8f43c00044d18000fe3f9183f0fe3f8de000003c0f03c0fe3d0f023c0058000000fe460fc3f8fe33c00000f03c0f03f8f43c00000160120000004800048120480000012048000480000000000121213f800000fc3f8fe37800000f03c0f03f8000012146670464fe3f800000fe3f8de000003c0f03c000000f042d1982921000fe460fc3f8fe37800000f03c0f03f8f43c12100217228aa3f8c4110aa2a87b000003c06f274b93d000110c54d4e03f8fe460fc378de31400000e93b0f03f8f43c0ec379dd42cfe3f90b3f0fe3f8de000003c0f03c0fe3d0f045919828a50000000000000000000000000000000000000000294a54843b0000000000000000000000000000000000036c00485213e8fe0000000000000000000000000000003c1214652120c750011800000000000000000000000003d0f01e800460ce2ccb3338ce00000000000000000000338ce298ce338ce48400001183f0fe0000000000000003c0fe3d0001409c484f83f8d53f8fc3f8fe000000000039cf03f8f431cfe3c0fe378de000de378de378de00000000de378de000de378de378003f8b7460fc3f8fe37800000f03c0f03f8f430d1800118000003f9183f0fe3f8de000003c0f03c0fe3d0c0000004600a000003f8fc3f8fe37800000f03c0f03f8f400000000fe0c095000003f0fe3f8de000003c0f03c0fe0000025c286500010400000001044111c00000740cc74000000cc330b4743f8003f9183f0fe3f8de000003c0f03c0fe3d0f048400821213f8fe460fc3f8461a8000006b3c0f03f8f4000fc1dd68484fe3f9183f04a3f8de000003c0f03c0fe3d0f002519879193f8fe460fc3f8fe37800000f03c0f03f8f43c1214661818c3a00000000000000000000000000000000000000a09309e220fe000000000000000000000000000000000a74666b484fe3f91800000000000000000000000003d0f01b919b241b00000000fc000000000000000000003f8001c459000fe3649e398003f0fe0000000000000003c0fe000f02fc4e3f8d83f8fe360fc3f8fe00000000003c0f03f8003c10732d07484b027ce93f0fe3f8de000003c0f03c0fe318f03591948400318fe44cfc3f8fe37800000f03c0f03f8f43c1130011327400000773c0f03c0de000003c0f03c0f014c00000793c00000000000f03c0f037800000f03c0f03c00000000000f00004d134000001a0b83b0000013400000000003207c121352100081204fc3f8fe37800000f03c0f03f87324d2100172198ec3f8fe3f0b22601100000004003c0ec3d0003f0fe3f815198d9448fc2b03900000000701ccf00a8a227c223a112198fe3f866198fe3f866000001cc663c0fe1cc663c0fe59119000000000000000000000000000000000000000046519140fe000000000000000000000000000000000003c4b87c04a1284a0000000000000000000000000000001284a1284a418fe3f91800000000000000000000000003d07f321194640d0000d0340d000000000000000000000340d0000d0340d208fe17ca73b0fe0000000000000003c0fe15451209194646f35cee35c4a3f8fe37800000f03c0f03f86f158fe198fe000bd2f4bd2f4bd2f497000001f0bd1f0bd2f4bd2f4002f4000005827c773c0f037800000f03c0f01e06e1a800000f0394000000b300e83a0de000003a0e83a0c200800000dd3a066044000000012c661980000066198000440000000068660000000000000e338cde0000038ce338c00000000000438cf000000000f03c0f037800000f03c0f038c00048f0000f03f8fe3f8fe3f0fe0000000000004003c0fe3d0003f0fe3f8013f8fe3f8fc00000000000000a034f03f8f43c00d000fe000c431000000c4310000000000000310c400000310c43100800000000000000000000000000000000000000b2001e1000fe3f8000000000000000000000000000000f03447d7b448180174600000000000000000000000000f40006232918278002787004000000000000000000000002789e27800279213f8fe460fc3f8000000000000000f03f8f43c1214652114c530005314c5314c00000000005314c440005314c5314c7d344592dc583f8fe37800000f03c04c1644f248fe1d0fe000de248ac348fd3f4de000003c0f02d092220852d8003f4000008527c84214f037800000f03c0782147e2dc00000f035c00000d22dcb835cd70000035cd72acb8000000000535c6616000000570f4b12c400000b12c44b160000005a1ccb10000000000000dc370dc00000370dc370000000000000370f000000000ef3c0f037800000f03c0f03c000048f0000f0000f03c0f03c0f03c00000000000003c0f03c0003c0f03c000000f03c0f03c0000000000000000f03c0f03c000000f0000f03c000000f03c00000000000003c0f0000003c0f03c07a290000000000000000000000000000000000009e0e58a0a4000a40000000000000000000000000000002908c290a449000000fc0000000000000000000000000f40001a134f43f8fe3f8fe3f0fe3f80000000000f03c0fe3d0f03f8fe3f8a315c5728ca32247628c00000a325c9728ca3190a328ca30004711c471184711c470000011c4711c470dc3a11c0011cde3780000000378de37800000de3780000000000de000de0000000000000370dc37000000dc370dc0000000000000dca500000000a5294a529400000a5294a529400000a5000a500098260982609826000000000009826098260002600026000000982609826000000000000000098000982600026098000982600000098260000000000000260980000026098260883f80000000000000000000000000000000000121019a40004d1782e00000000000000000000000000b40012c00178b209c0f100b20000000000000000000000084264232c8b22902c2906029000000000000000000290a42905e08ca429059164591645916459000000000016459164501645916459134510940500051144510000014451000511445114431144000002c0b0190002c0b0000002c05400000000b0000002c000000002c0b0000000000000000000002c0b000000000b024028000000002824090000000c090000280000024068242fc00000002fcbf2fcbf000002fcbf2fcbf000002fc002fc002c8b22c8b22c8b20000000000000b22c8b2000b22c8b2000b22c8b22c8000000000000000002c8002c8b2000b22c8002c8b2000002c8b200000000002c8b2000002c8b2000b245c00000000000000000000000000000000000000000045d21000000000000000000000000000000000000009146521118001180000000000000000000000000000002c02446118c90dc000100000000000000000000000000000000e324c91ac1f1ac6b0a8000000000000000000f06b1ac6b1ac6b1acb62d8b62d8b62d8b600000000002a0a82d8b62d8b62d8b63f8fe344eb38cfe344b200000310db3c0fe3d0c43f8ce3f8003c0f03c0f03c0f037800000f03c0f03c0f03c0f0000f000000000000000e0380e000000380e03800000000380003800000781e0781e0000000000000000781e0781e00000078000781e000000781e00000000000001e078000001e0781e000000000000000000000000000000000000000000046519484fe0000000000000000000000000000000000048519484fe3f8000000000000000000000000000000000c0fe3f8fe214852147821400000000000000000000852148521485214781e0781e0781e0000000000000000781e0750e4781e0783f8fe3f8eb340fe3f8de000003c0f03c0d131cd83f8fe3f800000f03c0f03c0f037800000f03c0f03c0f03c000000f00000000000290a4290a400000290a4290a429000000a42900037800000de378de37800000de378de0000000000000de0000000000000781e078000001e0781e00000000000001e0850000000085214852140000085214852140000085000851e0781e0781e0780000000000000781e0781e0001e0001e0001e0781e078000000000000000000781e0781e00000078000390e400000390e40000000000210e400000390e4000e47c1f07c0000000000000000000000000000001f07c1f07c210a0280a00000000000000000000000000280a0280a02803c0f03c0f03c000000000000000000000f03c0f03c0f03c114451144511445000000000000000114451144511445114de378de378de378de37800000de378de378de378de378de1600000058160581605800000160581605800000000001600000000000000b02c0b0000002c0b02c00000000000002c0002c0b02c0b02c0b000000000002c0b02c0b0000b0000b0000002c0b02c0b00000000000000002c0002c0b0000b02c3c0683c0000000000000000000000000000000f0228f03c0da368da3680000000000000000000000000da368da368da294a5294a5294a5000000000000000294a5294a5294a52941f07c1f07c1f07c1f00000000000481f07c1f07c1f0101f3d0f43d0f43d0f4364ba00000390cc3c0f43d0f03d0f43d000340d0340d0340d034000000d0340d0340d0340d0000d0000cc0000033072330cc00000330cc3300000000000003300000000000000ac2b0ac000002b0ac2b00000000000002b1cc00000001cc731cc73000001cc731cc73000001cc001cc66198661986619800000000000019866198660006600066000001986619866000000000000000198661986600000198001986600000198660000000000198660000019866000660681a0681a068000000000000000000001a0681a0681a06814050140501405000000000000000014050140501405014180601806018060180000000000060180601806018060180001e0781e0781e0781e000000781e0781e0781e078000780ec0000000000000ec3b000000ec3b0003b000000ec3b0ec2308c000000000000000000000000000000000000008c2306c1b06c1b030000000000000000000001b06c1b06c1b06c0d0340d0340d034000000000000000000340d0340d0340d06c000000006c1b06c1b0000006c1b06c1b0000006c0006c000340d0340d0000000000000000000d0340d034000000d0000d034000000d0340000000000000340d000000340d0340d000000000d0340d034000000d0340d034000000d0000d48400000000000000000000000000000000000000011948400000000000000000000000000000000000000000000000
  weights := 0x12100fe00fe011800fc00fe00fe00de0000000000f000f000f000fe00f400f001210119
  losses := 0x0
  rows := 0x312020b021f016500ff00f1009900b300790079002d00670000000e0000000000000000
  cols := 0x312020b021f016500ff00f1009900b300790079002d00670000000e0000000000000000
  lefts := 0x1c520a06182616b20e5c10ce17d817863c64
  rights := 0x72203ac05b4072204e802900158002a0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT18_8_0 : Receipt 18 T18_8_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board18 (p : Equiv.Perm (Fin 18)) (hr : Turn p) : Success p := by
  have he : Even 18 := ⟨9,rfl⟩
  refine normalize ?_ he hr
  intro q hq lt
  have choices : (q 0).val = 0 ∨ (q 0).val = 1 ∨ (q 0).val = 2 ∨ (q 0).val = 3 ∨ (q 0).val = 4 ∨ (q 0).val = 5 ∨ (q 0).val = 6 ∨ (q 0).val = 7 ∨ (q 0).val = 8 := by omega
  rcases choices with h|h|h|h|h|h|h|h|h
  · exact useOne he paidT18_0_0 (a := 0) rfl rfl q hq h
  · exact useOne he paidT18_1_0 (a := 1) rfl rfl q hq h
  · exact useOne he paidT18_2_0 (a := 2) rfl rfl q hq h
  · exact useOne he paidT18_3_0 (a := 3) rfl rfl q hq h
  · exact useOne he paidT18_4_0 (a := 4) rfl rfl q hq h
  · exact useOne he paidT18_5_0 (a := 5) rfl rfl q hq h
  · exact useTwo he paidT18_6_1 paidT18_6_2 (a := 6) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ q hq h
  · exact useTwo he paidT18_7_1 paidT18_7_2 (a := 7) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ q hq h
  · exact useOne he paidT18_8_0 (a := 8) rfl rfl q hq h

private def T20_0_0 : Table where
  a := 0
  tag := 0
  many := true
  shift := 222
  width := 7
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xc5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4000000b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4000000a3a2a1a09f9e9d9c9b9a999897969594930000009291908f8e8d8c8b8a898887868584838200000081807f7e7d7c7b7a797877767574737271000000706f6e6d6c006b6a690068676665646362000000006160005f5e005d5c5b5a59585756555400000053525100504f004e4d4c4b4a49484746450000000044434200004100403f003e3d3c3b093a0000003938003736353400333231302f2e2d2c2b000000002a292800272625240000231900180022000000002120001f1e001d001c1b1a19001800170000000000161500000000000014131200111000000000000f0e0d000c00000000000b0a0000090800000000000000000000000000000000000000000000000000000000000000070600050000000000000000000000000000000000000004000000000000000003000000000000020001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x18e000031a00006300000c5800018a000031200006200000c38000186000030a00006080000c0800017d000000000005e40000bc000017700002ec00005d40000ba000017300002e400005c40000b8000016f00002dc00005b40000b5800016a00002ca00b254401639e802c52900002c200b04040183af802bcd9005feba00005700000ac800015700558720000540014f9e0029d28c25362800a6403014b7600294d8005258800a42c00158a38028c88000028a00005100000a0800013b004ea4e009cc4c01387f8026eebb4d6a6c009ab0c013457802669b004c90e00004c0000097800012e000025a0000498017e92800016c0048dd4009135801216100001420047d34008f21800008e00001190056e2200883f40000aa8021cd5004c61a00862b4000085802370a0000212000041c00008300000fc0000286007d35000f960001f0ac00001ee007b21000007a80000f400001e600003c80000738023ad3003957e008439000008280000e200001c2000038000006e800011a003457c00682a800006780000ce003799a00003300000658019432000019200002f400007880000df000017400002e400002c80000b7000016a00002a000005380000a6000014a000016000005180000300000126000024800004880000a1000011e000023800003f000007d00000ac000010800003d0000079000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3000c0000000000000000000000000000003c0001e000000000000000000000000000034000003400000000000000000000000000340000000680000000000000000000000003a000000000e800000000000000000000003a00000000001d000000000000000000000400000000000004000000000000000000003a000000000000007400000000000000000400000000000000001000000000000000004000000000000000000200000000000000040000000000000000000040000000000000400000000000000000000008000000000004600000000000000000000001180000000046000000000000000000000000230000000460000000000000000000000000046000004600000000000000000000000000008c000460000000000000000000000000000011804a00000000000000000000000000000002500951800000000000000000000000078c004a012a346000000000000000000000680180094025468d180000000000000000068d0030012804a8d1a3460000000000000074d1a0060025008d1a3468d18000000000074e9a3478c004601188468d1a340000000080e9d3448f18008c025468d1a34681000007501d3a68d1e3001280008d1a3468d0204000ea03a7401a3c600230028800468d1a0408101d4074e9a0078c005001280468c02340810203a80b9d106868d00c4025468c90e2a390204075008120cd1e30016803e6cf9f448d0204080ea03a74d18386003c005cba32c68d2040810024074e972e5cb806e00e9d3a7501c407d0203a80e9d3468f1800f40173c7501d3a78d9e3c7501d3a68d1e3001e002a74f122448d1a2e54d153060d1a3060033001800000000000000000000000000003000c010230000000000000000000000000f13008c00c468c000000000000000000000d1e0001180008d1a3000000000000000000d0d3c0c023008d1a3468c00000000000000e9a3478c004600b23468d1a300000000000e803468f02008c01f3e7cf9f3e000000000f803a68d173000f80108d1a3468d0200000ea00074d00161c02300010004081020408041d4074b9a3478c004000ea3008d1a340810203a80e9d3468f1800f00132640b004681020407501d26408131a01180141800b162c000122c00b0010000000000b0084ea1468d1a0408101d407491a3478c007c000061400e80060c183007401d3468d1800740003a68d1d3480ea0407501b3a68d023001d8040811a04080ea04080ea03a74d1a3c000410054a9a3454a9a3454a9a3454a9a3454a805e0020000000000000000000000000000040010025460000000000000000000000001e3003800280118000000000000000000001a000002300946a346000000000000000001a34485804a00d23468d1800000000000001d3468a0d008c001008d1a34600000000001d3a68d1700011804689180468d00000000203a74d1a3c5c0230024223468d1a040000094074e9a342c7004600023468d1a34081020282899d3468680008c01344011a34681020407501d3a68d0600011803a74c9d0074e9d3a74e833a00000060001d00850a3468d1a0408101d4074e9a3468a007c00d17348d1a340810203a80e942850c0500e00172e8cb9a3481020405101d3a60b972e01c001874d1a3c6100f24487141874d1a3c6002c005cb9d3474e97345cb9d3474e97345cb806800e9d3468e9d3468e9d3468e9d3468e9800e001800000000000000000000000000003000c00208c0000000000000000000000003c6002300951a30000000000000000000003478c004a0119e3c8c000000000000000003454f13008c01930611a3000000000000003a68a1218011801c7c523468c00000000003a74d010a30023006d195468d1a000000004074e9a184048046002800a142850a1400004002000000280001400046751a34681020407500b3a68a1830011801624023468d0204080ea03a74d00300002300590a146011a0408101d4074e9a1e3c6806200a132c8ce2240810203a80e9d3434a8e00c40000e00c183050a953a74a9d08102081000e80204118f264d02040806203a7481020400300040e9a3478c202658b123040e9a3478c0060009933a58e9d26689933a58e9d266899300c00143c709143068c163068c163068c1630018004a0000000000000000000000000000500250000b0000000000000000000000000306002c000850a000000000000000000000140050014025468d180000000000000000068d14300278042010a1420000000000000074d003c60021008d18d1a8d1a000000004074e800830c00460100a2e6912240800003a80e82006880000880003a751a34681020407501d3a68d192401180206461900810204080ea03a748062818020004c9132e81020408101d4034709120000040000800220e1c3078f1e3a78e96040830000780070e2838a1481020407501d3a1c3870e013800e38d18345898000040030e68d18345801a002851d1a74e8a342851d1a74e8a34285004e006a3340c698343c698343c698343c698009c00a000000000000000000000000000a1400500162c580000000000000000000005162c00b002850a14280000000000000050a14285001401193268d1a300000000000e9d3438f12008c0123e4c89e3e7cf800074f9d166860c3000f80002c58b162c58b160c00b002c58b162c00b0080f003a65020408101d4074e8f340010040002a0402002040810203a80e9d3400018008000d1a245891a3068d1a346800000083000068000000000474e9d3a74e9d3a74d00000001d000000700000070e1c3800e1c38000000000e0001d3468e9d3a00102000001d3468e980074000007411d3a00d00007411d3a00d000000e800054a800054a800018a8e0018a8e001801500380000000000000000000000000000a802a011a30000000000000000000000000318008c0160864000000000000000000000c991600c80024080000000000000000000000c001401000951a3468d18000000000074e9a3478c006a0089e2860a1e3c780003a7870e344c89700780003880d1c38810204075016386899c2001000048001c38710204080ea03a5849a2e000200008e9d3a00e9d3a74e9d3a74e9a00000003a00007147cf8c40810203a80c992c00013008000000000003468d1a3468d1a34680000000d000000d001414d1a346801a2054000000001a0000d1a3468c1a00000000400d1a3468c0034000003400d1a00680003400d1a0068000006800034680003468000306810030681003000d0002040000000000000000000000000000001002400e0000000000000000000001c387001c000002c58000000000000000002c589000058010468d1a34680000000101d3a68d1e30011800068d1a3468d1a3468d1a3060d15325001a00000002c58b162c58b162c58b160058b002c0000002700003870e1c3870e123400e18007000000009002448912244891200480000000900000078000009122448012244800000000120000810204081000000000000810204078020000122400012240001224000122400012004801c00000000000000000000000000002000e00367c000000000000000000000000242401f0010c8b1200000000000000000190034c0032009042048280000000000000120034900004800f083c58f0800000000000f1e0030c00007800e1c3870e1c3800000002001c3870e1c0070000f1e3c78f1d3c78f1d3c74d9a3474b803c0001d0074e9d3870e9d3a74e9d2e68e80007401600580002c58b162c58b162c00b002c00b0000781833c14f1e3c78e9e3a00d1a006001e00000001020408102040810200000000000100000000000142850a142850a0000000000050000264c993264c0000000000264c993260098000003870e1c00000003800e1c007000000700009930000993000099300009930000980260108000000000000000000000000008180084006001800000000000000000000030600003000c183000000000000000000000000814006001c3830e1c380000000000180000e043800e0020408102040800000001020400102040010002040810204080800000100040000002001000068d1a3468d1a3468d1a3468d1a346001a005cb8000000172e5cb972e000172e5cb802e0068d000068d000068d000068d000068d003401102000000000000000000000000183000c003468d0000000000000000000001a0a5c01a000c28a0c280000000000000000a002850014003830e1c387000000000000070e00387001c003060c183060c1800000180000c0000600180346801a3468d1a3468d1a3468d1a000001a004081020008102040810200c800000000020000172e000002e5cb972e5cb80005cb97005c00000000001a3468d1a3468d1a340000000680003468d1a346800000000003468d1a3400d0000183000018300001830000183000018006001020400000000000000000000008102000800a142850000000000000000002850a1400500000030000183060c183060c1830600180060034000000000d1a3468d1a0068d1a346801a00000000c003060c183060c1800000000000c000060c183060c0000000000060c18306001800000183060c0000000180060c0030000003000c100000000000000000000000000c18006004891200000000000000000000024489002401122406000000000000000000448912200880081020408100000000000081020408100040000a0028500142850a1428500140000a002800000000050a142850a142850a00000000028000002850a1400000002800a140050000005000028500002850000285000028500002800a000068d1a3468d1a3468d1a3468d1a346801a00680003468d1a3468d1a3468d1a3400d0034000142850a142850a142850a000000000005000028500000050a142850a140000a142800a00100000000000000000000000000000b802e0060c180000c1830000183060c183060c003000d000068d1a3430d1a346801a346801a0068000000000000000000000000000000000000
  weights := 0x25002300230023002300230020002000200020001d0020001d001d001a001a001e00180000
  losses := 0x0
  rows := 0x4900450059003900310028001e001b00130014000e000e0004000b000000010000000000000000
  cols := 0x4900450059003900310028001e001b00130014000e000e0004000b000000010000000000000000
  lefts := 0x23a01e2027001b801d803700334025802ee08d4
  rights := 0x8c00bc00da00de00ce00960096001e000000de

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_0_0 : Receipt 20 T20_0_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_1_0 : Table where
  a := 1
  tag := 0
  many := true
  shift := 162
  width := 6
  arity := 4
  slotBits := 9
  indexBits := 8
  handles := 0xc600c5c4c3c2c1c0bfbebdbcbbbab9b8b7b600b500a4b4b3b2b1b0afaeadacabaaa9a8a7a6a5000000a4a300a2a1a09f9e9d9c9b9a99989796950011005194939291908f8e8d8c8b8a8988878685008400838281807f7e7d7c7b7a797877767574730011007271706f6e6d6c6b6a696867666564636200610060005f5e5d5c005b5a595857565554535200110051504f004e4d004c4b4a494847464544430000000042414000003f3e3d3c003b3a3938373600110035340033323100302f2e2d2c002b2a00290028000027262524230022210000201f001e0900001d001c1b1a0019180000001716151400131200000000000000000000000000000000000000000000110000100f0e000d00000000000c0b000a090000000000000000000000000000000000000000000008000000000000000007020600050000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000300020000010000000000000000000000000000000000000000000000000000
  slots := 0x31d7b00000000000003195300003173f00003152b000031317000031103000000187000030cdb000030ac700003048b00000018100000017d00000000000000017900000017800000017700000017600000017500000017400000017300000017200000017100000017000000016f00000016e00000016d00000016b00000016a00000016500002c95100000013d00002c52900002c31500002c10100003075f00002bcd900002ff5d00002b8b1000000159000000157000000156000000150000029f3c000029d28006129ab3000029900c052dd8630000294d80000292c40000290b000002b147000028c8800000014500000014400000014100000013b0000275270000273130000270ff000026eeb005a6b536000026ac30000268af00000013300002648700000013000000012f00000012e00000012d000000126005fa4b1200002d9240000246ea0000244d60000242c200002852000000011f000023c8600000011c00000011900002b7110000220fd000000155000021cd5004c61ac10000218ad00000010b00002370a0000001090000001070000001060000000fc00000014300001f4d400001f2c000001f0ac0000000f700001ec840000000f50000000f40000000f30000000f20000000e7000023ae60000000e50000210e40000001050000000e20000000e10000000e000001ba1f0000234d200001a2be0000000d00000000cf0000000ce0000000de00001985a0000000cb0000000320000000c90000000bd0000000f10000000df0000000ba0000000b90000000590000000b700000001d0000000a80000000a70000000a60000000a50000000580000000a30000000a20000000000000000b600000000000000000000000000000000000000000007e00000007d00000005600000007b00000007a00000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x38e00000000000000000000000000f0003c000000000000000000000000b00000b00000000000000000000000d00000034000000000000000000000d00000000d00000000000000000000f0000000003c000000000000000000e00000000000e00000000000000001000000000000040000000000000001000000000000001000000000000000f0000000000000003c000000000000f00000000000000000f00000000001000000000000000000040000000001000000000000000000001000000001000000000000000000000040000000e00000000000000000000000e00001200000000000000000000000049601400000000000000000000000002a58000000000000000000000000000059600048000000000000000000b00039658050028000000000000000d00000e59601448040000000000000d0003c039650051238040000000000f00d2cf00e51601448e40040000000e00b24b3c03965805123904003c001000f34c2cf00e59601448e4104003d000e3cd34b3c03960004923904103c041038f24d2cf00e49000004e41040f3d040e3c03403c03904c04d20104103cf41038f00d0010034d601448e40740f3d04093cb34b3c039f3403d23904103cf41038634d2cd00e78a00a28a29038f3d040e3ca30a2c029a3c04103904103cf41038f34d2cf00e81101440e3ca3cf3d040e3cd34b3c039f00018400630c14428d24528d2450004d60140000000000000000000003c03960400120000000000000000002c000094e01448040000000000000d00b2c02a958049238040000000000f00d2ca00958100048e40040000000e00d34b0000171c01c71c71c00000070071c71c70071cd01148e4104003d000e3cd34b1802de0004100104103cf41038f00d2cf00e40100040e41040f3d040e3cd34b3c00100803490104103cf41038f3450c600040500a28a18000a1c608528000010028a3403123904103cf41038b34d2cd00e7870080cd18200204224018b34b3000cd34038e34d40e3cf41034f34d2cd00e78801340e38a34f3d040e38d34b3c039e00000d38b28d2cb34d2cb34d2cb00061600048000000000000000000b00013734050038000000000000000d00f00e50701434040000000000000d0003c039448049238040000000000f00d2cf00549401448e40040000000e00d34b3c039440040f3804003c001000f34d2cf00a41001024e4104003d00013cd3433c021000040b3904103cf41038f34d28f00e40a00018e41040f3d040e3cd3403c02d234030d00934d34d34634900000000435101448e41040f3d04083c51c72402592c034b3904103cf41038f34b2cb00c6cb00b2cd2d034f3d040e3cb34b3002db1c03522cf40e2443081c834d2cf00e5cb0102c928424b2d02c928424b2c02d500034d38d34d38d34d38d34d2cd0006c100000000000000000000000000004120020000000000000000000000800820800048000000000000000000b00001254050038000000000000000d00f00e54d01040040000000000000d00b3c039030021038040000000000f00d2c300240f00d40d40040000000e00d18b2001d04004921d04003c00100093472c900e4830030c30c30c00c00000030020c00c30000102904103cf41038f3462c800d41100048e41040f3d040e3cd1c13c00131402120044103cf41038f34d2c100e4d400b34e2d040f3d04043cd30b34025900000500d24d34d34d3483401000003480141c921028f3c340e3c73482001d71c03502cf40e2873081c934d2cf00e5c901428e28334935028e2073493c029700034d28a34d28a34d28a34d28a0005c70000000000000000000000001000c73800050000000000000000002c000038900400e00000000000000034000000e5805120100000000000003402cf00e94d00d00d00d00000000034034934030d1001041040010000000000c100400411000c2ce11000f0004003c814b3c009038050a38d41000f40038f18d0ca00c50000f28e21040f3d040e3c63441c03901000041041041040040041040040001120120c011040f3d040e3c03403c03924003c338b4073cf41000f04d0850094000043402cb34d28d34900d0820000cd0804821024043cf01038f08d08300248000410408408000008004410404008410030424b0481022c424408810900434000d34510d34510d34510d34510001250000000000000000000000000000e50000200000000000000000000010010424030000000000000000000000c00c3020020000800000000000020020800822001c820000000000000000820800820600d08834034000000d00d3461802cd30028e20e38e00e34038c34610500538000208208208204208008008208008240000c2104103cf41038f34800f00440100f00000f3cf3cf3ce3cd3403c038f00028d0002c238e38e38e00018e00b3800010013cf3cf3cf3ce3cd00000000f00018000018018600618600600000018000d34b3cf38104400000d34b3c038f0403c138000d04f3c138000d04f0013c000924000924000924000924000000950050000000000000000000000f00e5010000000000000000000000000000011801c00000000000000000070070071cf0063c500f0000000003c000524008f58051239001000000038034d2cf00e70d00c24e38e38038e00838d1462c01ce0003c838c3cc3cf3cf24f2491cb0063c000018941030f3d040e3c924630025000008000038e38e38e38e34d2ce00e3830100c505008f3d040d3c030a38035000000000e38e38e38e38e34000000038000e00000e38e38038e38000000000e00034a2ce38e0030800003402ce00e38000e00e2c034008e00e2c034008000e00030c00030c00030c00030c0000003020000800000000000000000000000821800801800000000000000060060001850081c02c00000000000050000002cb4004103904003c001000f34d2cf00e40500500514508014200514014500014500024f34f3cf3cf3cf38f34d2cf00e3c000020820820820820720818820000800000c30c30c30c30c30c0400000003000000002402492492492490090000090000002402402492490090090000002400051451451400000000051450401450002402490090002402400090090002400001450001450001450001450000052400800000000000000000000090022450002000000000000000000080001881c00070020000000000001c01c40011ca00a0c50010000000000c01c628024a20020800100100000014000814400620400410410410010400410410410010400038e38e38e38e38e30e30c28e00e38f0003c83cf3cf3cf3ce3cd3403c000f00024900024924924924924900000924000c00c00c00c30c30c30030030030c0002001002002080080c800800000020000924924924000000000924924024900000924000924000924000924000024e00000000000000000000000000038e1800060000000000000000000000001860060030000000000000001801800462001080080000000000001c01880002040041040040000000001001041001041001040040040000001001041040041010010400410400410010410410400010002cb2cb2cb2cb2cb2cb2cb2cb00b2c00090090092492492492402402000090000050050051451451401401400001400051451451400000000051451401450c00000000000000000000000000082140140000000000000000000000003942c000b0000000000000000002c00022c400500000000000000000014000014514014514000000000000000514000514000410400010000000000410408010434000d34d34d34d34d34d34d00d00034600600010618618618618018018000628028028a28028a28a00a00a00000a28000018018018618618600600600000600018618618600000000018618600618000600618018000600600018018000658000000000000000000000000000e5850000000000000000000000040001450400400000000000000000010010010440041001000000000000040041001040400410410000000000400410410010460001400060061861801860060001860000000030030c30c30c30c00c00000c00030c30c30c00000000030c30c00c30000c00c30030000c00c00030030000c20000000000000000000000000000820400410410410010400410410410010440000061861861861861861801801860c00030c00c00c30c30030c00030030c90092492492402490092492492402490000c30c30c00c00030030c30c30030c00051451451451451451451451401450c00000030c30c30c30030c30c00000c0000000000000000000000000000000
  weights := 0x16000000140012000e001000100010000f000f00100010000e000f000d000d000b000f0000000e
  losses := 0x0
  rows := 0x2b0022001f001c001800130010000f000a000a0006000700000004000000000000000000000000
  cols := 0x2b0022001f001c001800130010000f000a000a0006000700000004000000000000000000000000
  lefts := 0xe60110011c00de00d201b00194011801b0045c
  rights := 0x920080009000a20092007c0042004000a20000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_1_0 : Receipt 20 T20_1_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_2_0 : Table where
  a := 2
  tag := 0
  many := true
  shift := 126
  width := 6
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xd0cf00cecdcccbcac9c8c7c6c5c4c3c2c10011c09dbfbebdbcbbbab9b8b7b6b5a3b4b3b2b100b011afaeadacabaaa9a8a7a6a5a4a3a2a1a09f00119e9d9c9b9a999897969594939291908f8e8d00008c8b8a89888786850084838281807f7e7d7c00117b7a79787700767574737271706f6e6d6c6b006a690068670066650064636261605f005e5d3100115c5b5a59005857565554535251504f4e4d4c004b4a004948470000460045440043334241004000113f3e3d003c3b3a393837363534330032003100302f002e2d2c002b002a29000028270026002500002423222100201f001e001d1c1b1a00190018000000000017160000000000001514130012000000111000000f0e000d00000000000c0b000a000900000000000000000000000000000000000000000000000000000000000008070600050000000000000000000000000000000000000000000000000000000000000000000000040003020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x17b00636ce00c654c000000003152b006262e00c440c0187778030cdb006158e00c122c0000c0800017d00002f400bcd980178a9002ef3e005da5400bac58017481002e6ee005c9b400b8b18017059000016f005b91400005b40000b5800016a00002ca00b254401639e802c52900002c200b04040183af802bcd9005feba00ae2c40000ac800015700002ac0000540014f9e0029d28c25362800a6403014b7600294d8005258800a42c00158a38000146000028a00005100000a0800013b004ea4e009cc4c01387f8026eeb005a6b4009ab0c013457802669b004c90e00004c0000097800012e000025a00004980000bf002d9240048dd4009135801216100285200047d34008f21800008e00001190056e2200883f40000aa8021cd5004c61a00862b4000085802370a0000212000041c00008300000fc0050df6007d35000f960001f0ac00001ee007b21000007a80000f400001e600003c80000738023ad300001ca000039000008280000e200001c2000038000006e80234d2003457c00682a800006780000ce000019a00001680000658000032000019200002f400007880000df000017400002e400002c80000b7000016a00002a000005380000a6000014a000016000005180000300000126000024800004880000a1000011e00000bc00003f000007d00000ac00001ec0000170000079000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x34d0000000000000000000000000003c03c000000000000000000000000f00000f00000000000000000000000f0000003c000000000000000000000f00000000f00000000000000000000d00000000034000000000000000001000000000001000000000000000000f0000000000003c000000000000001000000000000001000000000000001000000000000000040000000000001000000000000000001000000000001000000000000000000040000000001000000000000000000001000000001000000000000000000000041100001000000000000000000000002101001100000000000000000000000089140000000000000000000000000f2514400110000000000000000003c000aa512004500000000000000003cf0003513100004100000000000003cf0003cab4640044041000000000034f00f00b0e420801140041000000040d00f3c000d74f4004504004090003c000f3cf00009808101141040041040f0063cf3c000068f3c045041040041001034f3cf00e32400001141041041040f40d3cf3c00045914000104104104103d034f3cf00f36139001140041041040f40d3cf3c030a8492402c940b2d04103d024f3c90092da40f00f3d03d041040f40d3cf3c03cd7c04003d03cf40f4103d034f3cf00f01f40d00e34d3cf34d34f34d38f34034070100000000000000000000000000000100d00000000000000000000000000035100044000000000000000000000035144201140000000000000000f3c020d45108001040000000000000f3c000101141001001040000000000d3c03c03c04110c04500104000000103403cf00835141001041001040000d4003cf3c03cd4113c04504100104103c034f3cf0043514020104004100104000cd3cf3c000d4100000904104104103d034f3c000f35028100040925041040f40d18f2000074000800820010420820020000000010423d001141040041040f40d3cf3c03cd7c22c02c534618b08c25020f3ca0092d540f00f3ce3d041040f40d3cf3c03cd7c04004104104104103d034f3cf00f0213900003cd2093cd2093cd2093c03c05c040000000000000000000000000f0d00100000000000000000000000003c041100044000000000000000000f00037345000840000000000000000e1803cd44440001040000000000000f3c000f01035000e0104000000000003c03c03ca40d4004500104000000100003cf00f1d141001041001040000f4003cf3803cc4104000d04100104103c034f3c000f2d019001141041001040040d3cf3c03c554b0003904104100103d034f3c000f0101450000031451450c500400010014114e4003d00104104103d034f3ce00e35e24a00c29040041040f40d3c924024964940028940a2901903d024f3c900929938500f3c510d38410d38510f3c010d4c030024714920a3081c21491cf00801145000c3cd28c3cd28c3cd28c3c03c064020000000000000000000000000f02400d00000000000000000000000018034000024000000000000000000900000945001140000000000000000f3c03cdb0004000940000000000000f00000301030b00e01040000000000d3c004004040c04018501040000001034030b00035040b00a41001040000f4003c02803c840c3802c841040041001034f1880061122c00040d041041040f40d3cb08028240a1c00082504104103d034600a00819004400b2c041041040f40d3c514004144400000020800d20834d34d10400010d1500071501c740540f4053cf1401475873403cf40f2101c71473453cf00f21601000f1c53c73d01cf1c53c73c01c059140015040515034520f34720f00f01610000000000000000000000000000310034000000000000000000000000d00d3000110000000000000000003c000d4513804460000000000000003cf00c35145000041000000000000038f0003cd94514014500514000000000000500508545001121001040000f40014e3c01494501804461500104103c034a28f00535128a01140d41001040040d3083c01c644800000820720610820820520000720810d00010641041040f40d2c33c02ca4000802090104104103d034820600001000000000c34030d34d30d3400000403424000c24030d00903d008f3c20020d208200d34d2cb2c000008208d3402cb3403402c208d0cd3422c008b0cf00300f1d00053cd0c53cd0c53cd0c53c03c04870000000000000000000000000001c72800000000000000000000000000ca2830000c00000000000000000000000c314500334000000000000000d34034d3471c01c01c700000000000700700718740500f40041000000040500f0c034240c2002502080104103c03073c70073500000071c71c70071c00800471c01c71cb0002d02d04104103d01c93c500b11040000004241041040f40d00b3c03cd4000000c200514514514514504100000500000100f3c03cf3cf3cd3c00000003cf0003cf0003cf0003cf0003cf00034f00f00f0003c03cf00f0003c03c00003c820000000000000000000000000f00f00c00000000000000000000000018030300000000000000000000000000018614e00b2800000000000000021003803802c00802c000000000020b00b0012cb45001140041000000040d00f3c03cd68104004104004100004100100000100131000b3d028041040f00d3c924024740338040741038041001034f34d00d0900000063d040c41040f38a0852c02ca40038000000e38e38e38e34e00e00e34e04200208041041040f3cd3ce38000040000000034d00d34d34d34d00000000d00000000d00034d34d30034d00000034d34034d34000d00000d34034d00000d00d00d00034034d00d00034034000034c30000c30000c30000c30000c00c00c34000000000000000000000000000d34100000000000000000000000000f2cf0000010000000000000000000400010401001000000000000000001040001040000002000000000000002400002442501804104004100003d000f3cf00f01038e00e38e38e00e38038d38e38000038f00004f3cf3cf3cf3cf34f3c000f34f00000c30030c30c30c30c3000000003000000002000082082080082000000081c70071c00001c00011c70071c00001c820000820000020700020700000800838e00000000000000000000000038d38000000000000000000000000000a00a00000e00000000000000000038000238024000928000000000000510000a00a1080080082000000000002002002002040001410051400000050001450051451040041040041000011000441001041030c00c30c30030c30c00c30c00030c300100b2cb2cb00b2c02ca2cb2c02ca2c10003cf3cf3cf3cf3cf30d3ce00e00f28a00000a28a28a28a28a00028028028000034d00d34d34d34d34d00000000d0000000082002082082082000000002002402492490090000002402490090092490002490002490002490002402402410000000000000000000000000000410400000000000000000000000000410480000000000000000000000000002081020061c00000000000000091c02492471800000800000000000031800071c70820010800020000000000020800820820c00c30c30030c30c00c30c30030c300000b2cb2cb00b2c02cb2cb2c02cb2c000028000a28a28a28a28a00a00000a00000000514014514514514000000014500014514014500000500014500014514500014500014500014500014014015040000000000000000000000000f2500020000000000000000000000000000850000c000000000000000000e00030e14d00d34000000000000000334010b3451401401400000000001450050041450c00030400030000000830030c00c30c104000104100104100004100100104138000038238e38e38e38d38e00038d38800000820820820820820020800000800000b0002cb2cb2cb2cb0c02c00002c00000001c70071c71c71c70000000071c70071c70001c00001c70071c00001c10400010400010400010400010010011c70071c00000000000000071001c71c30c00030c00000000000030c00030c300000000000208208208008208000208000000000514514514514514500000500000000104004104104104000000004000004104104100000000004100104144000000000000000000000000000d4420000000000000000000000000020822490051000000000000000092402492461800061800000000000061800061860000010400000000000400010400410400000000092492492492492430000090000000041001041041041000000001001001040040040001001001040040041040000041000041000041000001001092402492490091c92402492490092491400051451450051401451451400051470001c71c71c71c71c71c71c00070070000000001041041041041041000001092402492490092492402492490092490000001c71c71c71c71c71c71c01c71c0040000001041041041041001001041000004100104104104104100000000100000000000000000000000000000000
  weights := 0x110010000000110010001000100010001000100010000f0010000d000f000f000f0000000f000d
  losses := 0x0
  rows := 0x2300200022001a001700130010000e0009000a0006000800020005000000000000000000000000
  cols := 0x2300200022001a001700130010000e0009000a0006000800020005000000000000000000000000
  lefts := 0xd600ea014000d200fe0162014e017c0176045c
  rights := 0x6c004c007e0064006e0072004e007e00100000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_2_0 : Receipt 20 T20_2_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_3_0 : Table where
  a := 3
  tag := 0
  many := true
  shift := 246
  width := 7
  arity := 4
  slotBits := 9
  indexBits := 8
  handles := 0xd4d3d200d1d0cfcecdcccbcac9c8c7c6000dc5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4000db3b2b1b0afaeadacabaaa9a800a7a6a5a4a300a20da1a09f9e9d9c9b9a99989796959493929100908f8e8d8c8b8a898887868584838281807f7e000d7d7c7b7a79787776757400737271706f6e6d00006c6b6a690068670066656463626100605f5e000d5d5c5b5a00595857565554535251504f4e4d000d4c004b4a4900004847464500444342000041000d403f3e003d3c3b003a39383736350034003300323100302f2e002d2c2b2a002928270000002600252423222100201f0000001e1d1c1b0000001a0000000000191817000000000016151400000000000d1300001211001000000000000f0e00000000000d000000000000000000000000000000000000000000000000000000000c090b00010000000000000000000000000000000a09080706000000000000000000000000000000050004030200000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000
  slots := 0x17b00000016700003195300003173f00003152b000000000000031103000030eef000030cdb000030ac700003048b00003027700000017d00000017a00002f36600002f15200002ef3e00002ed2a00002eb1600002e90200002e6ee00002e4da00002e2c600002e0b200000016f00002dc8a00000016d00000016b00000016a00000016500002c95100002c73d00002c52900002c31500002c10100003075f00002bcd900002ff5d00002b8b1000000159000000157000000156000000150000029f3c000029d28c253628b30000299000060296ec0000294d80000292c40000290b000002b14700000014600000014500000014400000014100000013b0000275270000273130000270ff000026eeb00002d336000026ac30000268af00002669b00002648700000013000000012f00000012e00000012d00000012600002fd2500002d9240000246ea0000244d60000242c2000000142000023e9a000023c8600000011c00000011900002b7110000220fd000000155000021cd500002630d0000218ad00002169900002370a0000001090000001070000001060000000fc0000286fb00001f4d400001f2c000001f0ac0000000f700001ec840000000f50000000f40000000f30000000f20000000e7000023ae600001cabf0000000e40000001050000000e20000000e10000000e00000000dd0000234d200001a2be0000000d00000000cf0000000ce0000000cd00000005a0000196460000000320000000c90000000bd0000000f10000000bb0000000ba0000000b90000000590000000450000000b50000000a80000000a70000000a60000000a50000000580000000440000000300000000930000000920000000910000000a100000004300000002f00000007e00000007d00000005600000004200000002e00000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0xf9f00000000000000000000000000000000f803e000000000000000000000000000000f80007c000000000000000000000000007c0000000f80000000000000000000000007c000000001f000000000000000000000007c00000000003e0000000000000000000007c0000000000007c00000000000000000007c00000000000000f8000000000000000007c0000000000000001f00000000000000007c000000000000000003e000000000000007c00000000000000000007c0000000000007c000000000000000000000f9f0000000007c00000000000000000000003e007c000007c0000000000000000000000007c0002800880000000000000000000000000128f9f00000000000000000000000000003e7cf9f00a00000000000000000000000003e00f28007d400000000000000000000000007cf80a8480280088000000000000000003e00f80093429f000111f000000000000003e7c0003e766863ca00223e7c00000000003e7cf803e004a80061400007cf9f00000003e7ce00007c5807600e28008801f3e7c0003e7cf803e00f803ec801d500111f007cf9f267cf803e7c01f2e019162ca00223e7c01f3e7cf803e7cf803e58bc30001400447cf9f3e7cf9f3e7cf9f007c009587cf800088f9f3e7c01f3e7cf9f3e00f9f3f04c8f50000193e7cf9f3e7cf9f207c01f1e41c1f3e800203e7cf9f3e7cf9f3e7cf803e7cfbf3870e804470e1c3e7cf9f347cf9f0074e9d7800f9f0088f9f3e7cf9c3e7cf9f3e00f9f00fcf804000f9f3e7cf9f3e7cf9f3e7c01f007df9338800192e7cc19307cf19327cf003e78cb8007c0000000000000000000000000000f813e7cfa80000000000000000000000000f9f3ea00012c0000000000000000000000001f2402a1600340160000000000000000009000000b162670000447c00000000000000f9f000001f7c7c10b007cf9f00000000000f9f3e001022c7c29f1c0001f3e7c0000000f9f3e00005187a09f3e7c01f007cf9f0000f9f3e00f803e7cf9f2a7cf00447c01f3e7cf9f3e00f9f0054f968e0068d0034680003468d1a0068d1a0068d003400f2e0111f3e7cf9f3e7cf9f3e7c00e3e6dd0c1a0000f162cf9f2a7cf9f244c900184061f3a7cf803e7cf9f3e7cf9f3e7cf9f007cf9f7c3841800603870e38f0e1c38f9f3e00418309801f3e0111f3e7cf9f387cf9f3e7c01f3e01f1f007c01f3e7cf9f3e7cf9f3e7cf803e00fbe3c78900247cf11247cf11247cf110078f92607c0000000000000000000000000000000007cf9e2200000000000000000000000000187cf803ea00000000000000000000000003e7c06a3e00c8044000000000000000001f007c01f447cd800088f800000000000001f3e0001f3e88919440111f3e00000000001f3e7c01e327d11f06200003e7cf80000001f3e7c000001cf9f3e58f803e00f803e0001f3e7c01f007cc1f3e7c7160080f803e7cf9f3e7c01f3e0069f3e80f853a0111f3e00f9f3e7c01f3e7c01f0a7d20038200223e7cf9f3e7cf9f3e7cf800a00fa220400001240810200081020000000040300207cf280000f9f3e7cf9f3e7cf963e00f9f3cf8b1f2c00b1f3e7ca9f3e54f9f3e480153e55a9f2a580222a58a953e7cf923e7cf802a58ab50000f8032587960c1860f2c3cf9f00587804a5401e0078a953e54f9e2a78a913e00f802ad0f9f2a00f9f2c58f9f2c54f9f2c5401f3e59a9b00000000000000000000000000000000d9b1a7c0000000000000000000000000000f9b3e24f9a0000000000000000000000000f9f0e7c01f1c000000000000000000000000003e00f9f00a0022000000000000000000f803e00fa8007c000407c00000000000000f9f0000f804000f8d0014f9f00000000000f9f040009f367ce9f3e0001f3e7c0000000d9f3e000003e6cf973e7c01f007cf9f0000f883e00b803e7ce9f0c0c3000c180060c180000a0000000000060c20fa30078f9f007cf9f3e00f9f3e00d1f109c01a1a00c1f3e7cf9f3e7cf9b3e10004225cf8018000163e7cf9f3e7cf9f3e7c9802a2401f1c38700005cf9f3e7cf9f3e7cf9f00587005a34f80000091f3e48912007cf9f1a0000c187cf8d1c0110d1c3469f3e7c59f3e7c00d1c356801a7c0223e38f8e1a2c71f1a7cf803e3802d1c00f803e3871f1c7cf8d3e3871f007c00d5a7cf8d007cf8e1c7cf8e1c7cf8e1c00f9f1cb4c8000000000000000000000000000000008c8c04a00000000000000000000000003e7c028000d400000000000000000000000007c000507c0280004000000000000000000000f803ea0f9f000111f000000000000000e7c0003e7e80800200080020000000000010204001020408040810000081020000000000000000040820410b1f003c01f3e7c0003e7c6001200f863e7c0113e00f83007cf9f3e7cf80060c01f0644f95007c01f1a7c01f3e7cf803e24a003e28f9f264c0001628f9f3e7cf9f3e7c58b007c9943e00008000001f3e7cf9f3e7cf8d1a00f80007c3050c000183c64c9e3064c1e3c180050a00f081024022102441f3e7cf853e7cf801024428000090024484920000000120091200484802448012001800624489120c1830624009000c6001f500049f3e2449f3e2449f3e240083e7d4180200000000000000000000000000007cb360070e000000000000000000000000070e09380028500000000000000000000000000050014e803400e8000000000000000007401d0010e93244c013264c0000000000182c680243c9930e7c580002811f00000003e7cf800068f873e1cf9f003c6003e7cf9f3e7c0162000f9f1a7c0001a0068d000068d1a34000003400d1a30680186c01f3048f9f3e7cf9f2664900240cf9f3a080003e70f9f3e7cf9f3e7411d00700023e0001500004951a54a952a54a801a006001054000000001f3e7cf9f3e7cf9f3e000000000f80007c01f3e00f80000001f007cf803e0001f0000f803e0001f007cf803e0001f007c0003e00a140000a140000a140000a1400000142850f870000000000000000000000000000267cf990064000000000000000000000000324c099006cf800000000000000000000000078b803e080080088000000000000000003e00f800688c003800e143800000000000000700040060e1f3ea00003e7cf80000001f3e7c0003e7cfa812244801200489120000912240000020009123cf9f007cf801e7cf9f3e6c00f3e0041f1e7c5093e00f953e00f9f3e7c01f287c01f2854f803e7801f2e54f9f3e7cf952c54f800004f9f007c0003e7cf9f3e7cf9f3e7cf80007c0003e18006000031f3e7cf9f3e60f983e00c00007c000000001c3870e1c3870e1c38000000000e00000001c320001c3870e000470e00000001c0000e00387001c00000003800e1c0070000380001c00700003800e1c00700003800e000070c9900000193200019320001932000193200c9f0600000000000000000000000000007c01f00204000000000000000000000000000300101c0070008000000000000000000e00000041cd88000099b0000000000000036580003200d983e8c022007cf9f0000f9f3e00f803e3cfa30c183000c180060c003060c0000300180060c1c387001c386001c3870e003800e00300001c01f0000f9f3e7cf9f3e7c51f3e7c0003e7cf800000000366cd9b366cd9b366cd80000001b000000000489120048912244890000009002400000004801200489122400900240000000480122400912000091200009120000000244891f04000000000000000000000000000020f9f12004800000000000000000000000024009120089100000000000000000000000008800044d8e000011b00000000000000366c0003638d92002001224480000000000242070000008921e00400000078f0000000063c780003c00f1e3060c0020600183060c183000c180060c1830c003000c183000c18306001830600180060c003e0001f3e7cf9f3e7cf9e3e7cf80007cf9f00000002a00a952a54a952a54a9500540152a00000000001b366cd9b366cd9b3600d80006c0120000012244891224009122400000000090000140050a00280000000500142800a0000500489000048900004890000489000048900245400000000000000000000000000000002a544080000000000000000000000000000102040032280000000000000000000000000064019080020008000000000000000000000100040824a800008880000000000000151600015005450a1200009002800000005001400000142851830600180060c180000c183000c003060c180c183000c180060c183060c0030000183060c0001a0068d110068d1a3400d1a3400d1a346878000000001e3c78f1e3c78f003c00f1e3c78000580000058b162c58b162c00b002c000160034000003468d1a346801a3468000000001a34680000068d000068d000068d000000d1a346000000000000000000000000000000000061f3e00000000000000000000000000007cb1f20408000000000000000000000000040004200011f0000000000000000000000000c9f007cd00340050000000000000000006801a001cd0c18300030c3000000000001814600183000c1200480001c4800000000122448000244801200c800064c993264c993264c993200019326478f000078f1e3c78f1e3c78f000000f000078000540000054a952a54a952a00a802a000150000000003060c183060c18306000000000180010200081000008100000810000001020008600180060000000000000000003000a003060b160000b16000000000000002c580002c58b04081000408000000000000081020008102040000000142850a142850a142850a002800014000000000b162c58b162c58b162c0000000580000000004081000408102040800000080020a3c000000000000000000000000000078f1e2000800200000000000000000000004001020891000089100000000000000224400022448860c180000c00000000000600180000c1830600009000048912244889224480120000000240000000004891224489122448900000000024f800000000000000000000000000000007cf92244801224009122448912004890024489120030600183060c183060c183060c000000c183468d00346801a3468d1a3400d1a0068d1a346801a0068d1a0068d1a3400d1a3400d0034680000000c183000c183030c1830600183060c0408000000810204081020408000000810004000090000009122448912244801200480002491224000120048912244890024480122448900000000c183060c183060c1830600183060c000000004081020408102040810200080000400009000048912244891224480120000000240000000000122448912244891224009000048000000000000000000000000000000000000
  weights := 0x1f001f002800000022001f001f001f001f001f001f001f001f001f001f001f0000001f001f001f
  losses := 0x0
  rows := 0x4c0040003f0036002e00290020001d00130013000e000d0003000a000000000000000000000000
  cols := 0x4c0040003f0036002e00290020001d00130013000e000d0003000a000000000000000000000000
  lefts := 0x256018602de01be0170038403b2028e030608e8
  rights := 0xa400f600dc00da009e00a800f6003400000026

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_3_0 : Receipt 20 T20_3_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_4_0 : Table where
  a := 4
  tag := 0
  many := true
  shift := 234
  width := 7
  arity := 4
  slotBits := 9
  indexBits := 8
  handles := 0xc9c8c7c600c5c4c3c2c1c0bfbebdbc0011bbbab9b8b7b6b5b4b3b2b1b0afaead9bacab00aaa9a8a7a6a5a4a3a2a1a09f9e009d9c9b9a9900119897969594939291908f8e8d8c8b8a89888700868584838281807f7e007d7c7b7a7978777675001174737271706f6e6d6c6b6a6968676665646300116261605f005e5d005c5b5a5958570056553900115453525100504f4e4d4c4b4a4948474645440000434200414000003f3e3d3c003b2d3a000039001138373600353433003231302f2e2d00002c2b00112a0029282700262524230016152200002120001f1e1d1c1b001a1900180017161514000013000000000000001200000000000000000000000000001110000f0e0d000c00000000000b0a0000000900080000000000000000000000000000000000000000000000000000000706030500010000000000000000000000000000000403020001000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x17b00000016700000015300003173f00003152b000031317000031103000000000000030cdb000030ac700003048b00003027700000017d00000017a00002f36600002f15200002ef3e00002ed2a00002eb1600002e90200002e6ee00002e4da00002e2c600002e0b200000016f00002dc8a00000016d00000016b00000016a00000016500002c95100002c73d00002c52900002c31500002c1010060ebeed00002bcd900002ff5d00002b8b1000000159000000157000000156000000150000029f3c000029d28c253628b300002990000003014b0000294d80000292c40000290b000002b147000028c8800000014500000014400000014100000013b0000275270000273130000270ff000026eeb000000169000026ac30000268af00000013300002648700000013000000012f00000012e00000012d00000012600002fd2500002d9240000246ea0000244d60000242c2000028520000023e9a000023c8600000011c00000011900002b7110000220fd000000155000021cd500002630d0000218ad00000010b00002370a0000001090000001070000001060000000fc0000286fb00001f4d400001f2c000001f0ac0000000f700001ec840000000f50000000f40000000f30000000f20000000e7000023ae600001cabf0000000e40000001050000000e20000000e100001c05b0000000dd0000234d200001a2be00001a0aa0000000cf0000000ce0000000cd00000005a0000000460000000ca0000000c90000000bd0000000f10000000bb0000000ba0000000b90000000590000000450000000b50000000a80000000a70000000a60000000a50000000580000000440000000a20000000000000000b600000000000000000000000000000000000000000007e00000007d00000005600000004200000002e000000079000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x7cf80000000000000000000000000000000840210000000000000000000000000000007c0003e00000000000000000000000000007c000007c0000000000000000000000003e000000000f800000000000000000000003e00000000001f0000000000000000000003e0000000000003e00000000000000000003e000000000000007c000000000000000003e0000000000000000f80000000000000003e000000000000000001f3e0000000000003e00000000000000000007e0108000000003e0000000000000000000010000042000003e0000000000000000000000200000010803e000000000000000000000000403e84000000000000000000000000000109f42000210000000000000000000000000f840084f924284000000000000000000000f9f143d0801c8508000000000000000000001f3e8404b20010a1007c00000000000000f803e7c00586010804200f9f00000000000f9f002800600fc189420001f3e7c0000000f9f3e0001f060df0600850803e7cf9f0000f9f3e7c01f3e000212a850a10000f9f3e7cf9f3e7c0003e7cd959064ca14200f803e7cf9f3e7c01f007cf8202b4380428401f3e00f9f3e7c01f3e00f9f000151f007cf803e7cf9f3e7cf9f3e7c01f3e84fbf3485080007cf9f3e7cf9f3e7cf803e7ce1f807cf9f3e0059f3e7cf9f3e7cf9f007cf9f3efc0172e5c0172e5cb9f3e7cf9f3e00f972e01b9f3e850803e7ce9f3e7cf9f3e7c01f3e7c03f3a8509d007cf9f3e7cf9f3e7cf803a7d09f7e5400000000000000000000000000000002a54fa10000000000000000000000000000387d09f42840000000000000000000000003e84fa13e1c2a10000000000000000000003e7441a420008102000000000000000000000040010004f80428401f000000000000003e00f80003e1911600f803e7c00000000003e7c01f002cf9f2c1c900007cf9f00000003e7cf8000183918474f9f3e00f9f3e7c000007cf9f007ce9f3a7c58042840003e7cf9f3e7cf9f0000f80007d8000028500140000a142800a002800a142850a3284da1007cf803e7cf9f007cf803e7d0998a3c01f220078f3e7cf9f3e7cf8f00007161e7cf9f3e7c01f3e7cf9f3e7cf9f3e00f9f3e7df803254800060438c0e2c8103a7c01432240213e00fa1007cf9f3e74f9f3e7cf803e7c01f7e7cfa13e00f9f3e7cf9f3e7cf9f007cf9f00fc8a142440133e7c9933e7c9933e00893427d9001e00000000000000000000000000005c8560068d800000000000000000000000008c85ac7d0a1420000000000000000000007cfa13fc40172c2c000000000000000000000b850200b8000000003e00000000000000740140c0089f126001f007cf800000000007cf802e00d863e000090000f9f3e00000007cf9f00000003e7c00c183000c1830000003060c180060c183061e2034680007cf9f3e7c01f3e0000c1840b9f243d099007c01f3e7cf9f3e00f801a7c78d42580040400f9f007cf9f3e00f9f00000000a7cb8018440172e5c917263878200005862e00b8d1a3c0003e7cf9f3e7cf9f3e7400d1a346ad3264c99007cf9f3e64f9f3e7cf803264c9f7000c993200c993e64f9f3e7cf9f007cc9900e0780224400f1e3c00e003c78f3e00f8f003cf962684980264c99f264c986264c01f3e4c0262e850970064f9f3264f9f3264f802e6509f700400000000000000000000000000000000004f930000000000000000000000000000007cf9f3e7c0000000000000000000000003e7c01f3e245160000000000000000000000e68f9f3e010a1420000000000000000000007cfa10084f80360001f000000000000003e00c0b007cf9f20008003e7c00000000003e7c00e0060f9f3c58000007cf9f00000003e7cf80006401f3e7cf9f3e00f9f3e7c0003e7cf9f0074e9f3e7cf9d3a7401f007cf9f3e7cf803e00e1f2a5da9f24440003e7c01f3e7cf803e7c0001a38f9f3e00621007cf9f3e7cf9f3e7c6003e2908c58040810000f9f3e7cf9f3e7cf9f007c081028458000000143e50a0b287cf9f3e0000b1650f8018210801830f9f3e7c51f3e7c00c183002c1800fa10030f8c1828c9f187cf80243000c587c6213e00f8c187c61f3e30f8c007cf9f00b0521420000c3e7c60c3e7c60c3e0051f423160f42000000000000000000000000000084ca10084000000000000000000000000007d090427d0a14200000000000000000000028ca11c840210c84000000000000000000000394420109f00850803e000000000000007c01f3e00fcc08100040010000000000000102000800204081c38700003870e00000000000000003870e1cd1f3e600063e7cf80007cf9f0c003063e64f923e58f80007cf9f3e7cf9f3e0001a267c71f187c70e007c01f3e7cf9f3e00c8018309803e24600180060c000060c180060c000000c0030c8034180063e7cf9f3e7cf9f0c002193e64f800050000247cf9f3e7cf9f3e2c01b0e0001f3018280007cc183064318327cf800c183053e003060c003063e7cf9f3e7cf9f0018306009808010200080c1800000000811000408001841f0068c803e6431e0018c81326401e3e1801f08850840018f9f0c18f9f0c18f80081909f4c7c000000000000000000000000000001a3e7c7162c000000000000000000000000162c00b051020080000000000000000000008101440800408100000000000000000000002040480203c7801e0078f0000000000000f003c00b1e3cd0e3e0000f0e7c0000000f9f060001f0c6cf92347ca000030f9f3e00f9f180001b3e6861f160058b002c00b162c5800000000162c00b1630a0a1800f96007cf9f3e00993004c514267c0003e000003e7cf9f3e7cf9f3e0001f3e7cf8000600000c64c9d3a74e9d3a100172e1021d0000000007cf9f3e7cf9f3e7cf8000000003e0001f3e00f9f00000000000f9f007cf80007cf9f3e7c0003e00f9f007c0003e00f9f0000f9c2e000000000000000000000000000074d9d12647000000000000000000000000064c8d327d097420000000000000000000007cfa1008400b4284000000000000000000000f8542010842600e00205c0000000000007001c006821c3e85080007cf9f00000003e7cf80007d09f423c78f1e0078f1e3c0001e3c780000078f1e3cb96327c0003a7cf9f3e7c78a0000f962c5cf87127cf803e00f9f3e7cf96005801f3e60b1f2c24389007cf803e7cf9f00580001258c163e0001c380001c3870e1c3870e1c000001c38701803c0001c387cf9f3e7ce1f0200f830600f9c00000003870e1c0000e1c38700000000e1c0000000005881c0070e1c38185803800000380001c3800e1c00000000000e1c0070e000070e00387001c3800e00007001c3800e1c0000e0032640000064c800064c8000640000064c993284000000000000000000000000000109f60040810000000000000000000000000081020400102040000000000000000000000810200085000440032000000000000006401932002991c850a1007cf9f3e0001f3e7cf803e1d09f42183060c000060c183060c1800000183000c1800032640190064c993264c803200c993264c9f3e7cf803e7c01f3e7cf803e7c000000001f0000c800000c993264c99326400032640003200000000030810004081020100002000000200132600000264c000264c0002600013260098a0000000000000000000000000000001450a2884000000000000000000000000007d0804204813260000000000000000000004c990104c680140401900000000000000320020b0044c8c0c00680264c0000000000264c00300189930e2c380003c10000000001e3c78000245871e003060c000060c043060c1830000040060c188912244011004489122448802200511000088000006801a3400d1a346801a3400d1a3400d00000000000993264c993264c980264c993260001900000193264c993264c800060c8000640000000013264c980264c9932600000004c993004c980264c0130000980264c0132600013004c980000099300005930e00580004c9802618380000000000000000000000000001e3c78692001c0000000000000000000009002448900060c180000000000000000000003000c0032600993000000000000000000300264c0132624481000000900000000024489000000912243060c180060c1830000183060c003060c1830d1a34680003468d1a3468d1a0000d1a3468d3264c9900640193264c993200c8032640003230000000060c1830600183060c000000000303000c1800600003000c1800600003060c003001830000003060000306000030000003060c20000000000000000000000000000000010206108000000000000000000000000000213e843000c0000000000000000000000000000183084274f0000000000000000000001f3e84d21003c8190000000000000000000003248900323060018000090000000000060c003000c1830489120000000240000000489120000912244912244880004489122448912200011224489100000000064c803264c990064c803264c99323000c180000c183060c1830600000000c18300002600013264c993264c993000098000009800000000183060c183060c1830000000000c180060c0030000180060c0004000183060018180060c003000000000000000600183000c18f800000000000000000000000000000007cf840000000000000000000000000000001000422448910000000000000000000002244891220089122000000000000000000000008910044600183000c00000000000000180020c0030603060c000060c0000000003000c000060c1830000000000060c183060c18306001830000181800000003060c183000c18306000000000180060c000000c180000c180000c000060c0030c0000000000000000000000000000000060c142850a002850a140000a1428500142850a144c9932600013264c193264c980004c993264c60c180000c180060c183000c18000000030613264c980004c993264c9932600013264c993183060c003000c183060c18006001830000183000c000060c003060c180060c0000600183000000000060c183060c183060c00300000030000000000000000000000000000000000000
  weights := 0x1f0021002100210000001f001f001f001f001f001f001f001f001f001f0000001f001f0021001f
  losses := 0x0
  rows := 0x4c004000400039002d00270020001d00140014000d000d00000007000000000000000000000000
  cols := 0x4c004000400039002d00270020001d00140014000d000d00000007000000000000000000000000
  lefts := 0x21c021a02ca01fa01dc03c002d6020e030008d8
  rights := 0xb200ea00bc00ac00a800ea00640000001c002c

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_4_0 : Receipt 20 T20_4_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_5_0 : Table where
  a := 5
  tag := 0
  many := true
  shift := 274
  width := 7
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xd1d0cfcecd00cccbcac9c8c7c6c50017c4c3c2c1c0bfbebdbcbbbab9b8b7b6a4a3b500b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a20017a1a09f9e9d9c9b9a99989796959493929190004f8f008e8d8c8b8a8900888786858483828180007f4f7e7d7c7b7a00797877767574737271706f006e6d6c6b6a006968006766656463620061600000175f5e5d5c005b5a5958575655545352515000004f4e00004d4c00004b4a494847464544004342001741403f003e3d3c3b3a39383736000035340000003300323130002f002e2d2c2b2a000000290000002800272600252400232221201f00001e1d0000000000001c1b00000000001a1900000000180000171600151413001200000000001100000010000000000f00000000000e00090d0c0b00000000000000000000000000000a03090807060000000000000000000000000000000005000401000000000000000000000000000000000000000000000000000000000000000000000003020000010000000000000000000000000000000000000000000000000000
  slots := 0x17b00002ce000054c00009f803152b006262e00c440c0187778030cdb000000000c122c0000c0800017d00002f400bcd980178a9002ef3e005da5400bac58017481002e6ee005c9b400b8b18017059000016f005b91400005b40000b5800016a00002ca00b25440000b1802c529005862a00b04040183af802bcd9005feba000057001593a800015700002ac0000540014f9e0029d28c25362800a64000180a580294d8005258800a42c00158a38028c88000028a00005100000a0800013b004ea4e009cc4c01387f8026eeb005a6b4009ab0c013457802669b004c90e00004c0000097800012e000025a0000498017e92800016c0048dd4009135801216100285200047d34008f21800008e00001190056e2200883f40000aa8021cd5004c61a00862b4000085802370a0000212000041c00008300000fc0050df6007d35000f960001f0ac00001ee007b21000007a80000f400001e600003c8000073c75ccd300001ca000039000007180000e200384de007016c00006e80234d2003457c00682a800006780000ce00001bc000016800006580000ca000003c00002f400bc5480000bb000017400001b400002c8000045000003a00002a000a74a00000a600000d8000016000005180000a2000012600002d800003580000570000086000023800003f000006a00000ac000010800003d000001a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x9528000000000000000000000000000000080020000000000000000000000000000000800004000000000000000000000000000007c000007c000000000000000000000000007c0000000f800000000000000000000003e00000000001f0000000000000000000003e0000000000003e00000000000000000003e000000000000007d300000000000000003e00000000000000022803e0000000000003e000000000000000003e0000e8000000003a000000000000000000076000003e000003e000000000000000000000f80000000f803e00000000000000000000001f263e0000000000000000000000000000812a61e44e800000000000000000000000080d9c409891d3c0000000000000000000007d00622993163a7cf8000000000000000007cfa0005d3003e74f9f000000000000000000f9f408003c0a00e9f3e00f800000000007c01f3e8000576300003e7c01f3e00000007cf803e7c0012ae4e9b3a00f803e7ce80007cf9f007c02030763a62a74f80007cf9d3e7cf9f3e0001f4040ec00008e9f3e00f9f3a7cf9f3e7c01f3e81017401c01d3e7c0003e74f9f3e7c0003e7d000049c01e3a7cf803e7ce9f3e7cf9f007cfa040920203e00f9f007cf9d3e7cf9f3e00f9f4080fbf007ce9f0000f9f3a7cf9f3e7c01f3e7d0007c8001d3e7c01f3e74e9f3e7cf803e7d0003ef8c1f3a58c003468d1a3468d1a0064a9c4065aa3000000000000000000000000000000011a32c3400000000000000000000000000002092c4cf9d00000000000000000000000010204080f803a7c000000000000000000000f9f0034f9f3c70f9f000000000000000000f9f3e7cf9f007059f3e000000000000000001f3e18000787401d3e7c01f00000000000f803e7c8002a7d184007cf803e7c0000000f9f007cf800095c1f3e7401f007cf9d0000f803e00f803e7cf9f4c2489f0000f9f3a7cf9f3e7c0003e7859576009002448012240091224489002448912004931f3a7cf80007ce9f3e7cf80007cfa04096500244ca87007cf9d3e7cf982a00a9424812a8000000400002040610204081000008100000800891220001f3e74f9f3e7cf803e4489300c4e000868f00060c105060c01e0068e180028f1f3e00f9f007cf803e7cf9f3e00f9f007cfbe3e7ce9f3e00f9f3a7cf9f3e7c01f3e7c01f7c4089c36400103c747103c747001a3501f1ab400c000000000000000000000000000032527863e000000000000000000000000000280bd64c7ce9f0000000000000000000003e81025de7c005007c000000000000000003e00081187c01f0020f8000000000000000007c0003e00f920048e9f007c00000000000000f922800f9f0a000063e00f9f00000003e7c01f12001a54a2800a002800a14280001428500140050a142930900040003e7ce9f3e7cf9f00000820c953150074f1f007cf9d3e7cf9f3e00f8934012243e000033e0001f3a7cf9f3e0001f00000053e00d98080001b366cc9b366c080000c39b366c993004cf803e7ce9f3e7cf9f007c920264d9003060c00007cf9d3e7cf9f3e00f9830640373200c183e00f9f3a7cf9f307c01832600186e706003e7000c380048c3e706003e7000c38a081f3a7c800084081020408100040f90004109a3e74c1a007cf98307cf983000b174080b370020000000000000000000000000000100e8018f973e0000000000000000000007cf9f307d31f3a7cf8000000000000000007cfa04095300107409e000000000000000000800307801e1000002100040000000000020008100c0081020380041801f3e00000007cf8004080034284f0f14004003e7ce80007cf9f00200172e38f911828f9f007cf9d3e7cf9f3e0060c1a3499f222860a200001f3a7cf9f3e0000a14505913e00a12125001f3e74f9f3e7cf801634a8a3c7c000003c7803e7ce9f3e7cf9f003c7900000f80020000000084810408409120048200200091400e881000f883a1c51f3e7c01f14800084e7cf803e7c00810004083e7cf803e7c008109c41f3a7cf80147c41f3a20f87007cfa0002138a1074f8a007cf88107cf88100038740803a74c0000000000000000000000000000000004c981920000000000000000000000000d204a992803a5c000000000000000000000fa002952a62c00f0100000000000000000071f0e092a6007ce9f3e000000000000000001f3e81000900800200080020000000000010004081000408f9f3a00e803e7ce80007cf9f002401f3e7cf9f1a74c80007cf9d3e7cf9f3e0001f3e60f9f3e2ce1a3e00f9f3a7cf9f3e7c01936340133e3800000380001c3470e1c380001c0070e1c380072a14c003e7ce9f3e7cf9f005c4990e7cf830600588007cf9d3e7cf9f3e00b97320c1a2000c0830000b1a2a68d16325c01a0600280341801d081c01f26741863e70f8020190000890205002448008100000010205002448008104843a6cf9d0018e843e6c21d0600e9f3e002220c30e970c0031f3a1031f3a100030681003482c0000000000000000000000000000000162d01f00000000000000000000000000004081008200000000000000000000000000020408102654501000000000000000000000182ca862a74e9d3a58000000000000000002c58e9d387450014285000000000000000a002850a000051e3c00b060078f00000001e0c007860078f1e2c7ce94000079f3a7cf9f3e3c0001e7cf963e70e1c387001c2a70e1c2c58a802a70e00007049f0008b80007ce9f3e7cf800054a803e70f803e0001f007cf9d3e7cf9f3e0001f3e00f9f00000152a00d1a3468d1a346800408680003400000000001c3870e1c3870e00380000000700000070e00387000000700000070e003870e1c3870e00000001c3870e00000001c3800e1c347c0000000000000000000000000000f903e08d1d0000000000000000000000001020008101f3a60000000000000000000000aa0380101d2e74e99000000000000000000e9d3a7421d1000c8932000800000000006401032640073298f803e7c01f3e00000007cf803e7c0204a98102040010004081000000102000000204081183e74f800044f9d3e7cf9224000123e74c1f1054e973e00f973a7cf9f2a540152a7cb093e18f9d30600003074f9f3e6000030600010c7c00038000003870e1c3870e1c007001c3870e000000e1c007cf9d3e7cf9f3e001023e0001f00000000000d1a3468d1a346801a0000000340001a003801a2a680003430d000a00d000068d1a0068d0000000000068d1a0068d000000d1a3468d000000d1a34680000000d1a340001a4a0000000000000000000000000000000254a201800000000000000000000000000008102040f245cb8000000000000000005cb89105cb800000a82000000000000000000a950204015127ce803e00f9f3a0001f3e7c01f0058f9f3e1020408000040010204080420000100040810f80387cf803c7ce9f3e78f1e0078f86007cf800000e1c0000e1c3870e1c0000e1c387001c00009800000993264c993264c013004c993260000000000183060c183060c003060c00006000000000001e3c78f1e3c78f003c000000078000080000008002040010204001000000002004489122000000044891220000022440112200891000000d220001122000000000891004400a000000000000000000000000000020208002a2c00000000000000000000000004548150054e9d0000000000000000000003a74d003a008800c58000000000000000002c00088005878000287801e00000000000f003c781003c78d000000d0034000000000c1a0068d000c68d060c18006001830600003060c003000c183060408100000010204001020408000000810204e803a74e803a6ce9d3a74d9b0074e1d0074e902040810000081020408100000800000001000000142800a142850a1428500142800014280000000000193264c993264c803264c8000649000048900004800000489000048900004890f2448902000000f2448900000001224009124a70000000000000000000000000000000e5840f8000000000000000000000000543200280912240000000000000000000004891224489002600200000000000000000000283264c01312240080000008000000012240091200489120c18004000010600081020c180000c183060c0003a74e803a74e9d3a74e9d0074e9d3a74e802400012000091224489120000912004891200448802200891224489122440000034011220000000540152a54a952a54a802a00a8000544891224000000048912240000000489002449f3e0000000000000000000000000000811a30c7ce9c0000000000000000000003e810204050a1128380000000000000000028506142850480122438012000000000009002448900244870000387001c38000000070e00387001c3871a3460d000068d1a3468d1a340001a3468d1a0040810200081020408102040010004080020b802e5cb80005cb972e5cb80005c0170000b800408102000810204081020400000000010200000132600993264c993264c000004c000262c000162c0001600000162c000162c000162c00b162c580002c00b1600580002c58b000058b162c58b00000000000000000058b162c38b001c3870e00000000000000000070e1c3800e2c580162c000162c58b162c000160000b002c00408100000810204081020400000000810200040810200000000408102000000204001024c0000000000000000000000000000000254c1800000000000000000000000000000000c1860c1830000000000000000000000600183060f1e3c78f00000000000000000078f1e3c78f0020408100000000000000000008101c40010081000408000000000000000000408002040800000380001c3870e1c3870e000070e00007000e1c38700003800e1c00700003870e000071a34580000000000000000000000003468d1a081020008002040800004081000400102040800b162c580002c58b162c580002c58000005800008002000810204081020400100040010200000070e003870e1c3870e1c000001c0000e3870e003800e1c380001c387001c0070e1c3800e1c387001c3870e1c3870e003870e1c0070b160000b000058b162c58b0000580002c58b000800000001020408102040800004081020400000001c0070e1c3870e1c3800e00380001c0001c387001c3870e1c3870e003870e1c387000408002000810204081020400000040010224489120000912244891224480002448912243870e1c3800e1c3870e1c387001c387000038000001c0000e1c3870e1c3870000387000038000000000000000000000000000000000000
  weights := 0x26001f001d001f001f0000001f001f001d001f001f001f001f001f0000001f001f002000200025
  losses := 0x0
  rows := 0x4e003f003f003800280025001d001b00120013000f000c00030008000000000000000000000000
  cols := 0x4e003f003f003800280025001d001b00120013000f000c00030008000000000000000000000000
  lefts := 0x1fa0260029601fa02b402b002ca025003fc08e4
  rights := 0xc400ce01120096011200c0006c003e00620000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_5_0 : Receipt 20 T20_5_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_6_0 : Table where
  a := 6
  tag := 0
  many := true
  shift := 218
  width := 7
  arity := 4
  slotBits := 9
  indexBits := 8
  handles := 0x18d4d3d2d1d000cfcecdcccbca0038c9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b800b7b6b5b4b3b2b1b000afaeadacabaaa9a8a7a60038a5a4a3a2a1a09f9e9d9c9b9a9998979695940093920091908f8e8d8c008b8a8988878685848300388281807f7e7d007c7b7a7978777675747372000054007170006f6e006d006c6b6a690068676600386564636261605f005e5d5c5b5a5958575655005453000052510000504f4e4d004c4b4a493a4800384746450044434241403f3e3d3c00003b3a390038370036353400330032310000000000302f2e002d2c2b2a29002827002600252423220021201f00001e00001d1c1b00000000001a0000001900000018170016151400131211100f000e00000d0c0b00000000000a09000000000408070600000000000000000000000000000005040300020000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x17b00000016700000015300000013f00000012b000000189000031103000030eef000030cdb000030ac700003048b00000018100000017d00000017a00002f36600002f15200002ef3e00002ed2a00002eb1600002e90200002e6ee00002e4da00002e2c600002e0b200002de9e00002dc8a00000016d00000016b00000016a00000016500002c95100000016300002c52900000016100002c10100000000000002bcd900002ff5d00002b8b1000000159000000157000000156000000150000029f3c000029d28c253628b300002990000003014b0000294d80000292c40000290b000002b147000028c8800000014500000014400000014100000013b0000275270000273130000270ff000026eeb00002d35a000026ac30000268af00002669b00002648700000013000000012f00000012e00000012d00000012600002fd2500002d8fe0000246ea0000244d60000242c2000028520000023e9a000023c8600000011c00000011900002b7110000220fd000000155000021cd50000262730000218ad00002169900002370a0000001090000001070000001060000000fc00000014300001f4d400001f2c000001f0ac0000000f700001ec840000000f50000000f40000000f30000000f20000000e78eb99a6720000000e50000000e400000010500001c4830000000e10000000e00000000dd0000234d200001a2be00001a0aa0000000cf000019c820000000de00000005a0000000cb0000000ca0000000c90000000bd0000000f10000000df00000008100000006d0000000590000000b70000000b50000000a80000000a7000014c80000014a6c0000000580000000a30000000a20000000930000000b600000006b0000000a100000008f00000002f00000007e00000006a00000005600000007b00000007a000000079000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x880220000000000000000000000000000008400042000000000000000000000000000084000008400000000000000000000000000740000000e80000000000000000000000008400000000214c00000000000000000003c0000000000008801100000000000000003c00000000000001000003c0000000000003c0000000000000001e000000e0000000003c000000000000000003a00000003c000003c0000000000000000000780000000010803c000000000000000000000fd3220000000000000000000000000000448930c167800000000000000000000000042884a24c88f1c00000000000000000000042843834c8081e3878000000000000000003a850801e84b003c70f210000000000000042750a100250804478e1e420000000000000084ea1428803a2400f1c3c8401e00000003c0109d42840116c80d8038790803c780003c780213a8401b372cd1c3c00f210078f123c78f0042740212c762893c78e004200f1e3c78f1e008402142880ab1820f1c3c0001e3c78f1e3c0001d42844086078f9e38790803c78f1e3c780213a8509c38fc0003c70f1e0078f1e3c78f0042750a14401fa1007801e4200f1e3c78f1e0084ea142010bf264c012265801e3c78d1e3c010932600b93629909e38790803c78f1e3c780213a850a100fd31e3c70ca10078f1e3c78f0042750a13c89f9e445489e4200c993264c990074b153a74b332c0000000000000000000000000000000162c64b0000000000000000000000000000003064f1e3c0000000000000000000000001e3c78f1e0064e0000000000000000000001e3c0061e4284f1c3c000000000000000001d42850a1420059e1679080000000000000213a6801600840213c70f210000000000000042010a1420109f0064e1e4200f00000001e0084ea10000d333888a003c8401e3c78f1e3c0109d0079121883800e00007001c3800e1c3800e00387001c3909d3270f000078f1e3c78f0000750213a8a10d223458d2000f1e3c78f1e0040690224469e00002040000004081020408000000810200087801e00690803c78f1e3c780213484f003cf0d140070d1900408102a44a004274e803271726447821e4200d1e3c78d1e0078ea1427803c4c68f1c008401e3c68f1e3400f1d4284f1e787909018790802078f10207802118310a218b80000000000000000000000000000000347e80844100000000000000000000000000688ad54c88f1c0000000000000000000004285122da850900078000000000000000003a0109428847a10004f2100000000000000427450002010803e6ce1e420000000000000000ea1427c0214c0000c3c8401e00000003c0109d003c0224c3060018306001830000183000c183000c1830c8e0600f210078f1e3c78f0042740051c4d0a03878e004200f1e3c78f1e00840214270e3d3e000003c0001e3c78f1e3c0001d000001f3e3068d00103801a34688182400000006890a340002454f210078f1e3c78f004274a923a01a1800600154200f1e3c78f1e0084aa13000c36306001830840183c78a1e3c0109d30011186c9861e38790803c2060c10780213a8508c00a88003c7069e00046801a6c4802030a1e1a44f1e4260a9e4200c1e3c60c1e0084a954284ab6260000000000000000000000000000000132614880000000000000000000000000002225102011a700000000000000000000010801a350a64478e1e000000000000000000ea142891261e3c1110084000000000000010800084480420008b002c5800000000000000b162c08b002c4803c30ca100780000000f004234f9700590962c006962c00b160000b160058691004cb16204049c007801e3c78f1e3c00f00283468d3c3c78b12340003c78f1e3c78000223870f1e78015223c89e0078f1e3c78f003c0c68e1a00f00000078b1600f1e3c78f1e008081428740200600180008401e3c78f1e3c01080400c003421d1000e1d080107819e3c780213a1c0080e993223c70f21000c2080e10f0042750a10e013260878e00420049e0878e07002019e42791263c883833c840083c783883c0108406851044c3d1000000000000000000000000000022310931600000000000000000000000000211689f160078d0000000000000000000001742850a12e48e0b3c000000000000000001d4200c21429911e3879080000000000000213a850a2449800408100040000000000000008102040800211160029e3200f1e0000f1e002831d0078f1e3028f00307801e3c78f1e3c00d86007851e3c6071c3800f003c78f1e3c7801b003ca05207819000008000040810200c8000040600204081b2e1c8870c00f1e3c78f1e0008396185cb9e000048f122401e3c78f1e3c00a0e2850f003c000000000c802c58c993264019006418000642a200142a10030f010278f00425c28044151962c58b162c0000000000100058b162c140163e08f1c00740023208c990a002993274c863e7908504790800a78f050a7802104090a1048c10204000000000000000000000000000408120404ce13000000000000000000916405d0200044811224400000000000000890223c880228801b1c790803c0000000780191e4d0804488f9f1e00f120078f1e3c78f0024380143e7cf860c140140000f1e3c78f1e0000a183060f1e3c10d18347401e3c78f1e3c0001906141803c000020c1c1001a3468d1a3400b0e1458d0034000000001c0070e1c3870e003800e000000e1c0070e1c3800e00000001c0070e1c380001c3800e1c00700003800e1c000001c3870e00385cb80005cb80005cb80005c0170000b97005ca2200000000000000000000000000004441106441400000000000000000000000042883a20088f0f00000000000000000000042491004474e80201400000000000000000200449d167450a142850a00000000000000002850a14285001a0c68000000000000000002068d003400d4c00f1c3c8401e00000003c0109d42840224c68f110068f002278f1e3c440152200a9e347801e3c5401a006cf1e3c78b800000d1e3c00f1e3c00b9a0000f1e3c78f180000c00007831e0000f1c3c7801e3c78f1e3c00f1d00040003c000003400f003878f1e3c7801e067801e007800000000180060c183060c003000c000000c002c0000030000180000c180060c0000600183060c18306000000000003000c18306000030600183000c00006001830000003060c180060b970000b9700008970c008802e000172e00ba2000000000000000000000000000000011220c1800000000000000000000000000003060c405901c1c00000000000000000204080e1640a962e5c008000000000000002e5c1970610ba14200e1e4200f1e0000f1e0084ea100850a108102000810004081020400000840010204087801e3800f003c78f1e3c7801e000c0003c7801c0000e000070e1c3870c800070e003870e000000000000078f1e3c78f003c78f1e3c00f00000000044011224489122008802200000220088000448800044000220001122000110044891224489100000000000880224489100008912200011220001122000000044000224401118140000000000000000000000000000605182400900000000000000000000000001800024693347000000000000000000000109b263908e2e00b85060000000000000018b97065c197000870e00380000000000000070e1c301001c2c00c18101801800000003000c18306000e30183000c183000c1800000180060c180060c184080000408002040810204001020008102043468d1a006801a3468d1a3400d0034680003400012244800024489122448000244890000480002e00017005cb972e5cb802e5c0172e00b800000008000040810204080020400102000822008912244011000000022008912244000220001122448800044011220000000448912244891000089100008910000880220001122008a600000000000000000000000000000001126380c0000000000000000000000000000020401428000000000000000000000000000050a14a112800a000000000000000000506942850a0d240801206000000000000001891218489120e000070e1c00200000000e003870e0c0070e0c183000c180060c183060c0030600183060cc1830600180060c183060c003000c180000c0c183060c1800000000000c003060c180000c000060c1830000180060c000000c1830600183060000306000030600003000c000060c00306800000000000000000000000000000003469a34000000000000000000000000000068d1a08102000000000000000000000000000200081d11e38000000000000000000000850a2048891224488800000000000000000309122448900122448912000000000000002448912240090a00285081400000000000a002850a140050a2850a0028500142850a142800a14005001428a802a00a800054a952a54a8000080150054a800000000200081020408100040810204001000000000008002040810204001020400100040000000000800204081020400100040000004500142850a00280000000500142850a0000500002850a140000a0024500000400a142450a0a140000a140000a140000a0028000142800a1410000000000000000000000000000050a1468d1a3468000000000000000003468d1a3468a142850a14000000000000002850a142850a000c183060c00000000000000183060c180060000a0000000142850a142800a140050a14282800a14285001400000002800a142850000280000000000000000000000000000000011220e1c00000000000000000000000000000070e244890e00000000000000000000024485122468d1a3468000000000000000003468d083468c183060c18000000000000003060c180c60c0200081020400100000000000081020400102244801224480122400012240091224009122481020008100040810204080020400102040813264c9802600993264c993004c01326000131e3c0001e0000f1e3c78f1e0000f000078f1e000001c387001c3870e1c3800e000000e00383870e1c387000000000003800e1c3870000380001c3870e00007001c38000003870e1c0070e1c0000e1c0000a1c0800a00380001c3800e04081020400000000000000000020408102041020408100000000000000000408102040810912240090000489122448900004800000489001400500000050a142850a002800a002850a000070e1c0000e1c3870e1c0000000387001c8912200891004489122448802244011224488c0030600180060c183060c003000c180060c000000a140000a142850a140000a142850014000000e000000e1c3870e1c007001c387001c285001428000142850a142800000280001428000000000000000000000000000000000000
  weights := 0x260022001e001c001e00210000001e001e001e001e001e001e00000021001d0021002100220022
  losses := 0x0
  rows := 0x600040003d003700270024001d001900120012000d000b00060008000000000000000000000000
  cols := 0x600040003d003700270024001d001900120012000d000b00060008000000000000000000000000
  lefts := 0x15c0206029202a8027c02aa0266022c034208e4
  rights := 0xc000c600da00da00a000d4006e0040002a0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_6_0 : Receipt 20 T20_6_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_7_0 : Table where
  a := 7
  tag := 0
  many := true
  shift := 260
  width := 7
  arity := 4
  slotBits := 9
  indexBits := 8
  handles := 0xdad9d8d7d6d5d400d3d2d1d00017cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbe00bdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacab0017aaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a9900989796959493929190008f8e8d8c8b8a8988870017868584838281807f7e7d7c7b7a797877767500647473727100706f006e6d6c6b6a59006968670066656463620061605f5e5d5c5b5a595857565500175400005352000051504f4e004d4c4b4a494800174746450044434241403f3e3d3c00003b3a3900003800373635003433323100003000002f2e2d002c2b2a292800272600000025000000002423220000210000201f1e00001d001c1b001a001918000017160015141300120011100f000e0d000c0b0a00000000000908070000000605000000000000000000000000000000000004030200010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x17b00000016700000015300000013f00000012b000000117000031103000030eef000030cdb00000018500003048b00000000000000017d00000017a00002f36600002f15200002ef3e00002ed2a00002eb1600002e90200002e6ee00002e4da00002e2c600002e0b200002de9e00002dc8a00000016d00000016b00000016a00000016500002c95100002c73d00002c52900002c31500002c10100003075f00002bcd900002ff5d00002b8b1000000159000000157000000156000000150000029f3c000029d28c253628b300002990000003014b0000294d80000292c40000290b000002b147000028c8800000014500000014400000014100000013b0000275270000273130000270ff000026eeb00002d35a000026ac30000268af00002669b00002648700000013000000012f00000012e00000012d00000012600002fd2500002d9240000246ea0000244d60000242c2000028520000023e9a000023c8600000011c00000011900002b7110000220fd000000155000021cd5004c61a730000218ad00002169900002370a0000212710000001070000001060000000fc0000286fb00001f4d400001f2c000001f0ac0000000f700001ec840000000f50000000f40000000f30000000f20000000e78eb99a67200001cabf0000000e40000001050000000e20000000e10000000e00000000dd0000234d200001a2be0000000d0000019e96000019c820000000de00000005a0000000cb0000000ca0000000c90000000bd0000000f10000000df00001748100000006d0000000590000000b70000000b50000000a800000009400000008000000006c0000000580000000a30000000a20000000930000000b60000000910000000a100000008f00000008e00000007e00000007d00000005600000007b00000007a000000079000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x4a940000000000000000000000000000000440110000000000000000000000000000003e0001f000000000000000000000000000040000004000000000000000000000000000400000000810000000000000000000000003c000000001f004e00000000000000000003e00000000004600000200000000000001e000000000000007c000000074000000001e0000000000000000ec000000001e000001e000000000000000001e000000000007c01e00000000000000000003d409c00000000000000000000000000011254e5439f0000000000000000000000000f8f127c8803e8000000000000000000000101f163d020007d01d0000000000000000010203e006201e9cfa03a7800000000000000f20407d10e4e2d39f4074f1f00000000000f9e4080f88469c0213e80e9e3e00000000001f3c8101f0401b80007d01d3c7c01e0000f003e790203e001af16840203a78f803c78f1e007cf2040011117a3099f0074f1f0078f1e3c00f9e4000f8f24e048e3e8001e3e00f1e3c7801f3c0101f1231800467d01d007c01e3c78f003e00e203e780400000fa03a78f803c78f1e0074f1d407c01d7c810003e74f1f0078f1e3c00f9e407c02040f8e9d3600e9e3600f1e3c5401d3c8001d3a95da04e7d01d3c7801e3c78f003e790203e00fbe409cfa03a5cf803c78f1e007ce20407d11e7c74f172e74f170058b1e3600c1e385cc1e38d4e8000000000000000000000000000000074e8a4000000000000000000000000000004ce204094f80000000000000000000000007d1254a303004000000000000000000000080004008101f2c80e80000000000000000081017347500c2a0101d3c00000000000000790203c00d204080fa03a78f800000000007cf204064e20400131f4074f1f00000000000f9e4080fa200d8000122448912004800024009002448900244a00e0101d3c7c01e3c78f003e7902000711311e00780003c7801e3c00f003c78f003c00f1e6931f4000f1f0078f1e3c00f9e0080ea2410c00e0c502000c00f1e3c78011003cb892600f00001c180001c0070e001000e001870e00387408001e3a78f803c78f1e007cf1f3e010207c7c51f0008f010000000000001e3e00f9f3e7d0273e80e9e3a00f1d3a7801f3c8101f0079f203e7d01d3c7c01e3c78f003c790203e80f3e3a9c9893a789802478f120040f202440f20623938000000000000000000000000000172d549a03e0000000000000000000000001f3c96aa04e7d0000000000000000000000203e892ef40900003a0000000000000000020005911a4814d000e74f000000000000001e40002960a8089f3e5ce9e3e00000000001f3c00f9f347cf80407861d3c7c00000000003e790000070020180060018306001800000003060c183000c18811002a74f1f0078f1e3c00f9e4064022308900c3e00e9e3e00f1e3c7801f3c8001f02410892c20e003c7c01e3c78f003e780200c24629007001d3400f003c78f1e00780013c001803c000010074f1f0078f1e3c00f9e3e000802c7cc990060c9e3e00f1e3c7801f3c64c003265b99326401d3c7c01e3c78f0032610003264cb73090b982a78580182c586007cb983278004481d2114074012001c891220090e24608962290ea73440e9e3400f1e326401f3c60c9f3c61b8a0000000000000000000000000000000050a009c00000000000000000000000000011198e00408000000000000000000000000040810200023e8000000000000000000000100900290204e7d01d0000000000000000010203e892a702540003a7800000000000000f0338000003c60f173c54f1e00000000000f1e3c64c1b3c78012220039e3e00000000001f3c7c0002a00f9200749103c7801e0000f003c789132400f1e26389000878f003c78f1e0078f07001c50f3c4c80f1c00f1e0078f1e3c00f1e002868c1e7800e1a385803c00f1e3c7801e003c80f2400f00000088f227801e3c78f003c7868f1a0099e02000000058c002c58b180060c010000081302c58b0074f0b0078f1e060059e400058b4aa45273c80e9e3e00589102c01f3c8101e002548c4e7901d042c00c3c78f0012785a03e2cf29149cf821478f803c7858b007cf090c7d109524000000000000000000000000000000002ef49913e00000000000000000000000001442e19a187cc0000000000000000000001f3430f9f3c44fa000000000000000000001c087d1254a8139f4074f000000000000001e4080fa24a9c3870e1c3800e0000000000070e1c3870e1c380060c180000c00000000000400003040c0033e00c120610f803c0001e007c2060c7c01f3e78d803e7421f0078f1e3c00f84127c01f3e7c8121200e9e3c00f1e3c7801e3c7800a1a2cf030000000183000c18306001830008183060c006888b1000f003c78f1e00780031848a803c0000f1a3469e0078f1e3c00f0e2040800387800000001182e00b1830600182c000800400c200e1c01d3c1c0053c78f000e790000e1c3a50c5cb972e5c80000000000040b972e5c0062e2121f406c0050020e1c380039c0e80e0738903253e0031e3e0039e3c1c01f3c1839f3c1929400000000000000000000000000000068135001800000000000000000000000000183040c00400100000000000000000000000400800203870e043800000000000000000043870e1c3983060598306000000000001a608092c3cc180044f9f16484800000000006450a40789804034a003474b1e0078f1e3c0060b1a7801a24783800e003870c003870e140070a1c007001c388064ca80267801e3c78f002848015282841e0078c9a0000f003c78f1e0078000080ce803c000070a1830e003870e1c0070612204001c38f1e3c78e9e0000000000001e3c78f1e0000f000078f1d3c000003c78f00000001e3c78f1e306000030600000060c000060c000060c003080000000000000000000000000000000000810050000000000000000000000000000408102000000000000000000000000000000001020401c013000000000000000000000407c2a54a80a0d4054000000000000000000080f8d4080a95000088b2a00000000000626540011c54a804e7d01d3c7c00000000003e790203e880270e003870e003800e0000700003070e040070e78f002474d1e0078f1e3c0089036640193c781803c00a9e3c00f1e3c780172c6001e3478f1e0604d00307801e3c78f003260000347019e0078f1e0000f003c78f1e00780000000f003c00002006801e0078f1e3c00f1b3a0ce803c7800000000183000c18306001830000000000c1800000180c000003060000245cc000000c183060c18306000000000000060c18306000030000183060c000000c1830000000060c18306001830000183000c18000001830000183000c20440000000000000000000000000000891221a3408d18000000000000000000d1a346871a04c861a64c800000000000001932640190c644803e80e9e3e00f00007801f3c8101900350050a0028500140050a142800a1428500142850000c803460d003468d1a0064c1a0068d1a3400f1e3c00f1e0078f1e3c00f1e00780000078000346801a3400d1a346801a0000d000068d0000000002448012244890024480000000012240000024107000048912003821200000002400912244891200000000000912244890000480122448900000001224480000000912244890024480002448000244800024480002448012281800000000000000000000000000000142800f9f0000000000000000000000000f86067c0043e2800000000000000000000039f0034f821664000320000000000000064b0132083192448905001c080000000000489120448412240048d1a001810000000000068d0818689003410004081000400100000000104081020008101020000102040010204080020408000040813a00e803a74e003a74e9d0070d9d007401d3a000003c00f1e0078f1e3c00f1e0078f1e0078000220088022008912244011004401100008800000c9932640193264c8032640000000c9924489122448000000000000489122448000240091224480000000912240001200489002448012240001224009120000000244800024489132600000000000000000000000000004c993006802000000000000000000000040010144030c0c3060000000000000000003060c182c607952a54000000000000000000008a952a54a800e04387000400000000000e1c387021c0070a002850614200060000300142850a140050a0810004000020000000000010204080020408d003400d1a3400d1a346801a346801a0068d0000408002040010204080020000100000810003468d1a346800000000003468d1a340001a0068d1a34000000068d1a00000003468d1a3400d1a0000d1a0068d00000001a340001a3468e0000000000000000000000000000000030e2c600000000000000000000000000000c18301400000000000000000000000000001000a14b902c100000000000000000000000193264c8c2c3c896000000000000000000b162458b16162c58b162c0800000000002c58b162c58b16002850a14281000000000002850a142850014b162c000162000b162c580162c000000058b0b162c58b16000000000000162c58b160000b000058b162c000000058b0000000162c58b1600285000028500142800000285000028500141830000000000000000000000000000060c190204081000000000000000000081020408101a3468d1a340000000000000068d1a3468d1a142850a14281000000000000850a142850a1430600043060c003060c180060c183000c183102000800204001020408002040000004001000000001400500142850a002800a14280001400000000028500142850a00285000000000142850a14285000000000000050a1428500002800a1428500000000a1428000000050a14285400000000000000000000000000000000254a20400000000000000000000000000000810210203a8000000000000000000000101e403d012244870d00000000000000000091124489121e3c78f1e3c0000000000000078f1e3c7881e00102040810100000000000082040810200080810004081020008102040010204080020408500140050a140050a142800a142800a00285000090000489002448912004890024480122400000000078f003c78f1e0078f1e3c0001e3c00000000070e003870e1c0070e0000000003800e1c3870e1c00000000000e1c3870e0000700003870e1c000001c38700000000e1c3870e003870000387001c38000003870000387001c489122448000000000000000002448912244850a142850a00000000000000002850a142850a142850a14280000000000142850a142850a0068d003468d003468d1a0068d1a0068d003400a000000a140050a142800a14005001428512240091224480122448900244891200489121a346801a346801a3468d003468d00340001a00000000058b002c58b160058b002c58b162c0000e000000e003870e1c007001c387001c38000000000000000000000000000000000000
  weights := 0x200027001f0020001d001e001f0000001e001e001e001e0000001f001e00200020001f00220025
  losses := 0x0
  rows := 0x65003f003f0038002a0026001f001900130013000e000c00060008000000000000000000000000
  cols := 0x65003f003f0038002a0026001f001900130013000e000c00060008000000000000000000000000
  lefts := 0x23001fa0344024e027c02c202ba021403180870
  rights := 0xb200cc0104010400c800ba006e00040000003e

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_7_0 : Receipt 20 T20_7_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_8_0 : Table where
  a := 8
  tag := 0
  many := true
  shift := 470
  width := 8
  arity := 4
  slotBits := 9
  indexBits := 8
  handles := 0xcccbcac9c8c7c6c500c4c30018c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b100b0afaeadacabaaa9a8a700a6a500a4a3a2a1a000189f9e9d9c9b9a999897969594939291908f8e008d8c8b8a89888786850084838281807f7e7d7c00187b7a797877767574737271706f6e6d6c6b6a0018696800670066650064636261605f005e5d4e00185c5b5a590058570056555453005251504f4e004d4c00004b4a00004948474600454443420036001841403f003e3d3c3b3a39003800000037003600003500343332003100302f00002e2d002c002b00002a2928270026250024002322002100201f0a00001e00001d141c1b001a000019000d000c0b000018170016151400131211100f000e0d000c0b0a00000000000009000800020700000000000000000000000000000600050002010400030000000000000000000000000000000000000000000000000000000000000000000000020100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x17b00000016700000015300000013f00000012b000000117000000103000030eef000030cdb00000018500003048b00000018100000017d00000017a00002f36600002f15200002ef3e00002ed2a00002eb1600002e90200002e6ee00002e4da00002e2c600002e0b200002de9e00002dc8a00000016d00000016b00000016a00000016500002c95100002c73d00002c52900002c31500002c10100003075f00002bcd900000000000002b8b1000000159000000157000000156000000150000029f3c000029d2800003094d00002990000003014b0000294d80000292c40000290b000002b147000028c8800000014500000014400000014100000013b0000275270000273130000270ff000026eeb000000169000026ac30000268af00002669b00002648700000013000000012f00000012e00000012d00000012600002fd2500002d9240000246ea0000244d60000242c2000028520000023e9a000023c8600002385e00000011900002b7110000220fd000000155000021cd500002630d0000218ad00002169900002370a0000001090000001070000001060000000fc00000014300001f4d400001f2c000001f0ac00001ee9800000008400001ea7000001e85c0000000f30000000f20000000e78eb99a6720000000e50000000e400000010500001c4830000000e10000000e00000000dd0000234d200001a2be0000000aa000019e9600000008200000006e00000005a0000000cb0000000320000000c90000000bd0000000f10000000df00001748100001726d0000000590000000b70000000b50000000a80000000a70000000800000000a50000000580000000a30000000a20000000930000000310000000910000000a100000008f00000008e00000007e00000007d00000005600000007b00000007a000000079000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x4747000000000000000000000000000000000000470047000000000000000000000000000000000044000044450000000000000000000000000000004100000087003a000000000000000000000000003a000000007400004900000000000000000000004500000000008f000000450000000000000000003b000000000000810000000041000000000000003a000000000000007b0000000000003a0000003a00000000000000000074000000000000003b003a0000000000000000000075453a000000000000000000000000000000004747472220490000000000000000000000000000440014491100494500000000000000000000000041440047494500494541000000000000000000003a4144120049003a4945413a0000000000000000453a41442e004900004945413a3a0000000000003b453a414400004900394945413a3a3b000000003a3b453a41443d164900094945413a3a3b000000003a3b453a414447005b07004945413a3a3b003a3a003a3b453a414400005b22170045413a3a3b003a3a003a3b453a410024247300004900413a3a3b003a3a003a00453a004401005133004945003a3a3b003a3a003a3b45002f330035794532004541003a3b003a3a003a3b003a4100473e82450045003a3a3a3b003a3a003a3b453a004447457f450c0c001b373a0e003a3a000c0e0c2d410c0c0046453a4745413a3a3b003a3a003a3b453a410045447f3e3a4945413a353a003a3a003a3b453a41443a457f2f3a493e2f3a3a3b00003a00333b453a333f453a791e0000000000000000000000000000000000001e1e231a00000000000000000000000000000000473347443a4400000000000000000000000000004444444400002e45000000000000000000000000412b0045453a2d1d3a3a000000000000000000003a3a363a3a3a1c1d0045413a0000000000000000453a41141d3f4545394545413a3a0000000000003b453a4142454545233a0045413a3a3b000000003a3b453a410047474700002929292929290000000029292900292929002945004945413a3a3b003a3a003a3b453a414400426300231700413a3a3b003a3a003a3b453a00303c00531d00211d00123a3a003a3a003a2d1d00181d00273a41004100353a3a3b003a3a003a3b453a003f47417b0f3a4100413a000a000000003a06413a4141410041413a494141003a3b003a3a003a3b453a4100413f7b003a4945413a3135003a35003a37453a414435417b163a3a16163a3a1600003a000b3b45150b3b451550343a000000000000000000000000000000004700aa453a1b0000000000000000000000000000184701aa453a494500000000000000000000000041444747e84105040041000000000000000000003a15002c3f411b3a110d413a0000000000000000453a3f440f3645002626262626260000000000002626260026262626442b0009413a3a3b000000003a3b453a0000264747001b1b1b001b1b1b00000000001b1b1b1b1b1b001b4500371a413a3a3b003a3a003a3b453a004400454518000001413a3a3b003a3a003a3b453a000003034500300400413a3a3b003a3a003a3b453a00001300453500083a00003a31003a3a00003504000000003a3a010000013b003a3b003a3a003a3b003a000001003b3a003a002e3a3a3b003a3a003a3b45390038473a74453a3a0041383a3b003a3a003a3b3a3a413a3a00743a3a493a413a1716001710003a3a453a41001716511b224945332d050a002217002c0b382c224417224f3a3a3a393a3a3a3900003a002e3b45382e3b453874290000000000000000000000000000000000002929003a0000000000000000000000000000000035478c0b0d0d00000000000000000000000000000d0d0d0d043545450000000000000000000000002c441b0845453a494541000000000000000000003a41444747493e27132b333a0000000000000000453a414102284529303a3a3a3a3a0000000000003a3a2f36393a3a3a31000400293a3a3b000000003a3b3f00000001353f0018273b1e3a3a3b000000003a3b3b17262125003b0000003b363a3a3b003a3a003a3b3b2f3b003b3b3b00112600303a3a3b003a3a003a3b4427001a1e00441d00211d001a3a3a003a3a003a3a1c00181c001f3a0000001d19003a3a003a3a003a3a001c190000003a170017000b273a2400222200223a2e1200153a173a451c1c00413a103b003a3a003a1b453a411c1c00561c1a493a413a3a3b001c15001c1a453a41003a3b56151b4945413a0c10001b10002912453a2c44101c561c3a3a1b1c3a3a1b00003a00103b451a0e3b471a5645000000000000000000000000000000000018477b281d4900000000000000000000000000002f2a077b2900373700000000000000000000000002003711370713361a0d00000000000000000000000002441f44453a4945413a0000000000000000453a41444747490b0b0b0b0b0b000000000000000b0b0b0b0b0b0b0b002d2d2d2502002d000000002d2d2d0c002d2d2d2d003a1c2b3a0d3a3a000000003a3a320c17213a003a3400433a41353a3b003a3a003a3b3230352e0032431518002b3a3a3a3a003a3a003a3a223a1e0024223a000d00000d0d0d0d000d0d000d0d0d0d00000d000d0b000f0d00233a3a003a3a003a3a2e002a2c00163a0000001729003a3a003a3a003a3a0022100000003a00000000002f2d2f002f2f002f2f2f0000002f002f410707003c053a3b003a3a003a3b073541070700410b093a3a3a3a2e30000000000b093a3a3a002e303a000a414141360000000a0000320141000e3f0041410b3a3a0a0b3a3a0a00003a00000b453a000b453a45453a0000000000000000000000000000000047476f0001010000000000000000000000000000010101010a0a0a0a06000000000000000000000a0a0a0a0a0a282828282828000000000000000e28282827281f28170c3a172713233a000000003a2d172a133a1f203a30002824253a183b003a3a003a2c2418232200323b0917001717120017001717001701171717000d0017000d32002939223a003a3a003a362e22002c07003a00000401002a293500353500352b35003033000a350000000b04000b0b000b0b000b0b0000070000000b00000000003a3a3a003a3a003a3a3a0000003a003a3a3a3a3a3a3a0000000000003a3a3a3a3a0000003a00003a3a3a3a00000000000024003a00153a003a3a450000000000000000000000000000000000093164220049000000000000000000000000000044000062010f493c0000000000000000000000004144210049133a454517000000000000000000003a41444511452e2e0f2e1927160000000000000d2e0f2e0928262e453a4945413a3a3b000000003a3b453a41444747490a00130a150d16160016160016000a160911000a16231900231f19231900232300182323181f00000a23000122001d171722002222002218221600200000222500000000002525002525002525000025250025250000000000191919001919001919190000001900192500000025130025002525002511252525000000252e002e2e2e2e002e000000002e002e2e2e00002e2e00002e2e2e2e0000000000002e002e2e002e00002e002e2e00002e2e0000002e00002e2e00002e2e002e180000000000000000000000000000000000000018453100000000000000000000000000000000004747222222092200000000000000000000221a222222222d002d1a062d0000000000000000132d2a220c2d2d003a4545413a3a3b000000003a3b453a41444500450a000a0a0a000a0a000a0a000a0a0a0a0a0a000a0a3a3a003a3a3a3a3a003a3a003a3a3a3a3a0000003a003a3a003a383a3a003a3a003a3a3a3a000000003a00000000040004040004040004040004000000000400000000002222220022220022222200000022002222000000220a0022002222002218222222000000220000222222222222000000000000222222002222223e3a00000000000000000000000000000000474747003a000000000000000000000000000000003a053a003a122b0000000000000000000000004100470147111c060b0005000000000000000013090b1500151c142121211b00210000000000000e21211e212114213a3a353a2b2d232500000000233a3a2338323a3a3a0001010101010101000000000001010101010100010400040400040404000404000404040404040004040000001414141414001414001414141414001414141f00000000001f1f001f1f001f1f00001f1f001f1f2222222222220000000000002222222222000000220022220000222200000022000000222200002222222323000000000000000000000000000000002323232d3a444400000000000000000000000041444444440a0a0a090a000000000000000000000a050a0a0a0a2222221a06000000000000000000220022222222222121212121211621000000002117212121212121212500252525252525002525002525252525250025252e2e002e2e2e2e2e002e2e002e2e2e2e2e0000002e000000000500050500050500050500050000000005000000000010101000101000101010000000100010000017171717171700000000000017171700171717001717000017170000001700000017170000171717453a000000000000000000000000000000004545453e17320000000000000000000000000000130a3e3e450a454500000000000000000000000041443445452929232910000000000000000000001229292929291717171717011700000000000005171717171717172323232323232219000000001723232323232323233a003a3a3a3a3a3a003a3a003a3a3a3a3a3a003a3a000000002e2e2e2e002e2e001c2e2e2e002e2e002e00002222000c2222002222002222220000000000220000000000171717001717001717170000001700170017171717171700000000000017171717001700170000171717170000000000000b0017000b170017171212000000000000000000000000000000001212122727272727000000000000000000002727272727271010101010101000000000000010101010101010101414141414141414000000001414141414141414140e000e0e0e0e0e0e000e0e000e0e0e0e0e0e000e0e0000171700170f1700171700171717000000000017450000000000000000000000000000000000004747000800000000000000000000000000000000000808443a444400000000000000000000000041444444442727272727000000000000000000001d27272727271717171717170000000000000000171717171717173a3a3a3a3a3a3a3a000000003a3a3a3a3a3a3a3a3a002a2a2a2a2a2a2a000000002a2a2a2a2a2a1b002a2e002e2e2e132e2e002e2e002e2e2e2e2e2e002e2e0000001d1d1d1d1d001d1d001d1d1d1d1d001d1d1d00000000222222220022220022222222002222002200000017000017170017170017170000170000001700000000000b0b0b000b0b000b0b0b0000000b000b0b0b0b0b0b0b0000000000000b0b0b0b0b0000000b00000b0b0b0b00000000000000000b0b0b0b00000b000b0b00000b0b0000000b0000000b0b00000b0b0b0909090909090000000000000000090909090909091515151515151515000000001515151515151515150000000606060606000606000606060606000606060404040404040000000000000000040400040404040808080808080808000000000808080808080808080017000017171717001717001717171700001700170000000b0b000b0b000b0b000b0b0000000000000b220022222222222200222200222222222222002222000000171717171700171700171717171700171717000000000000000000000000000000000000000000
  weights := 0x45003a004900450041003a003a003b0000003a003a0000003a003b0045003a0041004400470047
  losses := 0x0
  rows := 0xcc0080007c007500570046003b002f0023002300180018000c000c000000000000000000000000
  cols := 0xcc0080007c007500570046003b002f0023002300180018000c000c000000000000000000000000
  lefts := 0x248057e03cc066e0588066a055004e2065010f8
  rights := 0x8c01d601c001ce01d6010e00c4001400000040

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_8_0 : Receipt 20 T20_8_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T20_9_0 : Table where
  a := 9
  tag := 0
  many := true
  shift := 256
  width := 7
  arity := 3
  slotBits := 9
  indexBits := 8
  handles := 0xd1d0cfcecdcccbcac900001cc8c7c6c5c4c3c2c1c0bfbebdbcaabbbab9b800b7b6b5b4b3b2b1b0afaeadacab00aaa9a8a7a6001ca5a4a3a2a1a09f9e9d9c9b9a9998979695940093920091908f8e8d8c008b8a89888786858483001c8281807f7e7d007c7b7a7978777675747372001c7170006f006e6d6c6b006a69686766656400001c63626160005f5e5d5c5b5a59585756555453001c520000515000004f000000000000004e0000004d4c4b4a00494847464544000000004342004100003500403f3e003d3c3b3a0000392a003837360000353433320031302f2e002d2c2b2a29282726000025000024232200212000001f001e001d0000001c00001b1a1900181716000000151413121110000f00000e000d0c00020000000000000000000000000000000b0a00090807060000000000000000000000000000000000000000000000000000000000000000000000000002050000040000000000000000000000000000030201000000000000000000000000000000000000000000000000000000000000
  slots := 0x17b00002ce000054c00009f800012b000022e000040c0000778030cdb000030a00c122c01813b800000000002f400bcd980178a9002ef3e005da5400bac58017481002e6ee005c9b400b8b18017059002de9e00002dc00005b40000b5800016a00002ca00b25440000b1802c529005862a00b04040183af802bcd9005feba00ae2c40000ac800015700002ac0000540014f9e0029d28006129a00a64000180a580294d8005258800a42c00158a38028c8800514e800005100000a0800013b004ea4e009cc4c01387f8026eeb00002d2009ab0c013457802669b004c90e009817c000097800012e000025a0000498017e92800016c0048dd4009135801216100285200047d34008f218011c2f00001190056e2200883f40155878021cd5000026200862b4010b4c802370a00424e2000041c00008300000fc0050df6007d35000f960001f0ac00001ee007b21000007a801e85c00001e600003c8000073c75a672000017e00842ac00004b800008300000de000016c00000f80234d2003457c00002a800004b0000082000006600661680000658000032003243c00002f400f11000000df000017400002e400002c80000b7000016a00002a000005380000a6000014a000029000005180000a2000012600002d800004880000a1000011e00000bc00003f000007d00000f800001ec00003d0000079000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x952a50000000000000000000000000000008804700880000000000000000000000000088000880001e000000000000000000000007c00000f80000094000000000000000000094000000250000000220000000000000000880000000044000000000780000000000006c00000000007200000000001d00000000068000000000000dc00000000000068000006800000000000001aa5440000000000000000000000000000892a50a70f00000000000000000000000008890a4410b1e4a0000000000000000000007d1221e943803c95100000000000000000094fa2000529a44792a23c000000000000008929f44812a5027cf254478e800000000006d1253e88b004a0001e4a6cf1d34000000068da24a7d1000c9410f3c9511e3a68d000068d1b4494fa2206528028792a23c74d1a0000d1a368929f44000290000f254478e9a340001a346d1253e880004a0c0004a88f1d34680003468da24a7c0000094c95000111b3a68d000068d1b36780002465a2544780003c74d1a0000d1a368800044892c340880204278e19340001a32690a13e84020769511e4a88f1734680003468da24a7d12242f0d1d3c9511e3a5cd00005cd1b4494fa1345de1f3c74e9f3c74d1a0000d1a368909a36890bc300000000000000000000000000000000183080280000000000000000000000000000f34811223c000000000000000000000000224489108327928000000000000000000001f44540254484ea24400000000000000000223e850a244940164a88f00000000000000224a7cd0d32952a2369511e3a00000000001b4494f9f3e952a540012a23c74d00000001a368929f10892a528500142850a1428000142850a140050a1428011194a88f1d34680003468da24a7cca200b4000264c993004c980004c013264c993000098900012a23c74d1a0000d1a368929f00001a81c30000182439a340001a343860e0000611340111e4200f1d34680003468da2007d1224af0fa2009511e0a0000000001801a94fa200292a544792a23c64d1a0000d1a328929f44892bf3a84f254478e9a340001a346cea53e8911a8050a993050a9930500002c2cba12c2cba22cb500b0000000000000000000000000000005a99c100000000000000000000000000000312d64a88f250000000000000000000003e89125f03ce000088000000000000000004a002074a94922164911e00000000000000449461744492960058b162c5800000000002c58b160058b160e440024478e9a0000000346d125041000f4a50a142850014285000028500142850a142850022000111e3a68d000068d1b4494000440128000512a23c74d1a0000d1a368929f44000252e000034478e9a340001a346d1240000007481400000000173468000345cd14000001a3468402000001e3a68d000068d1b440000404151800e1c3803c74d1a0000d1a36880040e1d12242880214278e96340001a346d1253e88021783071e446cf162600000064c9a13c7cf0e1c887113c94b930c00700002c2902e68f951c2d29e3c74e9e3c74d1a0000d193689019368903c06000000000000000000000000000000003067910000000000000000000000000000224904a853c94000000000000000000000f9d36012a544792a200000000000000000129f44892a51e00f194478000000000000011220080c884478f1b3c78f1d00000000000d9e3c78f1e3c78f03020c01e3a680000000d1b3c0c00c0044f22427911e3c74d1a0000d1a368911c3c891220000b9b366cd9a340001a346cd9b366c000363c0001e30f1d34680003468d9e3c3c0001e7890e000059a3468d000068d1a102c0001c00d0000240001c68d1a0000d1a3444000180001a00000000068d1a340001a3468d00000001a341cd000e54f1d34680003430da20e1cd000e8860f3c9511e3a68380002c3844494f9e449548716792a23c2c207000020a361d29f1c882291888e871848e97180000e0e6d10e0e6d10e522c000000000000000000000000000000100f00221000000000000000000000000007282e013004c98000000000000000000001314009932a8800b0000000000000000000033e0441d449511e4a88f00000000000000224a7d1224a9478f1e3c78f1e00000000000f1e3c78f1e3c78e2004915026cd1a0000d1a361c982083441b002cd1f1620e9a340001a346c58f2e88580440001e267881d34680003468d9c3c44b000078580000058b162c580002c58b162c000002c59626000071e68d1a0000d1a3410380004c51a00006800034d1a340001a34686800034000340000500004051020000100c408000c000102039e001ce9b3a00d00006821b448839e001d11e1478f1e3c00a0000000002878f1e367851e0608a9c32683000600000040819c3268c80382111d062051d3420000140cda2140cda2149518200000000000000000000000000001695b00000c000000000000000000000000060c003060c183060000000000000000003020c1830654a952a54a95000000000006152a54a9528549072a50d1904680000000d003428d070e48d03060c183060c10300001830600183060018300685121c1c71a340001a3410a9a322cc0034500000844a8c3264000326481128100002864d000000c802868d000068d1200680000068d000000000001830600003060c100000c0000600000030068d1a340001a3458d00000001a340c180060c18300000000000183060c180060cf043c78f1e00680000000d003c78f1e0878f000078f1e3c0000000000001678f1e240001e4a88000000000000000000000000000111e5a0009e0000000000000000000000000d0000c4f103c88000000000000000000000e9d42551073c7512200000000000000000111f2a88a2224684910e14d000000000006839a0868d12349511e4a88f1d34000000068da24a7d1224a94387000c3800e1c380001c387001c0030e1c3803450b1a3438d1a0000d0b1868c902c6801a00008102034590200001020408101c40000200800004080020008000040800204000000008d000000d1a3468d000068d1a00680000000d000000000000800200001020408000040010200000000058b162c000162c58b0000000162c00580002c58b002c000160058b1600580002cb002c58b1600580000000b162c58b160000b000058b162c0000000000002a00b1600580160050a000010a0f00000000050a000050a002888900000000000000000000000000001116a4180000c18000000000000000000c183000c196227498c3a000000000000006889d3a50e9d4a88f254478e9a340001a346d1253e891254a0000f1e3c78f1e00000000000f1e3c78f1e3d280000000000000000000000000000000012a51c0000000000000000000000000000892a54a0028000000000000000000000000200254a9401e4a0000000000000000000007d1004a94b160818b16000000000000002c583802c58b160e509132c3800000000002c305062c24b161c1c50e0e1070000000001c3838c1c2c38e1c5cb942e5c8172244000225c9132e5cb972e5c00912244841224480002448912242881200480000c183060c0000000180060c1830600003003c0001e3c7801e0000f003c78f003c0001e00912244891200000000048912244890000480001a340001a34000000000d1a0000d1a006a2442800000000000000000000000000891220e1c3870e0000000000000000007081c3870e48900240c700000000000000050c3859224488911c448912224000000048a2244891224489e3c78f1e3c74d1a0000d1a3678f1e3c78f1e0068d1a3468c9a3400016345cd1a3468d0034000172e5cb972e5c0002e5cb972e5cb80005c0002400012244890000489120000000000090b162c58b1600000000000b002c58b160058b000050a14280000000000002850a1400000140000b140000b1400000000058b000058b002d1220000000000000000000000000000448911c447800000000000000000000000044890a21a88f220000000000000000000003c8911d4458b162c58000000000000000000c40b162c5881020408092000000000000a2040810204081f3e78f9f3c68d000000018367cf9f3e7cf9f345cd1a3468c9a340001a345cd1a3468d1a3400e9d3a74e9d34640003268d9d3a74e9d0074b000058b162c58b000058b162c580000000b001e00000003c78f000078f1e3c000003c78f000088000448912200011224400000000002200000000058b162c000162c58b0000000162c00b000000b1604580002c58b162400b000058b162c58b1600000000000b162c58b160000b000058b162c0000000000000058b162c00016002040000204000000000002040000204001060c00000000000000000000000000001830613264c993000000000000000000993264c9931c3870e1c380000000000000070e1c3870e1c2040810204080000000000040810204081020b162c58b162c58b000058b162c58b162c58b002a54a952a54a950000a952a54a952a540150020000000040810000081020400000040810000000000204081000008102040000000081020408102040000000000000408102040800225000000000000000000000000000000012a53a7cf1f0000000000000000000003e74f9f3e54a952a54000000000000000002a54a952a548912244891000000000000002244891224489a3468d1a3468d0000000183068d1a3468d1a3264c993264c9932000193264c993264c993200c993264c9932640003264c993264c9900640001a000001a34680003468d000000d000068000000000c1830600003060c18000000030600180000c183000c00006001830600180000c183060c18300000000000183060c1830000180000c18306000000000000000c1830600003000c18000001830000000000c180000c180063600000000000000000000000000000001b3664c973200000000000000000000064c9906642850a14285000000000000000a142850a14284081020408080000000000081020408102040e1c3870e00000000000000000070e1c3870e0c183060c18000000000000000060c183060c50a142850a1428000000050a142850a14285122448912244891200009122448812244891200081020408102040000204081020408100040000b162c58b162c000162c58b162c580002c0122448912244890000489122448912240090408000000810204000020408000000010004020408102040810000000020408102040810248912244891224480002448912244891224480050a142850a1428000142850a142850a0028000000000000000000000000000000000000
  weights := 0x250022001e00250022001e001d001a001a00000000001a001a001b00220025001f002200220025
  losses := 0x0
  rows := 0x6a003d0041003d002a0026001f001700130013000c000c00050007000000000000000000000000
  cols := 0x6a003d0041003d002a0026001f001700130013000c000c00050007000000000000000000000000
  lefts := 0x24801f20262026c01f00302025a02ea036e087c
  rights := 0x100007400de00e4010000b40054003a00480000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT20_9_0 : Receipt 20 T20_9_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board20 (p : Equiv.Perm (Fin 20)) (hr : Turn p) : Success p := by
  have he : Even 20 := ⟨10,rfl⟩
  refine normalize ?_ he hr
  intro q hq lt
  have choices : (q 0).val = 0 ∨ (q 0).val = 1 ∨ (q 0).val = 2 ∨ (q 0).val = 3 ∨ (q 0).val = 4 ∨ (q 0).val = 5 ∨ (q 0).val = 6 ∨ (q 0).val = 7 ∨ (q 0).val = 8 ∨ (q 0).val = 9 := by omega
  rcases choices with h|h|h|h|h|h|h|h|h|h
  · exact useOne he paidT20_0_0 (a := 0) rfl rfl q hq h
  · exact useOne he paidT20_1_0 (a := 1) rfl rfl q hq h
  · exact useOne he paidT20_2_0 (a := 2) rfl rfl q hq h
  · exact useOne he paidT20_3_0 (a := 3) rfl rfl q hq h
  · exact useOne he paidT20_4_0 (a := 4) rfl rfl q hq h
  · exact useOne he paidT20_5_0 (a := 5) rfl rfl q hq h
  · exact useOne he paidT20_6_0 (a := 6) rfl rfl q hq h
  · exact useOne he paidT20_7_0 (a := 7) rfl rfl q hq h
  · exact useOne he paidT20_8_0 (a := 8) rfl rfl q hq h
  · exact useOne he paidT20_9_0 (a := 9) rfl rfl q hq h

private def T22_0_0 : Table where
  a := 0
  tag := 0
  many := false
  shift := 234
  width := 6
  arity := 2
  slotBits := 9
  indexBits := 6
  handles := 0xe38e38e38e38e38e38e38e38e39600000000f38e38e38e38e8228a29228a28800000002163cf58038e3808e289931f88000001238e38e38e48e6e162079f79e74000000010948619108e25c6c039b6da5c000000018e00f00e00e39901838e3975c000000058000d10624039539500f3d450000000024020e0002ce38044f28a2804c000048024044000e00e3ce2802cb2cb40000000010024000e00e3ce28d2cb2cb3000000000001820002802c000608208200000000000000000000a2ca00600000200000000000000000000018000000104000000000000000000000000a0000800020000000000000000000090092000000000000000000000000000001c60051041040c0000000000000000000040000000000000000000000000000002002000000000000000000000000000002002000000000000000000000000000000040000000000000000000000000000082040000000000000000000000000000000000000000000000
  slots := 0x78801e10078001df0077801dd0077001db0076801d90076001d70075401d40074c01d20000000000072801c90072001c70071801c50071001c30070801c0006fc01be006f001bb006e801b9000000000006cc01b2006c401b0d7cc401d6006b401ac006ac01a80069c01a300678019d00670019b00668019900663a1970065801950065001930064801910063c018e0061f0d71c2d6f0945c1cbf0519d4e040180d2dfc017e005ec0179005e0017000704016e006f4016c00698016a005a40168005e801660059401640058401d1ac50eaf2dab45eab0100634015300548015100540014e00534014c0052c01420069001909fc00013e004f40162004ec013a004e00135005f4012a005dc01280049c01260049401370048c01210048001140058c01120044401100043c010e00434010c0042c010a003f40139003ec01220047c00f8003dc00f60008400e60039400e40029000e2003d000620013000de0008000cf0042400f50023400770032800c90007c00b800288008c002d400600012800b2002840035000000000000000000002280089002200087002180085000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3db28e42041a41f41541c2114174112d141641421034d4131cf14b08230c0c63cf41038e14a28a2cb1860412082491c70c3043145104000
  weights := 0x10
  losses := 0x0
  rows := 0x1000200020001d001200110010000c000b000b000600060005000600010004000000000000000000000000
  cols := 0x1000200020001d001200110010000c000b000b000600060005000600010004000000000000000000000000
  lefts := 0x66012800e200b80158011e01060224014202a204b4
  rights := 0xe800da00e000ea00e200cc00bc009a0060000000ea

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_0_0 : Receipt 22 T22_0_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_1_0 : Table where
  a := 1
  tag := 0
  many := false
  shift := 590
  width := 7
  arity := 2
  slotBits := 9
  indexBits := 6
  handles := 0x1201249249249249249d492492482d400004a44924924924929f4befb2fbefbc000048bcf3a52c8d252c40a2fbe5c2cbc00001924924924923124acbadaecaeba800009004800cca520120289c09a69a69400009004920090238924a102049f01e78000014028000725774049c4990134d36c000000008e6920000926404d22910006000000001403800120124d23115c028a5800000000155000124924d23111ca2903c000038000034c0002802c000800300000000000000000000000b0002400c300000000000000000000000b20000908000200000000000000000028a10a0080c30c00000000000000000000000090401000000000000000000000000080000070010000000000000000001850c00000010000000000000000000000000000801000000000000000000000000000c30801010000000000000000000000000030031010000000000000000000000000c3080001000000000000000000000000000000000000000000
  slots := 0x78800000078001df0077801dd0077001db0076801d90076001d70075401d40074c01d20000001cb0072801c90072001c70071801c50071001c30070801c0006fc01be006f001bb006e801b9006d7699fd9e276573d8d7401b0006bfadaed6c1401ace7eac01a80069c01a300678019d00670019b00668019900663a1970065801950065001930064801910063c018e0061c0171c2d6f0945c1cbc0182006a4018000694017e005ec0179005e0017000706dd44006f6d918d35ac016a005a40168005e801660059401640058401d1ac50eaf2dab45eab0100634015300548015100540014e00534014c0052c01420069001909fc00013e004f40162004ec013a004e00135005f4012a005dc01280049c0126004940124919ec01210048001140044c01120044401100043c010e869e8010c0042c010a003f40139003ec00bb0047c00f8001e400f60008400e60034000ba0038c008e0038400e00013000360008000cf84ae4004d0033000cb00184004b0007c00b80028800b6002d400b4002cc00340028400c80027c005f001240033002280074002200048000c8001c000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x36dd03f3060f9f081102e410103d40d102f40e8a282c59033409902820803873c7878f40c102a409492532650211c74a14408869a2244209020470e3a750203468a1510449120c18b97264ca951a34810162c183122410214284080a14000
  weights := 0x20
  losses := 0x0
  rows := 0x3c00400040003b00290026001e001b00160016000b000b0009000b00030006000000000000000000000000
  cols := 0x3c00400040003b00290026001e001b00160016000b000b0009000b00030006000000000000000000000000
  lefts := 0x370032e019a028402bc0252056403000562097e
  rights := 0x222020001e4022c01e001ca01aa00f200c0022c0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_1_0 : Receipt 22 T22_1_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_2_0 : Table where
  a := 2
  tag := 0
  many := false
  shift := 538
  width := 7
  arity := 2
  slotBits := 9
  indexBits := 6
  handles := 0x4920124924924924bd4924924b3f0049200f4924924124bbeb3cf3ab3cf3cc001200c4a442448d4b9e37db3cded74cc003210e492312492031c2fbeeb2db2cac000000049b44e28c1aa5a3a486289e69400000009120150120e34a20218207de74000058450000345148049249c4924924800006c06891d20000996004d230c3155c00160001805000153d20132c028028a0000000001005002524c24912d028a28a0000000000000080003c000a2400c000000000038010000d0080002ca0c70800800000000000000000003002ca0001801801800000000000000090000070001450000000000000000000000000c61000400400000000000000000002001c31460040001000000000000000000000000040000000000000000000000000c21800000000000000000000000000000000050040000000000000000000000000020050440000000000000000000000000c2001000000000000000000000000000000000000000000000
  slots := 0x73401e10078000000077801dd0077001db0076801d90076001d70075401d40074c01d20073001b6e568001c90072001c70071b8b320071001c30070801c0006fc01be006f001bb006e801b900003699f006cc01b2d8d776147006bfadae006b758efe7eac01a80069c01a300678019d00673375c0066801990066001d00065801950065001930064801910063c018e0061f0d71c2d6f0945c1cbf0519d4e0700edd2dfc017e005ec0179005e0017000706dd44deea8016cd35ac016a005a40168005e801660059401640058401d1ac50eaf2dab45c0155c6df0015300548015100540014e00534014c0052c01420069001909fc027cea004f40162004ec013a004e00135005f65515bbca401280053c01260049401370048c0121004800114b1c4e24e80044620bc0043c010e00434010c0042c010a003f401390034400fa003e4008f003dc00630008401360039400e40038c00e20038400620037c00360008000cf0033800a30023400cb0018400c90031c00b800288008c002d400b400128003400284008b0027c001e002740033002280074002200048000c80085000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x2040b2c40fd0271a684890a2ca292aacbaf410018340f503340d503a40b90341860d2c40a49253a989a60618f1e40bd02a40a102304148a32c8d025020468d204d0262868306306050a3a750202a54c9938709121e3cd1a2e5ca140e1c993224458b10202851c3860c0408000
  weights := 0x20
  losses := 0x0
  rows := 0x40004000400035002700240020001b00150015000f000d000c000900030006000000000000000000000000
  cols := 0x40004000400035002700240020001b00150015000f000d000c000900030006000000000000000000000000
  lefts := 0xaa0308011c024203ce02380264040802fc05120970
  rights := 0x21a01d801d401ee01f201ac019c0138021a00260000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_2_0 : Receipt 22 T22_2_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_3_0 : Table where
  a := 3
  tag := 0
  many := false
  shift := 1148
  width := 8
  arity := 3
  slotBits := 9
  indexBits := 7
  handles := 0x1224480122448912243491224499b38a009122448912244894486cd9b366ce13366cd98024009050e003b911049407201fbe74f5e3b740000070e5c122449b9200cdb3566cd9b466cd90000000053e918b00e4c02f004908650b942824000002400d1200b402c2a4d5aa46a94a8089d30000000802000025488c9004448921244892024000003e00f1d384800d10309060e483870e54380000071b0000d000064018001c3000c18306000001700005962a00a1226488870c1c3062018000003c000000000e00343800e0018006000010600000180000b00284800020380000008000001800000000000000000000000e000000600000060000000000000000000001830302000000000000000000000000000000003060000000000000000000000000000000000c18303000c000001400000000000000000000000000040010000000000000000000000000000060c1810004000000000000000000000000001000306040010000000000000000000000000000000c0810008000000000000000000000000000000000000010000000000000000000000000000000000000000000000000
  slots := 0x39a00006dc0000f000001df00003bc00000000000ee00001db00003b400007640000ec00001d700003aa00007500000e980001d20000398000072c0000e500001c90000390000071c0000e300001c5007123800e1c180000e100001c0000037e00006f80000de00001bb000037400006e40000da803699f000036600005cc01b1ae8036147006be6200eb6b80000d680358ef0073f5600006a00000d380001a3000033c00cee200000ce000019b000033400cccc00000cc00001d0000032c00006540000ca0000193000032400006440000c7800018e000030e00c35c40185ad8030945000030600c14640000d48000180000034a00005f80000bd800017900002f000005c00000e0802dd44000037a00b646001a6b5802d4ec00002d200005a0017ab3800016600002ca00005900000b080001d1005628600abcb401568b800015500636f8000054c0000a9000015100002a000005380000a6800014c000029600005080000d20032140004fe00009f3a800009e802c53c000027600004e800009c000013500002fa00954540000bb80250e9000029e00004980000928000137000024600004840000900000114b1c4dfc00004480000888000110000021e0000438000086800010c0042c9c000042800007e800013900001f6000048800007c800008f00001ee000018c0000798026ce600001ca00002e8000052000008e003d1c20000188000026000003600001ba000033c00005c80000a3000011a000032c000030800004b000018e00002e000005b800008c00000ec00001800000250000034000000000000d4000000000000000000000000000000045000007400000bc0000120008619000001c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0xf1e3e3e282840773a3a31634055407d2e5940694059407030303c3c2f2f4057405c3a53408019331b1b1f1f406211222b2b1818404e405d404840510c192851292912122e2e4046404c32400f0f20201414161610102d2d23232c2c0101272711111c1c383840403f3f242417171e1e05050e0e07073131131321213333262603030202191909090c0c0000
  weights := 0x40
  losses := 0x0
  rows := 0x80008000710080005200520040003400270027001a001a001a000d0001000d000000000000000000000000
  cols := 0x80008000710080005200520040003400270027001a001a001a000d0001000d000000000000000000000000
  lefts := 0x174056802a4047a082204a6056409ee06e609f6118c
  rights := 0x47c0448040c047003ce03a002fc047c0168007a0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_3_0 : Receipt 22 T22_3_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_4_0 : Table where
  a := 4
  tag := 0
  many := false
  shift := 2002
  width := 9
  arity := 2
  slotBits := 9
  indexBits := 7
  handles := 0x2c58b160058b162d34b162ceddbb9800b162c58b162c58b1696ee53b76ee4bb76edd802c0242b8ea23450012243000213b82ca0387e00b007c58b167ad4b1600f1db974e5bb86eddb0000000006a75a1a605893300c92804c993266200000000181600bc016005972d00b53a72c0138000005ac560002a52314004e98fa52c58b164800000461c6a2425800040588163e580090000f000000b003a00e00006c01a00544890c18c86000000000000002e00c16005cb1512543140c18000004c90000000110000489000000602000000000000203c700020068c0024006100000000040800000000002c00a00004891218080020008102000000000000000000000000050214180000c1000000000000000000004000000380000010000000000000000000000000183000014000000c180000000000000000000000000010300000000000000000000000000000204083000c0000000000000000000000000800001000c003000000000000000000000000000002000000400000000000000000000000000000008000000000000000000000000000000000000000000000000000000000
  slots := 0x73401b70068401df0077801dd0077000000076801d90076001d70075401d40074c01d20073001cb0072801c90072001c70071801c50071387060070801c0006fc01be006f001bb006e801b9006d7699f006cc01b2d8d776147004c7adaed6c1758ef0073c01a80069c01a300678019d00673375ccd51801990066001d0cb3b801950065001930064801910063c018e0061f0d71c2d6f0945c1cbc0182d4e0700ed00694017e005ec0179005e0017000706dd44006f4016c00698016ab4b580168005e801660059401640058401d1ac50eaf2dab45c0155c6bac015300548015100540014e00534014c0052c01420069001909fc00013e9eb50013c004ec013a004e00135005f65515005de50e90053c01260049401240048e424f0048001140058e24e80044401100043c010e00434010c0042c010a003f400fc0034401220029400f8003dc00630008400e60034000e40038c008e000dc00620013000de0037400cf0033800cd0023400cb0018400c90031c00b8002dc00b6002d400600012800b20028400c8001d400b1002740033002280074001780048002180085000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x349a4aeaf3399d00f04036046232894484423c9e4884437ac88880402ad00c337b787e3f3d1e8eaeb4040100de403c900af403407e7f329945a2d3baed00b62020092492d96c8474402a40a0520100b05833198fe7f4021d0094402849e800301848241389ce874359ac945e1b0d832191a8d4aa551d0e8944a148a50080391c850500c060763b0582c2010050281008150a8ac561e8f4de6f2f178783c0d068a0502190c2c16108841a0d178bc0000
  weights := 0x80
  losses := 0x0
  rows := 0x100010000df00d1009500880080005f005100510030003000300022000e0022000000000000000000000000
  cols := 0x100010000df00d1009500880080005f005100510030003000300022000e0022000000000000000000000000
  lefts := 0x2740e6405b205040f4e07020b9c12a80824145e265c
  rights := 0x786078c07d20738072c063607d2045a03b001200000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_4_0 : Receipt 22 T22_4_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_5_0 : Table where
  a := 5
  tag := 0
  many := false
  shift := 1122
  width := 8
  arity := 2
  slotBits := 9
  indexBits := 7
  handles := 0x6cd9b366c01b366cd9b870e3c3a000d9b986cd9b366cd9b373e743870e6c3870e180000009736166102c00dcb9524dc88ed63458800d80186cd9b726c69b010e1417b01ebf7cf5e007600000362001f74e40382cccd8062bdbb13600000380131b00d801200d5a3348c98b160bd700000168136000085814d8056a8d293468d1a50000003200aa74c6c00142612a42a8c015008910000010834000b80007001b00646953e00f0d0000000000009d380029b006cd191a6068d2034b80000000000000160000a951c34194000800306000130200900004400000000000640000000c000000000f000000f000000e1a001000030580000000000000000000000002800902240000204000000000000000000000000000000000000000000000000000000000000024400021c0010000000000000000000000600180040400100000000000000000000000000000c0c081000000000000000000000000000000140030800001000000000000000000000000000000000000004000000000000000000000000000000304000010000000000000000000000000000000000000000000000000
  slots := 0x734000000684018b0077801dd0077001db0076800000076001d70075401d40074c01d20073001cb0072801c90072001c70071801c50071001c3e13c001c0006fc01be006f001bb006e801b9006d7699f006cf6573d8d776147d7cc401d6006b758efe7eac01a80069c01a300678019d00673375c0066b33300066001d00065b2ad80065001930064801910063c018e0061f0d710056f0945c1cbf0519006a700edd2dfc017e005ec0179005e0017000706dd44deeaad91800698016a005a40168bd59c01660059401640058401d1ac50eaf2dab45c015500634015300548015100540014e00534014c0052c01420069321409fc027cea9eb52c53c004ec013a004e00135005f65515005dc01280053c0126004940124919ec01210048001140058c01120044401100043c010e00434010c85938010a003f400fc003ec00fa003e400f8001e5ec63003cc01360034000ba0038dc48e003d000620013000de0008000cf0042400cd00234007765185924b0007c00b8002dc00b6001d80060002cc00b200000008b000000000000000000002280074002200048000c8001c000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x2a543a68407d29521e1e2e5c151516164077406530414058326540803c76407840792e4734674067295302020e0e2e2e0d1a2e413636405a40554052405340412a400103204121211b1b404e404c404d1d3b09091a1a3c403e3e40421830343431310f0f26260d0d1f1f40403b3b3838393924240b0b30302a2a050532320606070703032b2b272701010a0a29292222252523230404202008081818131311110000
  weights := 0x40
  losses := 0x0
  rows := 0x8000800066006800420042003c003100280028001900190014001200000012000000000000000000000000
  cols := 0x8000800066006800420042003c003100280028001900190014001200000012000000000000000000000000
  lefts := 0x192053403b8040c07a6067402ae099e04ce0b2612e4
  rights := 0x4140462040a03d803320462035002d8023e00ec0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_5_0 : Receipt 22 T22_5_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_6_0 : Table where
  a := 6
  tag := 0
  many := false
  shift := 1300
  width := 8
  arity := 2
  slotBits := 9
  indexBits := 7
  handles := 0xd1a3468d1a0018d3a74e9d3a8c00d1a0068d1a3468d1a351623a74e9b3a74e9d00000000b350e10314d0d410400d407cb9fae7c00d007a68d1a2069e0400edd396ce1b2e6ed9a800000000340803466bc03200c4d193468d1a6000d002e0179a0074023008972d0094d1a34696000001584340001f5498d0052a0d253468d1a4e00000320030836680004c692802090810008d100000108f3001000007c01e00747101c0070e0600000004011c2c00d9a0068d19305c70e1c3870000000000000016000080000000032c00000000000f2a5098e0000280002c01202000110004080000000000000000000810200008002000800200000000078900001801c3400c0000200081000000000000000000002c0000010003000000000000000000000000000a02244810020000060c380000000000000000000305000000300000000000000000000000000000214084000c00000000000000000000000000000010000000000000000000000000000000000004000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000
  slots := 0x7340000006840000005d401dd0077001db0076801d90076000000075401d40074c01d20073000000072801c90072001c70071801c50071001c3e13c001c0006fc01be006f001bb006e801b900003699f006cf6573d8d776147d7cc7adae006b758efe7eac01a80069c01a300678019d00673375c0066b3330cc46801d0cb3b801950065001930064801910063c018e0061f0d710056f0945c1cbf0519006a700ed00696fcc1005ec0179005e0017000706dd44006f6d9180069ad4ec005a6d0c0005e801660059401640058401d1ac50eaf2dab45c0155c6df0015300548015100540014e00534014c0052c01420069001909fc00013e004f40162004ec013a004e00135005f65515005de50e90053e4cbd0049401240048c01210048001140058c011200444011087a9a1c9000434010c0042c010a003f401390034400bb0047df08f7b9e40063000866ce600341c8ba0038c008e3c0ddc0620013000de0037400cf0042400cd0023400cb0018400c90031c00b800288008c002d40060002cc00b20000000a0000000000000000000002280074001780087002180085000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x376e336740771616353523464066404f405f2a2a33333d3d40804079406f39684068060d2c2c1b1b12243344263837374057213220400a0a2e2e4054405031403b3b404636362b2b172f3a3a111118183030323214142727404039392424292904041c1c02022d2d090907072f2f0c0c28281f1f2121030305051e1e0d0d030613130f0f10100606080817170000
  weights := 0x40
  losses := 0x0
  rows := 0x80008000600069004000400040003000290029001800180018001100000007000000000000000000000000
  cols := 0x80008000600069004000400040003000290029001800180018001100000007000000000000000000000000
  lefts := 0x87804b40526094c05b005b20898050e0bce13e4
  rights := 0x434041803e803d004340368033a02700220010e0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_6_0 : Receipt 22 T22_6_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_7_0 : Table where
  a := 7
  tag := 0
  many := false
  shift := 4166
  width := 10
  arity := 2
  slotBits := 9
  indexBits := 7
  handles := 0x2c58b162c59cc06cd9b2e6ce40162ce3c162c58b162c59bf76cd9b36ecd9b360001af50069a6a68599d666cb931e2c38302cbe01600bcb162c58b162c0176e5bb566bd8af5eb000000900580aad4a61005201463009f4164f9c016009a0262c012c04a01264474d1a2c5890e1000001b80820002980fdf0058f563c76d1d3a72000007001bb66ab002368cd92b1e0402850a188000000006001400004d7ac44a82002c00b1618000000000b2e44016ac00b15aa52a0b162c58000000000000013920089325000001d04000000000024468909000800001c00f9e00740000810200000000100000000000e1b346410000140000a000000000c1700000002c00a9400000000e1c0000000000000000026480110040300000008100000000000000003c0001c3460b00280000c184800000000000000000000000a1c08600000000000000000000010000000410007001800000000000000000000000000000000a00000000000000000000000000000000008001800000000000000000000000000000000010000040000000000000000000000000000000000000000000000000000
  slots := 0x7340000006840000005d400000077001db0076801d90076001d70000001d40074c01d20073397b60072801c90072001c70071801c50071001c3e13c001c0006fc01be006f001bb006e801b9006d4019fd9e276573d8d776147006bfadae006b758efe7eac01a80069c01a300678019d00670019b0066801990066001d0cb3bb2ad80065001930064801910063c018e0061f0d71c2d6f0945c1cbf0519006a700ed00696fcc1005ec0179005e0017000706dd44deeaad9180069ad4ec005a6d0c0bd59c01660059401640058401d1ac50eaf2dab45eab01006340153005480151005429c6700534014c0052c01420069321409fc027cea004f6c53c004ee7492004e00135005f65515bbca40128a7c9c012692a9c01370048c0121004800114b1bf8011200444011087a98010e00434010c0042c010a003f5f8e70034400bb0047df08f003dc006300084013672b4000e400291c48e000dc00620037c00de0037400cf672e400cd00234007700328004b0031c00b800288008c001d80060002cc00b2002840035001d4001e00274009c002280074001780087002180085000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x2ccb3309852709c35cd73bddf401fd154aa4020018c63044112388e3e8fa1304c325930f43d2a9024017f4018f4013a4016f3816f0d43525d2f3c1e0401ea401ad401bd325294019d2b53c224891384e00c030dc371b4d70e8574011d008051c4712749d3dcf71f87e288a24010b3051c4012d4010d25c9a0341a3810d1d8761004025c97388e24013d4010f21c873c0f0278f0014052c4b1020081d07436cdb2e4d940112240bf3f0fc3f4fd204812bcaf401003c8f23b4ed22c8b2fcbf0741d314c519465040100d8361a068320c81184619c672b4ad09c272d4b51284a294a50d034248920f83e280a01ac6b2689a14050090241bc6f1745d33ccf1685a15c571c8721b46d0fc3f03c1f054151344d07c1f1485217c5f0bc2f1886203c0f00000
  weights := 0x100
  losses := 0x0
  rows := 0x20002000170019e011e010e00f100c000a100a1006300600053004e00100020000000000000000000000000
  cols := 0x20002000170019e011e010e00f100c000a100a1006300600053004e00100020000000000000000000000000
  lefts := 0x52018c8131a13fc1cba121806142328187e281a485c
  rights := 0x101c10460fe610460c620cac0dbe09540846043e0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_7_0 : Receipt 22 T22_7_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_8_0 : Table where
  a := 8
  tag := 0
  many := false
  shift := 3878
  width := 10
  arity := 2
  slotBits := 9
  indexBits := 7
  handles := 0x3e7cf9fa74e9d3014f1d3c400f9fc382f9f3e7cf9f3f7aed3a74ee53a74e980016ed59b15eb021000fd50206a53994a8d09800f809e7cf9f3e7cf9f013a6cc932e4ca9326400011e3003f14744866e1410101fbe3e7cf9f2e00f807a01e1f00ec03a16e5c3700d0f9f007cf8064016006c0001f3eb85006ad193300c99326400f80620182f007c02e208d68058ac01000a8800000050052000000ea139f4c94590022c58b480000000011a2420031f3e80f8a164058b167800000000000000406000081d0e00008020400002000002c5c09c006c018346480030000012e58000000001500509920000880200000f00000840000000000070d000000c002c58a00040060c18000000000000000060000009021800000000000000000000000000000000020380000c2040010200000000000000000c00000021800000000000000000000000000000000000080000000000000000000000000000000000050000004000000000000000000000000000302080000000000000000000000000000000000000102000000000000000000000000000000000000000000000000000000
  slots := 0x7340000006840000005d4015f0052401db0076801d90076001d70075401d40000001d20073397b60072b938a0072001c70071801c50071001c30070801c0006fc01be006f001bb006e801b9006d7699fd9e276573d8d776147d7cc401d6006b758efe7eac01a80069c01a300678019d00670019b0066801990066001d0cb3bb2ad80065001930064801910063c018e0061f0d71c2d6f0945c1cbf0519d4e0700ed00696fcc1005ec0179005e0017000706dd44deeaad918d35aed4ecb4b5ad0c0005e801660059401640058401d1005600157ab45eab01c6df2a6d500548015100540014e00534014c0052c01420069321409fc027cea9eb5001629daa0013a004e00135becae5515bbca401280049c0126004940124919ec01210048001140044e24e80044620bc0043c010e00434010c0042e1438003f5f8e77db4401220047c00f8003dc00f6003ce6ce60039400ba71a90008e000dc00e06f931bc360008000cf002e400a36623400770018400c90007c00b80028800b6001d800b4002cc00b20000000c8000000000000000000002280089002200048002180085000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3f1f92693531cc702008398e6401d6401fc269340e0383e0f82c4b13c0f01344d1a469378de180c040200194cb401652c9651384e395cb39dce401ce401cb2950b4019a188c50641903c0f0280a0b02c1204827c9f269001548928ca31ac6b2c8b23d4f5360d8300c02990c2b914280d41545524892401314012e3f0fc2f0bc34cd309c271685a1d8a8258963f4fd22c8b2dcb729ca7394e536cdb338ce0c86502c0b0fc3f294a535cd7401000dc37298a6164593d0f409425100400a0280681a0842106018144511b46d224891b86e32ccb0e83a2a8aa17c5f198662689a1a0680f43d25c971705c0d03412c4b0c4311886210c431946500000
  weights := 0x100
  losses := 0x0
  rows := 0x267020001cf019b0100010000fd00cc009b009b006600660066003500000032000000000000000000000000
  cols := 0x267020001cf019b0100010000fd00cc009b009b006600660066003500000032000000000000000000000000
  lefts := 0x99e16321bfa0a54182c12ce0aa42304154c2b0c48b0
  rights := 0xe240f260f260e320c7c0b4a0c1a09c805b002980000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_8_0 : Receipt 22 T22_8_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_9_0 : Table where
  a := 9
  tag := 0
  many := false
  shift := 1616
  width := 9
  arity := 3
  slotBits := 9
  indexBits := 7
  handles := 0x60c18c3870e1c384061ca00c1831904183060c18318ea61c387161c3870800001d3e306249f3000c604056fdebb72ddab200c13b062bc8ac60c180156a52a74a851a1427809ca800d301d63b9a61c4c972800093223c78c00c000105818011401801121c28301d3a7ef9d003001eb34c0001d78ecc303ee9c984a9d3a74e00c00080141a70600006ed803568cd9300ec580030000005e017005a0001258ac02a3ea4f9f000000000000005000c184e992a3488d122448820000000000000021000101b3474e9f0000f000a000190000e8e0070a80126cd002a480040800c80000000000002180000b962a000040c1c000280000000003060a009800048009000030600182800000011000080f1c34000001c6000a0000500000000000000002c000000000914243060c183000000000000000000004040a0000000000000000000000000000000001000000000000000000000000000000000000000000e18280000000000000000000000000000000101800000000000000000000000000000000010100000000000000000000000000000000000000000000000000000000
  slots := 0x39a00000000000d0800018b00002ea000057c0000a4800013300003b400007640000ec00001d700003aa00007500000e980001d20000398000072c01cad0003938a0000390000071c0000e300001c50000388000070c01c27800001c0000037e00006f80000de00001bb000037400006e40000da803699f000036600006c801b1ae8036147000035e00007580000d680001ac0073f5600006a00000d380001a3000033c00cee20019cb9003375c000033400006640000cc00001d0000032c00006540000ca00326ac000032400006440000c7800018e000030e00c35c40185ad80309450060e5e000060801a9c080300ed00696fe00bf3040000bd800017900002f000005c00000e0802dd44006f75400005b00000d3002d4ec00002d200b4300017ab3800016600002ca00005900000b08000000005628600abcb401568b800015500636a800a9b5401525f802a2a900002a000005380000a6800014c000029600005080000d20000190004fe00009f3a800006a002c53c004ed50009d24800009c0000135000025600004540000bb80250e90053e4e00932f40000538026f240000246000048400009000001140058e26000044800008880001100043d4c0000438000086800010c0000216000042800007ece5f8e7003eda200913e800007c80000f800000f2000018c00f3108026ce600395a000002e800007180000e200000f0000038000006f80000360037440000033c00008480000f5000019800659dc000065000004b000018e00002e0000051000008c000016a00002d000002500000b2000014200458d400004f80000b10000092000027000004500000890000110000021c0000430000085000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x9094a85438af090904040100ce1e1e500d64030100b12b1e100b2402bc66333b9dcce674023500e432ad100df4029100c90d8dc964b0180c867b148a4d285351a8b25940214f0783319858584024cd27a13099009003034984c0a854542a31188f47a371b886430e070885a170b8ca650c0602e1722110c8643e1f0aa55359ac1a0d1c0e09249080403a1d349a4e4722d96c7a3d2b15880403198cda6d2693442211e0f0763b0f87c32190703900801c8e468341b8dc1c1b158ac90480d068020102010a65304020160b30984140a160b06c360d86c2c160281464320884462311188c0000
  weights := 0x80
  losses := 0x0
  rows := 0x100010000c000ca0086007b006a0065004e004000370033001c001700060017000000000000000000000000
  cols := 0x100010000c000ca0086007b006a0065004e004000370033001c001700060017000000000000000000000000
  lefts := 0x5ae0cec050a04460e720920066c110c0d7c15f42290
  rights := 0x56e065005f4065005560542052603f2029e00000010

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_9_0 : Receipt 22 T22_9_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T22_10_0 : Table where
  a := 10
  tag := 0
  many := false
  shift := 206
  width := 6
  arity := 2
  slotBits := 9
  indexBits := 6
  handles := 0x3e08208208208200003cf3cb38f30f3cf3cf86082076082080000000338f2cd2403cf0030df79d71b6803c404f34f3cf3cf00f65659859759654000a24a3c428f14f0cf30c2403c13cf3c03c00002cf00d0000d014d3143cf3ce4c03c110034000538f14648809138f3cf3c03c028000a08f00000a0401c300e38e3804003800800403820000040000c30c30c03c000001000014f00000008b20820800000000000008f0003c000000a0c300000000000000000b2cf38000208300000200000000000234c00b0820c100304104000000000004a1c00880000000000000000000000000001420c90002400000000000000000040081c60001440010030410400400000000000000000020000000000000000000000000000000020000000000000000000000000000000020000000000000000000000000000000000400010000000000000000000000000c2040000000000000000000000000000000000000000000000
  slots := 0x7340000006840000005d4015f0052401330047401d90076001d70075401d40074c01d20073001cbe5683938a007238f5e0071801c50071001c30070801c0006fc01be006f001bb006e801b900003699fd9e2401b2d8d776147d7cc401d6006b401ac0000001a80069c01a30067b3b8800670019b0066801990066001d0006580195006500193c925801910063c018e0061f0d71c2d6c0184c1cbc0182d4e040180d2dfefcc1005ec0179005e0017000706dd44deea80118d35ac016ab4b5ad0c0bd59ecc940059401640058401d1ac50eaf2d0055aab01c6d52a6d5a92fea2a9a824c014e00534014c0052c0142006900190004027cea9eb5001629daa27492004e00135becae5515005dc00e90053e4cbd0029c01370048c01210048001140058c00e80034800bc87a98010e00434010c0042c010a003f400e70034401220047df08f003dc00f60008401360034000e40038dc48e001e000620013000de0008000cf0033800a30033000cb0032800c90007c000000000008c000000000000000000000000035000000000000000000002280089002200087000c80085000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x4114203de41921010841441a41339a41641820c14931008528e3cf41030c34d2cb38e0820c328a1451c7249041208186104000
  weights := 0x10
  losses := 0x0
  rows := 0x250020001b0018001000100010000c0008000a000800060004000000000004000000000000000000000000
  cols := 0x250020001b0018001000100010000c0008000a000800060004000000000004000000000000000000000000
  lefts := 0xd4017c0044006c01e4012801080234011c02e004c0
  rights := 0xce00a600c200ce00ce00aa00be008e006000220000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT22_10_0 : Receipt 22 T22_10_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board22 (p : Equiv.Perm (Fin 22)) (hr : Turn p) : Success p := by
  have he : Even 22 := ⟨11,rfl⟩
  refine normalize ?_ he hr
  intro q hq lt
  have choices : (q 0).val = 0 ∨ (q 0).val = 1 ∨ (q 0).val = 2 ∨ (q 0).val = 3 ∨ (q 0).val = 4 ∨ (q 0).val = 5 ∨ (q 0).val = 6 ∨ (q 0).val = 7 ∨ (q 0).val = 8 ∨ (q 0).val = 9 ∨ (q 0).val = 10 := by omega
  rcases choices with h|h|h|h|h|h|h|h|h|h|h
  · exact useOne he paidT22_0_0 (a := 0) rfl rfl q hq h
  · exact useOne he paidT22_1_0 (a := 1) rfl rfl q hq h
  · exact useOne he paidT22_2_0 (a := 2) rfl rfl q hq h
  · exact useOne he paidT22_3_0 (a := 3) rfl rfl q hq h
  · exact useOne he paidT22_4_0 (a := 4) rfl rfl q hq h
  · exact useOne he paidT22_5_0 (a := 5) rfl rfl q hq h
  · exact useOne he paidT22_6_0 (a := 6) rfl rfl q hq h
  · exact useOne he paidT22_7_0 (a := 7) rfl rfl q hq h
  · exact useOne he paidT22_8_0 (a := 8) rfl rfl q hq h
  · exact useOne he paidT22_9_0 (a := 9) rfl rfl q hq h
  · exact useOne he paidT22_10_0 (a := 10) rfl rfl q hq h

private def T24_0_0 : Table where
  a := 0
  tag := 0
  many := false
  shift := 264
  width := 6
  arity := 2
  slotBits := 10
  indexBits := 6
  handles := 0x1041041041041041041041040041040028000001141041041041041a8238e38edb239c00000c24104d0414010418aeaa63a237e79800002d04103d04144104009638e39238e38c00000002cb00f0491c741002242161839b6c00000000903d044001011042075f75e75c6c00000080080004004cf01a3174405004d958000000020001000f00f0185d031030c00058000000030000001020f4004113103d34d35400001450c000801000a4105133cc00b2cb4800000000001003c001100c00b0c00c00c338000000000020820001000c3cb0cf0c700e34000000000000000000c2c02800030820000800000000000000000002c000300000000008000000000000000000000a2402000001001000000000000000000000c00020000400400000000000000000000000020041440000000000000000000000000000031c2007004104180000000000000000000000100004000000000000000000000000005002101000000000000000000000000000003002000000000000000000000000000000001082001000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x23e0023d0023c0023b0023a00239002380023700236002350023400232002300022d0022b000000000000224002230022200221002200021f0021e0021d0021c0021b0021a00219002180021700215002120020d831f50020b0020a002090020800207819650023100204002030020200201001ff001fe001fd001fc001f4001f3001f27c5ac001f0001ef7b964001ed001ec001eb00214001e8001e7001e6001e4001e3001e2001e1001db769c3002337619375d7b759638a5d5801d4001d3001d2001f9001ce001cd001c9001c2705aa001c0001bf0021600213001bc7e9bb001ba001b9001b8001b7001b6001b5001b3001b20022f0022c001a7002116954969131001cf001a272da1001a00019d0019b0019a00190001e963960795d063130001cc0018a00189001880018700186001850018400181001fb001765d5475d12f00173001b100171001700016f0016e0016c0016b0016a001690015e001ca6d15c0015b0015a0015900158001570015600154001510019f0014400199001420016d001400013f001530013d0013b0013a0012c001140012a00129001280012700126001254906c000544883c00113000fb00111000cb001390010e0010d0010c0010900152000e2000f8000b20009a0003b0006a000520003a000f1000e100121000df000990008100069000db000d9000c8000b000098000c500068000c300038000af000ae00000000000000000000000960007e0009400093000920009100000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x41d41f41325341641b3192d641a1084202cc4154184191894173d72524141ce41241118d18c38e30c14a3cf4102cb0850c634d28a2491c71041860420410c3208145082000
  weights := 0x10
  losses := 0x0
  rows := 0x2000200020002000130018000f000e000d000b00080008000600060004000300010004000000000000000000000000
  cols := 0x2000200020002000130018000f000e000d000b00080008000600060004000300010004000000000000000000000000
  lefts := 0x11c004c0150015200dc011c01c200f802aa0232028c04e4
  rights := 0xe8010800fc010600fc00f800c600a00062004600000108

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_0_0 : Receipt 24 T24_0_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_1_0 : Table where
  a := 1
  tag := 0
  many := false
  shift := 334
  width := 6
  arity := 2
  slotBits := 10
  indexBits := 6
  handles := 0xc00c30c30c30c30c30c10c30030c300ac00002e21cc30c30c30c32a8e38e38e3a63a0000030010c1cc30c34c3279946a382082590000030c30c10c30c30c3008238e36a38e38c000000060b0078890003210004207de41474000000014c30c1c000c05a6dc69b69469a64000000d00000018010c01100c1006095d654000000004000c00600929430c01024901348000000000108000734730044c2500092493c00000000c000204c00030c3001cc00700038000000000034010008700728610710010400000000000000304004c0032c610a1041040000000000000000000091c71800000000420000000000000000002070071800860020020000000000000000000030001020000400000000000000000000000001040010000c00c3000000000000000000000080003000000000000000000000000000000180105004040000000000000000000000000080000000000000000000000000000000000080043001000000000000000000000000000002040001000000000000000000000000000000040001000000000000000000000000000082040001000000000000000000000000000000000000000000000
  slots := 0x23e000000023c0023b0023a00239002380023700236002350023400232002300022d0022b000000022500224002230022200221002200021f0021e0021d0021c0021b0021a00219002180021700215002120020d001f50020b0020a002090020800207002068c60500204002030020200201001ff001fe001fd001fc001f4001f3001f27c5ac001f0001ef001ee001ed001ec001eb00214001e8001e7001e6001e4001e3001e2001e1001db769c30023376193001d7759630022900200001d3001d2001f9001ce001cd001c9001c2001c1001c06fd7a0021600213001bc7e9bb001ba001b9001b8001b7001b6001b5001b3001b20022f0022c69d790021169549001a4001cf001a2001cb001a00019d0019b0019a00190001e963960001e5631307318b0018a00189001880019c00186001850018400181001fb5d95f5d5475d12f00173001b100171001700016f0016e0016c0016b0016a001690015e001ca001b40015b0015a00159001820015700156001540015167d455112d00199508fd00141001400013f0013e0013d0013b0013a0012c001144a8fc4a4e400128001270012600125001240012300122001130011200111000cb000b30009b000830006b00023000fa000f9000ca000f7000f60010a000f400052000f200022000e1000e00010b00099000dd000690005100021000c8000b000098000c500068000c3000c20000000039000000000000000000000009600095000660004e000360001e00000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x35b41839d35a41e41d2d73184203cf41941b4160c72d641441a41525238e2cd24e18c41320d18d41141210914b1c741024930c34d0412cb28a186208082145104000
  weights := 0x10
  losses := 0x0
  rows := 0x200020001c002000170016000f000e000e000c00080008000600060005000300000005000000000000000000000000
  cols := 0x200020001c002000170016000f000e000e000c00080008000600060005000300000005000000000000000000000000
  lefts := 0x104011c00a6015800ee00f601e0012002dc023802da04c8
  rights := 0x14e0134014c013801260124010c00d400a40066014e0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_1_0 : Receipt 24 T24_1_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_2_0 : Table where
  a := 2
  tag := 0
  many := false
  shift := 336
  width := 6
  arity := 2
  slotBits := 10
  indexBits := 6
  handles := 0x34d00d34d34d34d34d38d34034d36db0034d00034524d34d34d9d6820ae0820820a8000500328834d34804d369a277209a062590000d2886cd34d38d34d8c06a28208608208000000003420071c700051a0004df71c79d70000000024d20c6c000e08d6995985975954c000200000b00020028800d24d3403403543800000003c600d00a00d00d4d324d38e4914000000013c02c000e0cd20034d24e0092492400002c03c000304d00014d38028900a28a2800000000000c02800090012491001001040000000000012c000008d1c000010c1040000000000001400002c40001ca0400000c00000000000000000000002480000000c50000000000000000000000000071441800000820000000000000000000000071041860830820000000000000000000000000c00000010000000000000000000000000001400c00020000000000000000000000000000000000010000000000000000000000000000c30000010000000000000000000000000040830820010000000000000000000000000040c30020010000000000000000000000000000c3080001000000000000000000000000000000000000000000000
  slots := 0x2270023d0023c000000023a00239002380023700236002350023400232002300022d0022b002260020e001f60022300222885ae002200021f0021e0021d0021c0021b0021a00219002188aa17002150021200000831f50020b0020a002090020800207819658c60500204002030020200201001ff001fe001fd001fc001f4001f3001f2001f1001f07bd7c001ee001ed001ec001eb00214001e8001e7001e6001e4001e3001e2001e1001db769c3002337619375d7b75963002290020074d1b001d2001f9001ce001cd001c9001c2705aa70192001bf00216002136f1327e9bb001ba001b9001b8001b7001b6001b5001b3001b20022f0022c69d79002116954969131001cf001a272da1001a00019d0019b0019a00190001e963960001e50018c001cc0018a00189001880018700186001850018400181001fb5d95f5d547001745cd17001b100171001700016f0016e0016c0016b0016a001690015e001ca001b456d160015a0015900182001570015600154001510019f5112d00199508fd00141001400013f001530013d0013b0013a0012c60d2b000fc000e4000cc00127001260012500124000540003c0011300112444e3000cb000b30009b0010d0006b0002300152000e2000ca000f7000f60003b0006a000520003a00022000e1000c90005300099000dd000dc0005100021000c8000c7000c6000c5000c4000500003800000000ae00000000000000000000000960007e000660004e000360001e00000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x39c35b04335a41d41441b41c3192d63df41f4164204150c62534133cf41841a4194124172d721041104220e1ce10438e41024908228a30c34d2cb1861c72081450c3041000
  weights := 0x10
  losses := 0x0
  rows := 0x20002000200020001400180010000f000d000b00090008000600060004000400000002000000000000000000000000
  cols := 0x20002000200020001400180010000f000d000b00090008000600060004000400000002000000000000000000000000
  lefts := 0x5c0078011e01d0013e00f401de00c2031c027402800510
  rights := 0x150012e013401500126011e00f800ea0094015000200000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_2_0 : Receipt 24 T24_2_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_3_0 : Table where
  a := 3
  tag := 0
  many := false
  shift := 808
  width := 7
  arity := 2
  slotBits := 10
  indexBits := 7
  handles := 0xf1e3c00f1e3c78f1e3c78f1e0078f6f0a0801e3c2806d01b0f1e3cd8f6eddbb77eddbbe6eddc0000387911e3c78f163c00f7add63c76ddd3a66e5c0000209861e4478f1eb878f6e0d6b76edd6b76eddb8000000001e5c00e363c0086cd400068cd7b262c178000000135c5458f1e0001318b562b50ad529509d30000340000008000380008f4a900231e00d95366d10000000002a0001b008401d268079b003c59f0078f0000001000000800007489c1e0079b166c01a0e64c0000000170000016083c00b143ca80142c3870e50a00000000000003802600012002c5070600180063430000000000044004200040f002c0000000180000000000007001a00000003000b0e001830000081000008000000000000000000000000001800c0c080000000000000000000000000000a000020600002850000480000000000000000000007000c0010000002000000000000000000000000000300000051000000000000000000000000000000000706003010a0400200001000000000000000000000000000002000800000000000000000000000000000030004000000000000000000000000000000000000030a0428200080000000000000000000000000000203000400200080000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000
  slots := 0x227000000023c0023b0023a00000002380023700236002350023400232002300022d0022b002268960e001f60022300222885ae002200021f0021e0021d0021c0021b0021a00219002188aa1700215002120020d831f50020b0020a002090020881d7d00206002310020480d1d0020200201001ff001fe001fd001fc001f4001f37c9c4001f1001f0001ef7b964001ed001ec001eb851ea001e8001e7001e6001e4001e3001e2001e1001db769c30023376193001d7001d600229801d474d1b001d2001f9001ce001cd001c9001c2705aa001c0001bf00216002136f1327e9bb001ba001b9001b8001b7001b6001b5001b3001b20022f0022c69d790021169549001a473da3001a2001cb001a00019d0019b0019a00190001e963960001e5631307318b0018a00189001880019c00186001850018400181001fb5d95f5d5475d12f00173001b100171001700016f0016e0016c0016b0016a001690015e001ca6d15c56d160015a0015900182001570015600154001510019f5112d001990014200141001400013f001530013d0013b4e83d0012c001140012a000e4000cc000b40009c001250006c000540003c00113001550011100110001390009b0010d0010c0010900152000f9000ca000f7000f6000f50006a000520003a00022000e1000e00005300099000dd000dc00051000d9000c8000b00009800080000c40005000038000af0009700000000000000000000000960007e000940004e000360009100000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0xa2836d8408165c79f36acf3c40e503e2cb4d344100e1c40c440e40cc30c24949a540b8e9d40a903640d502d0a2903030c09242e5d022409081a2449025266869a264c8913e7cc991864b99040868d366c5153060f1e0e1c70e4080204060c4893468b1606180812a5458b0c1860c20402851428000
  weights := 0x20
  losses := 0x0
  rows := 0x400040003f0040002f00300020001b001a001600100010000b000b0007000600010006000000000000000000000000
  cols := 0x400040003f0040002f00300020001b001a001600100010000b000b0007000600010006000000000000000000000000
  lefts := 0xfc0176030c02ca02600346041401d806860588048609f8
  rights := 0x328031002d802c202f402ba0228021c032800fe007c0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_3_0 : Receipt 24 T24_3_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_4_0 : Table where
  a := 4
  tag := 0
  many := false
  shift := 766
  width := 7
  arity := 2
  slotBits := 10
  indexBits := 7
  handles := 0x2244891004489122449912200dc068fdf00224469a7a44d11224489168d1a346ed1a3478d1d802a0888b2208891224429124d183a72e1ab560ddb0022949112244d1026444916801ab468d19b264c988000000003e08000222458922c002f5cb55a1586d58000006801a455112200211006d4a9509d31b4c98e800094025001c0001a0000a2e60024221489f464448000000222200011003801100850110080f9f0078e80000000500001000070191360089a304400d1a34c8000000002c0001410440002844c00145c50a0000500000001600008802a0000b284c5100628180040c38000000000000080000091100400100628180000078000005800000000003800d1400180000c080000000000000000000600000020b0028009000c000000000000000000000000000000a000c38000001000000100000000000000000000000120000800000000010000000000000000000000000001c004000000000000000000000000000000200000000385040400000003000000000000000000000000000004000800000000000000000000000000000030204104000800000000000000000000000000000830a0410400080000000000000000000000000000003020400000080000000000000000000000000000000020400000000000000000000000000000000000000000000000000000000000
  slots := 0x2270020f001f70023b0023a00239002380000000236002350023400232002300022d0022b002268960e891f60022300222885ae002200021f0021e0021d0021c0021b0021a00219002188aa1700215002120020d831f50020b829c5002090020800207002068c6050020480d1d0020200201001ff001fe001fd001fc001f4001f3001f27c5ac7c1947bd7c001ee7b54c001ec001eb00214001e8001e7001e6001e4001e3001e2001e1001db769c30023300193001d7759638a5d5801d4001d3001d2001f9001ce001cd001c9001c2705aa001c0001bf0021684dbd001bc001fa001ba001b9001b8001b7001b6001b5001b3001b20022f0022c69d7900211001496913173da368901001cb001a00019d0019b0019a00190001e963960795d00018c001cc0018a00189001880019c00186001850018400181001fb5d95f5d54700174001736c59e00171001700016f0016e0016c0016b0016a001690015e001ca001b456d160015a0015900182001575589e00154001510019f5112d66543508fd00141001400013f0013e0013d4ec550013a0012c001144a8fc000e4001280012700126001250006c000540003c001130015500111000cb001390010e0010d0006b00023000fa000e2000f8000b2000f60003b0006a000520003a00022000e1001210005300099000dd0006900051000d9000c8000b000098000800006800050000c2000000009700000000000000000000000960007e000660004e000360009100000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0xfbe0618b2d3e7cf3d34d49a7409903e38e4bae40e5040186103f3efd035265438840c8e2140b4a1440c102f40d102e060d0212e8070e40a50233c789161e78e9d4094e1c3268d9b30609931e3c68d3264b1640808910e1c91234682041224a951830102162c1050c1808120402851428000
  weights := 0x20
  losses := 0x0
  rows := 0x400040003a0040002e002f0020001f001b001600100010000b000b0006000200010006000000000000000000000000
  cols := 0x400040003a0040002e002f0020001f001b001600100010000b000b0006000200010006000000000000000000000000
  lefts := 0x1bc01e201fa02e0027e02620448033805da051605e20924
  rights := 0x2fe02d6026602b6026c028001e002fe016600f0006a0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_4_0 : Receipt 24 T24_4_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_5_0 : Table where
  a := 5
  tag := 0
  many := false
  shift := 764
  width := 7
  arity := 2
  slotBits := 10
  indexBits := 7
  handles := 0x54a952a540152a54a952a01ac46b061802a540112a54a952a54a956cd5ab584d5ab582d600000d00152a34f2c58540157ed5f3d78d5dba72e1b802acc0152a7469566541106a01b356ad58b56ad5a8000000002a000341e1038066c80002ac56b05eb968000007962a54f2c560001500a93294ca53284e99280000060f00300001e00c1300900152a00a80448ca0000003002e18015005401520890953054c180080f8000003111a00680007841d3800a95365499b366cd000000000280000018540003254c061c400170000700000001000009001400010003800b102c00a0420180000000200002802c001150050980102c408102048000009002200000161c0101c140000004000000018000000001e000020000200123800a000000000001800000000000000000000001a346000400082040000000000000000000000000b000000502140800204000000000000000000000000000c00000000000000000000000000000000000000062848002140010000000000000000000000000400060038000040000000000000000000000000018000060c00100000000000000000000000000000000280000c00000040000000000000000000000000000000080c00000040000000000000000000000000000000000010000040000000000000000000000000000000000000000000000000000
  slots := 0x22700000001f7000000023a00239002380023700236000000023400232002300022d0022b002260020e891f6002230022200221002200021f0021e0021d0021c0021b0021a00219002188aa170021500212000000020c0020b829c5825ad8219581d7d00206002310020480d1d0020200201001ff001fe001fd001fc001f4001f37c9c47c5ac001f07bd7c001ee7b54c7b134001eb00214001e8001e7001e6001e4001e3001e2001e1001db001c3002337619375d7b759638a5d50020074d1b74903001f9001ce001cd001c9001c2705aa70192001bf0021600213001bc001fa001ba001b9001b8001b7001b6001b5001b3001b20022f0022c69d79002116954969131001cf001a2001cb001a00019d0019b0019a00190001e90018e001e50018c7318b6290000189001880018700186001850018400181001fb5d95f5d5475d12f5cd17001b100171001700016f0016e0016c0016b0016a001690015e001ca001b456d160015a001596095800157001565506e001510019f5112d00199508fd0016d001400013f0013e000854ec550013a0012c001140012a00129000cc00127001260012500124001230012200113448fb000e30013c001394389b000830006b00109000fa000e2000f8000b20009a0003b0006a000520003a000f1000e100121000df0009937481000dc000db00021000c8000c7000c6000c500068000c3000c2000000009700000000000000000000000960007e000940004e000360001e00000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0xf3c34d00823cf4d3538ad02840d903440b903b36d8c3028a5037410099330608a340ac30d2698a254098b973e7d03340c50252cb502d249102a2080ca0408c4101c709123c78591366c69b3a74e1c18300814080d1a2c581830e1cc991c38a95224468d285078f162c8100408408122428514283060810000
  weights := 0x20
  losses := 0x0
  rows := 0x400040003c00400027002e0020001d001c001600100010000b000b0007000500000005000000000000000000000000
  cols := 0x400040003c00400027002e0020001d001c001600100010000b000b0007000500000005000000000000000000000000
  lefts := 0x25401760200037e02dc02240486018e059804aa04cc0a30
  rights := 0x2fc02f602e802aa02ac025202fc01fc01940114009c0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_5_0 : Receipt 24 T24_5_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_6_0 : Table where
  a := 6
  tag := 0
  many := false
  shift := 766
  width := 7
  arity := 2
  slotBits := 10
  indexBits := 6
  handles := 0x514514514014514531c7fc7ef4051403c522109514514c77031ef1c71cf1d8001a385514514514014eb1c79e31e38df6c8050065451451053550ed00cf1c71cb1c71c400000005000135c5000c2f65652e9247a79005010005140134c001d02d52ca6ba6aa69a000180000140003005940160275005005149800250078200140140140247e38948a204e8400000004607c001521450075e71d01c71c6c000001a6400002940185d45c02ca2cb2072c00000000002005800140154cb14d0051450c000000200d0000000140004c00020091454800000001800000110102c02000000060403c00060002012000001ce00a20d0c00000c00c000000000000c00000000018000600004004000000000000000000b00a0030800820000000000000000000000050000000010000000000000000000000090082080070060000410000000000000000001450c3040001000000000000000000000000004103040001000000000000000000000000000000002000000000000000000000000000000003002000000000000000000000000000000000000001000000000000000000000000000000000000000000000
  slots := 0x22700000001f700000001c700239002380023700236002350023400232002300022d0022b002260020e0022400223889c6885ae881960021f0021e0021d0021c0021b869060022e002188aa1700215002120020d831f50020b0020a002090020800207002060023100204002030020200201001ff001fe001fd001fc001f4001f3001f2001f17c194001ef7b964001ed7b134001eb00214001e8001e7001e6001e4001e3001e2001e1001db001c3000007619375d7b75963002290020074d1b749037e5d1001ce001cd001c9001c2001aa701926fd7a00216002136f132001fa6e902001b9001b8001b7001b6001b5001b3001b20022f0022c69d790021169549001a4001cf68901001cb001a00019d0019b0019a00190001e90018e795d00018c001cc0018a624e8001880018700186001850018400181001fb5d95f5d5470017400173001b100171001700016f0016e0016c0016b0016a001690015e001ca6d15c56d160015a0015900182001575589e00154001510019f0014400199508fd00141001400013f54d3e000850013b0013a0012c60d14000fc00129000cc000b44989c000844906c00123001220011300155001110013c001390009b000834306b00109548fa000f93e0ca000f70009a000820006a000f30003a000f1000e1001210010b000de0008100069000db000d9000c8000c700098000c5000c4000500003800000000ae00000000000000000000000960007e0006600093000920001e00000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3ef8aaa30c4f9f145502e40d903e38e0d35162d02d40e86184100e2b26950283c8d03040b030b40a8821409471a2c59026408cf1e1e7870e366d0213a74e1c1e70a141e3cc992e5c993244902022441871020c180a28d1a04082042a5468d122460c0e1c183204030614282850204000
  weights := 0x20
  losses := 0x0
  rows := 0x400040003f00400027002b0020001f001d001600100010000b000b0002000600000002000000000000000000000000
  cols := 0x400040003f00400027002b0020001f001d001600100010000b000b0002000600000002000000000000000000000000
  lefts := 0x9e024801f403a4031a021e03e802d00568054e03fc0a60
  rights := 0x2fe02e402e202b802a402fe0214021401a6010800a40000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_6_0 : Receipt 24 T24_6_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_7_0 : Table where
  a := 7
  tag := 0
  many := false
  shift := 754
  width := 7
  arity := 2
  slotBits := 10
  indexBits := 6
  handles := 0x16596596596016cb2cbbcb2f4059601c596d80156596e7c032032cb2ef2e80d8a3c0196596596016832cbad32eb9e2adc0580d9659d6915c7596d40d32cb2cf2cb2c802c000058000d998000231012c288afba288058000559609b6c00160a0b6ca2baa9a289c000e02600f0006c008b5e50245807d75968c001f0062010160150164e286025f55501278001d01c6810400113114c059b6976596596400000181c000919600d5125c03d100f4cf3c00000000003c04000160150144004004100800000000004c018001245125008030c30c0000000003400002ca0003cf00e0000801020800000003003c000300000000e28000008008000000000000000000d34d30b00000410010000000000000000000000000200a0000030000000000000002400090090030010000000000000000000000000081c7180005040041000000000000000000000000103000000000000000000000000000000082003001000000000000000000000000000000003000000000000000000000000000000002000000000000000000000000000000000000000001000000000000000000000000000000000000000000000
  slots := 0x2270020f001f7001df001c700000002380023700236002350023400232002300022d0022b002260020e002240022300222885ae0019687d7e0021e0021d0021c0021b0021a0022e002180022a00215002120020d001f50020b0020a002090020800207002060000000204002030020200201001ff001fe001fd001fc001f4001f37c9c47c5ac7c1947bd7c7b964001ed001ec001eb00214001e8001e7001e6001e4001e3001e2001e1001db001c3002337619375d7b75963002290020074d1b74903001f9001ce001cd001c9001c2705aa701926fd7a0021600213001bc7e9bb001ba001b9001b8001b7001b6001b5001b3001b20022f0022c69d7900211695496913173da368901001cb001a00019d0019b0019a00190001e963960795d00018c7318b0018a00189001886718700186001850018400181001fb5d95f5d5475d12f5cd17001b100171001705bcb70016e0016c0016b0016a001690015e001ca6d15c56d16568fe0015900182001570015600154001510019f0014400199001420016d001400013f001530013d0013b0013a0012c0012b0012a4a4e40012849cb40009c001250012400123001220011300112000e300110001390009b0010d0006b0010900152000e2000f83dcb20009a0010a0006a000f30003a000f1000e1000e00010b0009900081000dc000db000d9000c8000b0000c6000800006800050000c200000000ae0000000000000000000000096000950006600093000920001e00000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x36dd03b3cf503540f8f3234b8810408d0370a2d0402494208165102640c502f40b0aaa1c4102a348448914550252e7502840910223e7cd1d38702043c78b163264993366d0203a74c182850d1a2e5c9122a5478f224468d162c387040870e1830408060c3060a1450a0204000
  weights := 0x20
  losses := 0x0
  rows := 0x450040003f00400029002b0020001e001a00160013000e000b000b0007000600000002000000000000000000000000
  cols := 0x450040003f00400029002b0020001e001a00160013000e000b000b0007000600000002000000000000000000000000
  lefts := 0x2460194032402c002ce02b203d201c6050c04f603ac0ac8
  rights := 0x2f202e602d402ea02f2025601fc01ea018800ce00960000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_7_0 : Receipt 24 T24_7_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_8_0 : Table where
  a := 8
  tag := 0
  many := false
  shift := 708
  width := 7
  arity := 2
  slotBits := 10
  indexBits := 7
  handles := 0x2850a142850a3700ddbc46ede1802850042287c09b1c54a147cdc03700ddbb782de00000286804050a20285001458fdf3d6edde3676e9c80280ca002840b94286c8946e01c376edd4366cd9a8008002002820009264430068cc50028c973160bd700280000c2a50d94280039400b16ac56a9429509d300004400b0018000280040e00946244000f80408010028182002c00014184c02320890944040f9f0010f00004c0001c000000058e9d3800a1b2e5cd193264c000020006020000e12500122e50b962c58011004488000000010000a800000202163c2031e3c10d04084000000000000098a00001140048006103c002040000000000002600000062c012224478000140001200080000070012003890000600000000000000000200080000000000000010000010003c40000240030000180000000000000000000702003460a00000050a1400000000000000000000000b00200070a0000008100000000000000c00a000000012200070a140040810200000000000003000000002020418508000000000000000000000000000000000020400000000000000000000000000000000000000000018000000000000000000000000000000000002000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x22700000001f7001df001c700000001970023700236002350023400232002300022d0022b002260020e891f60022300222885ae8819687d7e879660021d0021c0021b0021a0022e002180022a00215002120020d001f582ddd0020a002098219500207002060023100204002038090500201001ff001fe001fd001fc00000001f37c9c47c5ac001f0001ef7b9647b54c001ec001eb00214001e8001e7001e6001e4001e3001e2001e1001db769c3002337619375d7b759638a5d50020074d1b749037e5d1001ce001cd001c9001c2705aa001c0001bf0021684dbd001bc001fa001ba001b9001b8001b76d8a2001b5001b3001b2000000022c001a7002116954969131001cf6890172da1001a0674890019b0019a001907a58f63960001e5631307318b62900624e80018800187618a0001850018400181001fb5d95f00175001745cd17001b100171001700016f0016e0016c0016b0016a001690015e001ca6d15c56d160015a00159609580015700156001540015167d455112d66543508fd5b541500cd0013f0013e0013d0013b0013a0012c001140012a000e44a0cc49cb4001260008400124001230003c0011300112001110013c001394389b000830006b0010900152000e2000ca000b20009a000820006a000f30003a000f1000e1000c90010b000de00081000dc00051000d9000c8000b00009800080000c4000c3000c2000af000970007f00000000ab000aa00096000000009400093000920009100000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0xeba34d058b34d4f33249503440dd03040cd0352e98b2c410103e3ef868e2ea50281240b1b409502740c502e40b0ba50a2902a2ca8ea0348d0213060b9e2a60f1e387091c3e7cc9c3a74a143264619366cb97264d0202448d1a2a54b16224468d1c384890810387102060c0a14102060c0810c188101428000
  weights := 0x20
  losses := 0x0
  rows := 0x400040003f003f0028002b001f001d001a001600100010000b000b0007000400020002000000000000000000000000
  cols := 0x400040003f003f0028002b001f001d001a001600100010000b000b0007000400020002000000000000000000000000
  lefts := 0x1ea00fc032a038e027401a204320194058a0502038a0a38
  rights := 0x2c402be02b002c40286027201fe01f6015800dc006a0000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_8_0 : Receipt 24 T24_8_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_9_0 : Table where
  a := 9
  tag := 0
  many := false
  shift := 690
  width := 7
  arity := 3
  slotBits := 10
  indexBits := 6
  handles := 0x175d75d7baebae03bbaee805d72085cb5d7697e57bae02e038baedeed800011572175d75d70175ee5f5d2ebaed33c805da0175c25d75ce5d7c40c2ebaebeebaeb802000005c90115cb1823ad244b2baeaa689c05d80260d71d75c002501791e8a28a38a218000000000e0005c00120a10205c57db5d77805c000040001754b01545d7140116db58e6c05c80000000000100105565d54914924924800000076000184570165976804d14540d46400050000005c05c00140560180c00cc0c204000000000430d4400570160090cc11500000000000a1c00003530005074d30001c100004000000004004100000000000c0410410000000000000000010000124500c00000071c03c000000000e34c2c000800500a0000061860000000000000000090000001c60000000000000000000000090470070401c60000000000000000000000000000022001c6000000000000000000000000000005000000000000000000000000000000000003001000000000000000000000000000000103001000000000000000000000000000000002001000000000000000000000000000000000000000000000000000
  slots := 0x89c0000000000007dc00001df0000071c00000000000065c000017f000008d80000235000008d00000232000008c00000000000008ac00002260022583800891f60000088c00889c60000088400002200021f5f8000021e0021d538000021c0000086c000021a000008b80000218000008a8000021500000848000020d00000830000020b000008280000209000008200000207000008180000231000008100000203000008080000201000007fc00001fe000007f400001fc000007d000001f3001f271000001f1000007c000001ef001ee59000001ed000007b0007ad1c0000085000001e80000079c00001e60000079000001e30000078800001e10000076c00769c3000008cc00761930000075c00759630022975400801d4001d346c0074903001f974400001ce0000073400001c90000070800705aa0000070000001bf000008580000213001bc4c800001fa000006e800001b9001b834800001b7000006d800001b5000006cc00001b2000008bc000022c0000069c0000211000005240069131001cf68c00689010000072c00680d100000674000019b000006680000190001e963c0063960001e57400063130001cc62c0062900001893a000620d00000067000618a00000061400001840000060400001fb0017657c0000147001744bc005cd176c59e5c800001710017033c000016f0016e27c000016c000005ac000016a000005a4000015e00000728006d15c0015b458000015a000005640000182001572d8005589e0000055000001510000067c005112d0019950c0000142000005b40000140000004fc0000153000004f4000013b0013a0f4000012c0000060c000012a00000390004a0cc0000049c004989c00125210004906c00000150000003c0000044c00555120011138c004f110000004e4000009b0010d20c000010c00000424000015200000388003e0ca000003dc00000f6000003d400000f400000148000003a0000008800000e10000009000000b10000026400000810000037000000db0000036400000c8000002c000000980000020000000c40000030c00000c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3cf0d35366d03f40e90352cb503040d081e38e0a2832850402a98b1b409891940850254088b1632650290a2902a2a8058d3c784102a70a993870e9d26548914080d1a162ca950a14c181a349120c20b9728503871c381831e3c1021020081081030620404891428000
  weights := 0x20
  losses := 0x0
  rows := 0x400040004000400027002b0020001d0018001600100010000b000b0008000200000000000000000000000000000000
  cols := 0x400040004000400027002b0020001d0018001600100010000b000b0008000200000000000000000000000000000000
  lefts := 0x17e01b4038802a00224024002ea023005d2052404760a40
  rights := 0x286027402b202b202a0025e01e601d2017e00ce00900000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_9_0 : Receipt 24 T24_9_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_10_0 : Table where
  a := 10
  tag := 0
  many := false
  shift := 632
  width := 7
  arity := 2
  slotBits := 10
  indexBits := 6
  handles := 0x55556cb2cb2cb3103be805550001ae55b555555dac02ce6cb2ce2cdc00005554ca555555015576d74ceccb1c2fa8056e01554e555555555b0092cb2cb6cb2cb0000000056000130e00656b00d02aa28a68a005539c701539d5400050558e69648a38a284018000000700054056031f01e74055b55544054300014901500601501c5580156db0916c05400002c000001611964b0056823586186005400001c00191150000976005c21452851400000000000005801d20020064004004100000000000010001800150001400000800802000000000002401820011400100400410000000000000005130122d10001d00020000403c000000000000038700008d0400c30c30030c000000000b30b1c000a0000091081001040000000000040001c60020010000000000000000000000000000410050800c00010c00030c00000000000000000000010000000000000000000000000000000020010040030000000000000000000000000000000c0003000000000000000000000000002001000000000000000000000000000000000040000000000000000000000000000000000000000000000000000
  slots := 0x22700000001f700000001c7001af001970017f00167002350023400232002300022d000000022600000001f600223889c600221881960021f0021e0021d0021c0021b0021a0022e002188aa1700215002120020d0020c0020b829c5002090020800207002060023100204002030020200201001ff001fe001fd001fc001f4001f37c9c4001f1001f0001ef001ee001ed001ec001eb00214001e8001e7001e6001e4001e3001e2001e1001db001da002337619375d7b7596300229801d4001d3001d2001f9001ce001cd001c9001c2705aa70192001bf00216002136f1327e9bb001ba001b96e0d26dcba001b6001b5001b3001b20022f0022c001a700211001a5001a468d1968901001cb680d10019d0019b0019a00190001e963960795d00018c001cc6290000189620d00019c00186001850018400181001fb5d95f5d5475d12f5cd176c572000e75c0cf5bcb75b89f0016c0016b0016a001690015e001ca001b456d16568fe564e60018255cb65589e001540015167d450014400199508fd0016d001400013f001530013d0013b0013a0012c60d14000fc00129000cc000b40009c001250006c001230003c0011300155000e3001100010f0009b0010d0010c00023001523e4e2000f8000b2000f6000820006a000f30003a000f1000e100121000df37899000dd000dc00051000d9000c8000c7000c6000c500068000c3000c200000000da000000000000000000000009600095000660004e000920009100000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x34d49a60a28e3940d502240e069a40dd02d40e902c2aa8f1e287104040b9029348d0231830ba6389d030409502a2e60f9f206c40b3060f2434688911a34b160408e1c408078f0204e9d326470e0c28d9b162cb9710209930e1c48908109122a541830a148101428000
  weights := 0x20
  losses := 0x0
  rows := 0x400040003b00400024002b0020001b00170016000f0010000b000b0006000400000006000000000000000000000000
  cols := 0x400040003b00400024002b0020001b00170016000f0010000b000b0006000400000006000000000000000000000000
  lefts := 0x10201c0021e021202d8030403bc02b205d80494043809d0
  rights := 0x2240278026a0278024e0230020e01ba012a00a000000006

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_10_0 : Receipt 24 T24_10_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private def T24_11_0 : Table where
  a := 11
  tag := 0
  many := false
  shift := 686
  width := 7
  arity := 3
  slotBits := 10
  indexBits := 6
  handles := 0x15a69a69a69a73a40000555317554555555555566029cb1a69c29b4000000f5555d555501555556aba9beeb6cac054a795555551555555540aa99e9a279e79c030000011a00e39500156600096192082380054800059510d5420151018628218208207c054028000700044055335e01d14054d55540054000014201561c00701b24500434d3da34054000014000a01548e00048b21564d34d3405400000000180150000000400532134934c05400000000003005d40000800001c31c70400000000000441402150405800070040012400000000000005510005001c60070400800000000000133d20114100001c300c04104504000000000001030400f00004000108200208000000000038d3002cb00a0060090051450000000000000002011c4001005000000000000000000000007002002006000001080000080000000000000000004000005000000000000000000000000000000040000002000000000000000000000000004000080002000000000000000000000000002003000002000000000000000000000000000040000000000000000000000000000000000000000000000000000
  slots := 0x89c0000000000007dc00001df0000071c00001af0000065c000017f0000059c000014f000008d00000232000008c0000022d000008ac00002260000089400891f60000088c00889c60000088400002200000087c000021e00000874000021c0000086c000021a000008b800002180000085c00002150000084800000000020c7d4000020b0000082800825ad000008200000207000008180000231000008100000203000008080000201000007fc00001fe000007f400001fc000007d000001f3000007c800001f1000007c000001ef000007b800001ed000007b000001eb0000085000001e80000079c00001e60000079000001e30000078800001e10000076c00769c3000008cc0076193001d75ec00001d60000000000801d40000074c00001d2000007e400001ce0000073400001c90000070800705aa001c064800001bf002166f80000213000006f0007e9bb001ba40800001b9000006e000001b7000006d800001b5000006cc00001b2000008bc000022c0000069c0000211000006940069131001cf68c00689010000072c00680d100000674000019b0000066800001907a58f5e00063960000007940063130000007300062900001893a000620d00000067000618a00000061400001840000060400001fb000005d8005d547001744bc0000117000006c4005c4e70017033c005bcb7000005b8000016c000005ac000016a000005a4000015e0000072800001b40000045800000fe001593980000182001572d8005589e0000055000001510019f514005112d0000066400000fd0016d50400000cd000002d40000153000004f4000013b000004e8000012c001834ac00000fc0012939000000cc000002d0004989c00000210000012400000150004883c0000044c000015500000444004f110000004e4000010e00000434000006b0000008c0000152000003e4003e0ca000002c8003d89a000003d400000f4000003cc003c83a000003c400000e100000484000010b0000037800000dd0000037000000510000036400000c8000002c000000c60000020000000c40000030c00000c20000000000000da00000000000000000000000000000000000258000009500000198000004e000000d80000091000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3ae8fbf34d103440bd03a40d479f3298aab410102740f90300a2cd25409102640a90252494993020cc181644b971c383873a7440840809122a54a143e7cc991830f1e346858b22441020c1868d1e3c183020481012242851428000
  weights := 0x20
  losses := 0x0
  rows := 0x400040003b003f002600260020001b001b001600100010000b000b0006000200000006000000000000000000000000
  cols := 0x400040003b003f002600260020001b001b001600100010000b000b0006000200000006000000000000000000000000
  lefts := 0x1aa02a401b8033c019e020e03e802960628048604fe0968
  rights := 0x2ae0228026e029802ae027402320214016c00dc00740000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT24_11_0 : Receipt 24 T24_11_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 5) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 10) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board24 (p : Equiv.Perm (Fin 24)) (hr : Turn p) : Success p := by
  have he : Even 24 := ⟨12,rfl⟩
  refine normalize ?_ he hr
  intro q hq lt
  have choices : (q 0).val = 0 ∨ (q 0).val = 1 ∨ (q 0).val = 2 ∨ (q 0).val = 3 ∨ (q 0).val = 4 ∨ (q 0).val = 5 ∨ (q 0).val = 6 ∨ (q 0).val = 7 ∨ (q 0).val = 8 ∨ (q 0).val = 9 ∨ (q 0).val = 10 ∨ (q 0).val = 11 := by omega
  rcases choices with h|h|h|h|h|h|h|h|h|h|h|h
  · exact useOne he paidT24_0_0 (a := 0) rfl rfl q hq h
  · exact useOne he paidT24_1_0 (a := 1) rfl rfl q hq h
  · exact useOne he paidT24_2_0 (a := 2) rfl rfl q hq h
  · exact useOne he paidT24_3_0 (a := 3) rfl rfl q hq h
  · exact useOne he paidT24_4_0 (a := 4) rfl rfl q hq h
  · exact useOne he paidT24_5_0 (a := 5) rfl rfl q hq h
  · exact useOne he paidT24_6_0 (a := 6) rfl rfl q hq h
  · exact useOne he paidT24_7_0 (a := 7) rfl rfl q hq h
  · exact useOne he paidT24_8_0 (a := 8) rfl rfl q hq h
  · exact useOne he paidT24_9_0 (a := 9) rfl rfl q hq h
  · exact useOne he paidT24_10_0 (a := 10) rfl rfl q hq h
  · exact useOne he paidT24_11_0 (a := 11) rfl rfl q hq h

private def T26_26_0 : Table where
  a := 26
  tag := 0
  many := false
  shift := 1710
  width := 8
  arity := 2
  slotBits := 10
  indexBits := 7
  handles := 0x4d59ea340f1e3c78f1e3cede3b9eeddbb9ceddbb9a0004c9728f343c78f1e3c78f3b78eddbb76eddbb7725d8001208c68e1a3468cf5e808d180008ade2426f0dbc282000400079fb27c79e9e3c7953b78ed5ba5671d3970ddb0000000353cd0f335401931200182f5c9572e5cb96ac3e015a9544149e3c7801e0078f284e992a44890124489120000000230000f0b00082a200010a10000f1e3c780203e0000000004002a781003a0001c006cd1a3468d053468c8000000110c0001300609802650013264c980264c9972c00000220000026000130054994004c993004c993121c9000000880200048f0400009122448e122448900244891a000000000600140000b0a2800012242800a14405000838000000060000000040028000140050a142850a002850400000000000000001020a1428500142850a142850a14000000000000000000000100000020004080020408000060000000000000000102000010200081020408102040808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x2a2002a1002a00029fa7a210029d0029c0029b0029a00299002980029700296002950029300291002900028e0028d0028b00288a1e6ea1a5400285a1220002830028200281002800027f0027e0027d0027c0027a0027900278002760027500274002710026d0026c0026b9aa1f002690026800267999b79959d0029400263002620028c0025e0025b0025900252946389421e93e040024e935d00024c0024b0024a92568002480024700246972450024496243002410023e002378da1d002358d1e98cdcf0027b8c59b8c18197e2f002730022d0022c0022b002290022800227002260021c0021b0021a0029200218002770021600215002140021390212002100020f0020e0020c0020b0020a0020900201801e70028f7f9b37f5997f17f002570022a001f9001f800223001f4001f3001ef001e6795cc0027278d98002420023f001e000224001de001dd001dc001db001da001d9001d7001d60025d969ca725970023d71d6371949001f571115001c3001c2001bf001bd001bc001b0002116b97c835ad6b148001f26a914001a9001a8001be001a6001a5001a4001a1002256517b64d61649476452d755900018f0018e0018d0018c0018a0018900188001870017a001f076146001770017600175001a20017300172001700016d001c157945001bb571110015b0015a001590015800157001550015400144001a35091000141001400013f0013e0013d0013c0013b0013a00129001710012700126001530012400123001220011f5b90e0010d0010c0010b0010a001090010800107001060010500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x1e1e3e3e407d40683f7f191920203a3a3d7a1f1f3b3b3f3f39723f6d3b693e7d2d5a02022a2a28282f2f406c4080407e30602f5f3f7e405215153c3c2d2d393933334059406d406424492b4c010131310303404540700f0f405b40671717181840491b36204040402929405f404c404313270404313618242525364936363536101006061616050512240c0c1a1a2727242412120d1b0e0e1b1b09120709090904090000
  weights := 0x40
  losses := 0x400040003f004000400040004000400036003600240027001b001b000900090000000000000000000000000000000000000000
  rows := 0x800080007f007f0065006800400044003700370025001c001c001c000a000a0000000000000000000000000000000000000000
  cols := 0x800080007f007f0065006800400044003700370025001c001c001c000a000a0000000000000000000000000000000000000000
  lefts := 0x5ca0226052805920548064003500aee09200a28097c0e2c0cca
  rights := 0x698069406ae065405fe05ca05e20544048e037a027601420000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT26_26_0 : Receipt 26 T26_26_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board26 (p : Equiv.Perm (Fin 26)) (hr : Turn p) : Success p := by
  have he : Even 26 := ⟨13,rfl⟩
  exact useFree he hr paidT26_26_0 (by decide) rfl

private def T28_28_0 : Table where
  a := 28
  tag := 0
  many := false
  shift := 1102
  width := 7
  arity := 1
  slotBits := 10
  indexBits := 6
  handles := 0xd013c0d2cd34d34d34d3685e8a28a28a28a28a0000d06f36e34d34d34d34d357a28a288e8a28b6ca00000acd00d34d34d34d00d368a80a28a28a68a29a0000000d34d34d34d34d34d0283679a69a69a65e590000000000d00d34d30d0003630008a085c82181c6c000000000d00d00d34034034d5d701c01071c7de74000000000034d34000034d00035c69b69a69a69960000000000000d34d00d00d5d75005965964d659654000000000000034000d34d0005140002d34cb25244000000000000000d34034001000f34d34d34e34d18000000000000000000034034d00b0093802492490c000000000000000000d00d00c00b2490092492822400000000000000000000082071801451450851451400000000000000000000030000c3080082082082080000000000000000000000003003002080081082040000000000000000000000004003082082082082000000000000000000000000000040040001041001040000000000000000000000000000041041001041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x30e0030cc2f0ac2708c1f06c1704c0f01c02febf6fcbeef7bdaf2bc6f0bbeeebb6ecbaeeaba6e8b9ee6b92e3b8ae1b7addb72d9b56d4002d2b46d0b3eceb36ccbfecab26c8b1ec5b0ec2b02bfaf6b8adeb6ad6b4aceb2ac6b0abeaebe2acaaaa9aa2a6a96a4a8400a6800a6297a5a95a52f9b7e91a42bea3289a1e7ec0a7cb967a9e6e09deda9d6749ce72a2a70a1a6d9aa619825fbeaf5aae5b96a8da8e5795a5594e52946509124390ac4902a78fa3d8f23b9b2388de368d2338ca3189edbb062488e22a165487e1e9361a8661582a09a8a079ba6b8124e80a01801ff7f9fd7edfaa2e887ae697a5e886de685de4785df779d08e5ce8d5cc861ca725c8781c6715c47064f6c9b16c1af7e5ad6b1ab6a9a869da669596859fc64d92645c263d8e6318978d78775766a5745cd8b5c56f5b95c70d5a5655855d565555454d524fd8d4f5705b53a4e5384d58a4852047d1e4d91c46d1a46400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x810224468d3ef8c31387103140e904040ad03f40ecfbf40f102f40d90372490cac208102c408d02a228879e40b902930a50213c78209207902440884894080f9f3a74306366cd1a3264b972a543890e1c2040408000
  weights := 0x20
  losses := 0x2000200020002000200020002000200020002000200020001a000700070007000200020000000000000000000000000000000000000000
  rows := 0x400040004000400038002d002b002a001f0020001c001c0016000500050005000300030000000000000000000000000000000000000000
  cols := 0x400040004000400038002d002b002a001f0020001c001c0016000500050005000300030000000000000000000000000000000000000000
  lefts := 0x31e02cc02520410032805bc04a80462050807b006f207b2078a
  rights := 0x37a03d003a603c00386038a037e032202bc024601ae011400800000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT28_28_0 : Receipt 28 T28_28_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board28 (p : Equiv.Perm (Fin 28)) (hr : Turn p) : Success p := by
  have he : Even 28 := ⟨14,rfl⟩
  exact useFree he hr paidT28_28_0 (by decide) rfl

private def T30_30_0 : Table where
  a := 30
  tag := 0
  many := false
  shift := 494
  width := 6
  arity := 1
  slotBits := 10
  indexBits := 6
  handles := 0x10010150410410410410428b2a7eaaaaaaaaaaaaba8001040000e41041041041042aa6a02aaaaaaaaaaaaaa800003d0010010410410400410aaa02aa80aaa864aaaa400000100d04104100104104220009a899f9e59a681b9400000002504100104104100247e484082086086081f8000000000104104104100104240207e08617a18618e284000000000011041001040000081f00061e79079d7106800000000000100000104004006d44d401001041041a6400000000000004104000004180005154cf4d34d33975800000000000000004100100155544c041041031049044000000000000000040001041000034f00030c30928730000000000000000001040040001000e3cf3cf3c33cf24000000000000000000000038038d00d00a1c028828a14000000000000000000000c00c00b00b20800820810220000000000000000000000000a2892001c71c70871c71c0000000000000000000000006000143080082102082080000000000000000000000000003003002080080082000000000000000000000000000002002041041041041000000000000000000000000000000000000000000000000000000000000000000000000000000041041001041040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x38200380dff7edf77cdef7ade778ddf76dcf71dc36fdb36bdab67d936300000d835fd7b5dd735bd6b59d6357d5b55d536ed434fd374ad17440034200340cff3ecf73ccef72ce737cdb34ccf4bcc72dcb326c9724c8f22c8720dd31ec771cc6f1ad3b17c5b15c4b11c430dc1f06c1704dd702c0700bfefeda6fcbeefabe6f7bd6f4bcaf1bbee8b9ee6b96e4b8ee2d46e0b7edecbadcb6ad9b62d6b56d4b46c9b22c7b1b6db12c3d272fc4ebfafaf0aeab7ad6aace352da2a6a9714a8f0ea86a0a7e9eae29cad299a5a8ba2a89cc32bb6e85a12bbb4e81a027f9f67c9ee7ad326b9aaf69a2d799a6599263a626097e5e9725b96a599370fbce4a92648ace7e916449de408fe3b8ba2db4a2ba6a978a27889a258922388a2187e1eae6b68369582e0a906088f60680e01801f0985ee975ec8f9ea7a5e8809e6795e478679741cf739cd875cb729c9721c6715c470db28f2206bdae6b5e26adaa6a1a5815927fd9071d8e635a762d896217478d725c5705bd6e5b56c5ad6a001a9000000000000000001a64d5344cd32001304bd2e4b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x41b3dd42041d41f35a41e3de41c29341641841a4194173542d74142101cf4152ce1cc4134124113d025041038e3cf34d30c28a2cb2492081c71471040821450c3041000
  weights := 0x10
  losses := 0x1000100010001000100010001000100010001000100010000f000c000b000500050003000000010000000000000000000000000000000000000000
  rows := 0x2000200020001f001b00190018001100120011000d000f000c00090008000400040002000100020000000000000000000000000000000000000000
  cols := 0x2000200020001f001b00190018001100120011000d000f000c00090008000400040002000100020000000000000000000000000000000000000000
  lefts := 0xbc007a009201680108022401ce018e01d0032a0316030202f0039603a2
  rights := 0x1ee01ee01ee01d601e601e201be01ca0192015e011e00d4008e00400000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT30_30_0 : Receipt 30 T30_30_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board30 (p : Equiv.Perm (Fin 30)) (hr : Turn p) : Success p := by
  have he : Even 30 := ⟨15,rfl⟩
  exact useFree he hr paidT30_30_0 (by decide) rfl

private def T32_32_0 : Table where
  a := 32
  tag := 0
  many := false
  shift := 580
  width := 6
  arity := 1
  slotBits := 10
  indexBits := 6
  handles := 0x8008b08208208208208208ae86689a8a28768828a28a00000200208208208208208208ac8a28a1da28a28828a28a00000008208a88888208208008228028028a27a68a289a3a00000008888208208208208208a279e60257608209247648c000000088800820820820820064082002084075d79175d4400000000082082082080000080080008207517dd75d78874000000000000820800000020800821120065965921971b68000000000000800820820800821101145165965965921964000000000000034d00d00d3400006180005965575955134800000000000000080000082004402082080070071c71d03c00000000000000002082000002080001c71cb1ce1c73473000000000000000000002080080082081c01871c71071c71c000000000000000000020000820b00028a0000ca2830c12400000000000000000000082002000070071861861811861400000000000000000000000001001040030030400c30c30400000000000000000000000040040040030c30030c30400c00000000000000000000000000030c30c0082082002082080000000000000000000000000001000041000000000000000000000000000000000000000000001001000000000000000000000000000000000000000000001001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x3fe003fcfeffafe7f8fdff6fd7f4fcff2fc3effbbebfabe9f9be4003dd003dbf6bd9f63d7f5bd5f53d3f4bd1f43cff3bcdf33cbf27c8f1bc4f0fc2003bceefbaee7b8edfb6ed7b4ecfb2fb7b0f9fe1eaba9e9ba5e93a1e739be6b99e6397e5b95e5393e4b91e438fe3b8de33a8e2387e1782def7a00378ddf76dd774dcf72dc7acdbf6ddb36ada783d9f63d8b5ad6758d5f56d5754ebbcaf8b50f074ee1b4bd2b49d1b45d1341fc738cdf36ebfe8f97c7cc730e8f2ecb72ccaf29c9f26c9323c8718fb316c5714c4f12e2710c3f0ed930cc2b09c2306c1704c06f7bdbe3bd3a7bcaf1e0765d1eedbb322ba2e5b8ed6f178ae8ad2b4748b3f42b36ccb2ecab9ac8b8ac5b0ab5ad2b3d9b61c2eafabae9c0eabaaaa9a9ea6a96a4e1293a4b28a4307a3a8da328bb1288a1e86a1283a0a819cf43c96709be6eb86a89ae6aa86669966194a51c0a4fb1ac3932a292a499224791a4590e42b9ee48bec18b62c99e2a98e288962388a10a260ea160c9920a826088920681604806a37b9ed7b1eb905e97a1e7799e478de2785ce98a4472dca00000000000000089dac885aa0000000000000000018c80d8a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x8241214541a42041f41c41b3de41830c41941e41141741d2952113d541535134f35034e2501cf14a41630f10824f34d18928a2491c94103cf38e1872081c7186041000
  weights := 0x10
  losses := 0x100010001000100010001000100010000d00100010001000100010000800080007000100010001000000000000000000000000000000000000000000000000
  rows := 0x2000200020001f001e001e001600160011001000100010000a000f000800080007000100010001000100010000000000000000000000000000000000000000
  cols := 0x2000200020001f001e001e001600160011001000100010000a000f000800080007000100010001000100010000000000000000000000000000000000000000
  lefts := 0x126000001900092023401e001c601600362025202da03140418038404500418
  rights := 0x1ea01fc01fc020a020001fc01f601f401d601a6015e012000d8008800400000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT32_32_0 : Receipt 32 T32_32_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board32 (p : Equiv.Perm (Fin 32)) (hr : Turn p) : Success p := by
  have he : Even 32 := ⟨16,rfl⟩
  exact useFree he hr paidT32_32_0 (by decide) rfl

private def T34_34_0 : Table where
  a := 34
  tag := 0
  many := false
  shift := 308
  width := 5
  arity := 1
  slotBits := 11
  indexBits := 5
  handles := 0x20074a0e84210842108421f69db16b5ad6b62d6a8001420c0420c8421084211645ad3b5816b62d6b5ac000048021084210842100459f6982d6b02d6cdab6b00000210842108421084200805b18c2318c62b8c63000000042108421084210805b3506016c5678c6213c000000008421080210802000422b505615ad6b59d5e0000000004842008020084010045415982735aef3580000000002108421080001605400ad6af456b57a2800000000000021080000044c0f42d605ad0b52e5158000000000000800108420107ac08421084210e3a1a0000000000000128020084000042800528ca5194c30000000000000002000021005810a5280a01d4a3a860000000000000000421000010a000e7398e739d27480000000000000000004200b0294a500c739c6739ce00000000000000000014002946000c60006948c4148000000000000000000021004000701cc6318c131840000000000000000000000006018c030082010842000000000000000000000000500c0300c42008420008000000000000000000000000031884010842008421000000000000000000000000004000840000000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x9040024047f8fd1f63e47b8f51e63c4778ed1d63a4738e51c63746d8d51a633c658c91822fc5e8ba0022dc5a8b31622bc568ab15229c528a113e2744d89912a2444588710a1ec3c0010ea1cc3886f0da1ac348670ca18c7085d0b61642985109e124228350660c41782d0560a4138250460840f81d1b2064688150260440780b012014007feff9fbbf67eafd1f9bf27e2fc1f7bee7dafb215bea84b07df23e37c0f7def3db7a8f4de93d17a1145e73cd79912de5447888f1de33c5788f89e03bf77aee9d8bb075eeba37bac8d6eaa31ba874ef99d2ba3744e81cfbbb73ae65cc38e71ae31c5b8a712e21f4406840e11feb8277cdfdbf37d6f4de5bc37585eda9b4b687d310611c036c6d89eeb606bed79aeb5b6b2d61ab3556a6d223344668ad11a1b42782d019fb3e734cf19d339670cd99ab34662c9592421644f859031f772e6dbdb1b634d518b313622c0a00bc27b8bf97eb7c5f6dd97caf85eebd98a2f4620bc5772df5bcb75ce397676b656c317666b556a2d35a2b4167ace778aed5d35a570cdd5b2b5568acd782b055eab9562ab554aa54cb776aea594aa9461eb4948a90596a3145a874ec9d5992735e4bbd382cc4dc9b53626b4d49a533a6662ac4928aed49e93946a4c51292923a454888c158a2e55a8b14522a4528a12322644a89110acd41882d052094ca81d0320540880900a003fe7a9442683ce7980000000000000000492718001c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x4390f3b110434cd430c921d0b428882a067424e721108318a51942218c4208400
  weights := 0x8
  losses := 0x8000800080008000800080008000800080008000800080008000800070008000300030003000100010000000000000000000000000000000000000000000000000000
  rows := 0x100010001000100010000e000d000e000a0009000800080007000700050006000300030003000100010001000100010000000000000000000000000000000000000000
  cols := 0x100010001000100010000e000d000e000a0009000800080007000700050006000300030003000100010001000100010000000000000000000000000000000000000000
  lefts := 0xba002200c200aa00aa00a8014c0110015a0128018a01cc01f601b201f40204
  rights := 0x104010e011401160112011601160112010a00f000d200b40090006a004400200000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT34_34_0 : Receipt 34 T34_34_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 16) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board34 (p : Equiv.Perm (Fin 34)) (hr : Turn p) : Success p := by
  have he : Even 34 := ⟨17,rfl⟩
  exact useFree he hr paidT34_34_0 (by decide) rfl

private def T36_36_0 : Table where
  a := 36
  tag := 0
  many := false
  shift := 278
  width := 5
  arity := 1
  slotBits := 11
  indexBits := 5
  handles := 0x282a0294a5294a5294a52a5d6f73def7bdef71def7a000c0a5294a5294a5294a5295def41def7bdff7bdefbe0000ea0a94a5294a5294a029525775def73defbb9ef7400000b5294a5294a5294a52a5de83bdf741dce7b9ef740000000280a5280a5014a5001d901a0d6b40c6a5cdca40000000294a5294a529400280a06739d6b5ac69bad6a4000000001605014a50140500196601804a5264a52632c0000000000a5294a0294a02800ce31805db293652ad94000000000000294a0280a02940901ad031806314cad26000000000000014a0014a00012034006318a5b18c52e2000000000000000a528000014d0318c5014a5410a7a1c000000000000000a0014a5280d6b00c5a94a5294a2a1400000000000000005280a029400016b000e83a107420c000000000000000002800029405016b4200801d073a0800000000000000000014a5000059c00318c6318c631880000000000000000000005280a02108380c739c8739d20000000000000000000004000839800210001908318c80000000000000000000000210040007018c6318c33186000000000000000000000000002008400c031806318c2000000000000000000000000050100400c6300c63084600000000000000000000000000010841806318c2318c40000000000000000000000000000800084200840108020000000000000000000000000000001004010802008400000000000000000000000000000002004210842108400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0xa1d43686000a1542684507a0d41682503a054067f4fd9f93ea7ccf89ef3d67a4f39df3ba76cea0013a273ce69cb39271ce29c33826fcde9bb3726d4d89af34e694d199d336664c598930e614c19812fe5f4bd9792ee5d4b99713ee5b4b59692ce584af9592ae54ca794d2824fc9e93b2724dc9a9332624bc9692b25249c9292123e6848d91922a444859072080047a0011e23bc769ff1d239cd98e31c237cb28d91ae64c678cd196314608ad1562a4538a51462844f89d1366a4f28952ba244aa88d116224438831021f43c8770ea18d0085f36e16c2c8573da14cf084f32e34c248c71760f41d8350660c41581902e054098112460340580922e01487908ffdff3fd7f9071fc3f77eafc8003e67caf9258be295af8252bde7bb081edbd97b0f59eabf37a6f3de74d6782f0267cca77aef2114428bcee21cbb67ececdd93b175ceb5d63a99e2e71cdb9a84720630c3f72ae520bb92722e41c7b8d716e29c438770ade2544866eadd1b9b727f2dc1b7b6e7a0db1b53696d0d99b2b646c2d4da945f6a106da734d7e2f45d7b49690e19a234167ecba1ebfa82cca994bb064eea992b24646c89a132067cc758d309610c1de93cd6d6c0d813456c6bfd7f2fd5f6be97caf87e8b8d7138c5c0d9d6f2dd5b8b6d8e2d85aeb596a2d35a4b455fbab712af15daba67abf15bab65eaac958aad534a65b129763cc6d4a2f6524a454828f51ca3545a8a686d0139b194e29c159a6e55e9b134a674cc9416ca4e5aa9315824a4929213424648a91120af74548a514227512895122234448810fa1e43a8195728c40680900a423fe7f8fe1f94d6781329de442770ed9fb3b275ceb1bc4866e8dc9b836e6d8da9b43666c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3bd0f440cd3a90d4390c32ceb224e919d0b324e82a0884290939d08114c629484194631082208400
  weights := 0x8
  losses := 0x800080008000800080008000800080008000800080008000800080008000800060006000300030003000100010001000000000000000000000000000000000000000000000000
  rows := 0x10001000100010000e000e000c000c000a000a00090008000700070005000600040005000300030003000200020002000000000000000000000000000000000000000000000000
  cols := 0x10001000100010000e000e000c000c000a000a00090008000700070005000600040005000300030003000200020002000000000000000000000000000000000000000000000000
  lefts := 0x44000a00b8004c0076009c013800e400d000e20158011401a400fe01fe021e02060212
  rights := 0x106010c01120116011401160116011600fe00fc00e600ce00ae0090006c004800200000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT36_36_0 : Receipt 36 T36_36_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 16) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board36 (p : Equiv.Perm (Fin 36)) (hr : Turn p) : Success p := by
  have he : Even 36 := ⟨18,rfl⟩
  exact useFree he hr paidT36_36_0 (by decide) rfl

private def T38_38_0 : Table where
  a := 38
  tag := 0
  many := false
  shift := 312
  width := 5
  arity := 1
  slotBits := 11
  indexBits := 5
  handles := 0x2028da10832108421084211d476fdbf7bdef7b9ef7bde800842040421084210842108423bdcf53def7bdef7bde77a0001082a008220a8421084011d4741d077bdef7b9c67bde8000020284210842108421084751def400ef7b9bf7bdbdfc00000032108421084210842018003b8be7399e739ccf3970000000084150842108420080751de8339a601ca4f14c626000000000080236802000421000610048273981d34cf4e700000000002108421084210006419062f7bbaf74dd17bddc0000000000040100400004010005d080200e7250e758d57000000000000080210002108050009b929025294a12934a0000000000000010040008020084012042006300c731e3078000000000000000108001080000e02000421063a1086b160000000000000000021080000042408318c0318c6298c55000000000000000000800108420094180739ce739ce7214e000000000000000000108020083000029400214a5294a50800000000000000000002000020c0300a529405008a40944000000000000000000000420e0000e40008420484210810800000000000000000000000318060148420084210242108000000000000000000000000a0014820002100021084200800000000000000000000000014a020001004210842008420000000000000000000000000000020084010040008421000000000000000000000000000003008010042100421000200000000000000000000000000000010842008421004210800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x2d15a1b4167ecf59db3966ecd599b3165ecb595b2964ec9591b2163ec6d8cb17622c3585b015f2bdd7aaf2002bbd76aeb5d2b9d72ae35c2b7d6eadb5b2b5d6aad35a2b3d66ac958ab0d5eabb572acd55aa954ea9000aa153ea754da9952ea5549a9151ea2543a85502c1d3ea7b4ee9d539a6b4d299d2ea5b4b295d2aa534a293d26a4b49291d22a434828f51ca3745e8b515a2544688507a0d41682503a05406804ff9fd3f67e4fb9f561e7c581abf3d6794f19dd3b675ce99d13826fcde9bb3726dcda9b33626bcd6acb352c14d29a133e8a4cd99932a644c5987308004b80012da5acb4a8b2cac4d1d95f2ba56cf49552a686ca594928e5049e9252464848f91d2364648b915226ad53890d3c2424ec9052064047f8fb1f23d4788ef1da35d8e8d347e33d63aff4f231d368c343e53c5e94326e2c4578a914e2944f88962a21441ac13461f43d87932e1d4c79890de1b43586915a1842f85b0aa0ed8483756e79c189df05a73c1482716a08c0f81d03205c2b8130160251a7eafd289d0e7e2fc22e47e938fb23abea85cf9df33e57c4f85f03dda6ef39e6bcc8bb3064fc7b78ef1a28bc4786f09e0bbf77aef1dd3b976eea2754c674ae91d1ba2862e81cfb9e80ce71cd399730e59cab94722e05c049d6fd155be37b85301df1b776ecee1b936f6dad6a3cc328a0d59aabe46a6f79a8b5069ed39b834c6d8d25a3333664cc604403736cb596373726ca59432764ac9191b22858c2d853be610e5d83305608c0da43005febf97e2fb5f4be572bdf776b8970ae06d6c996eadc63eb616bad357caf5c92bb694d1d5c32056cad55a2b3564ac557aae6e2db94ab45526a496ca905aaa3945a895109c180a6e5fa9b16b26a4d29a1452664ca99130b2149091d2324555a90d212414808f91ea3c476000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0xcc440ee084c943d0e434aa3210c42c8931c671990a214a62a08742508318e7294841946310800
  weights := 0x8
  losses := 0x80008000800080008000800080008000800080008000800080008000800080008000700050005000200030002000000000000000000000000000000000000000000000000000000000000
  rows := 0x100010001000100010000f000c000e000b000a0008000800080007000600060004000500030003000300030002000100010001000000000000000000000000000000000000000000000000
  cols := 0x100010001000100010000f000c000e000b000a0008000800080007000600060004000500030003000300030002000100010001000000000000000000000000000000000000000000000000
  lefts := 0x180074007200940068010400e400d400ce0142010201de00fe01d80212022001fc02680254
  rights := 0x110011c012a0138013401280138012c01320122010a00ee00d200b4008e006c004400200000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT38_38_0 : Receipt 38 T38_38_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 16) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board38 (p : Equiv.Perm (Fin 38)) (hr : Turn p) : Success p := by
  have he : Even 38 := ⟨19,rfl⟩
  exact useFree he hr paidT38_38_0 (by decide) rfl

private def T40_40_0 : Table where
  a := 40
  tag := 0
  many := false
  shift := 172
  width := 4
  arity := 1
  slotBits := 11
  indexBits := 4
  handles := 0x41404443444444444444f4ffffffffffffffff004104404444444444444f4fff8ffff0fffffffc0003404040444444444044f4ff0ffc0dffffddfc000044444344444044444fc04ff4fdffddfffddf0000044443444444444404d8f0f0ffcfffd8cfff000000444444404444044400ffd00dddccddd8c40000000440444444044040d00ccccccccccc4cc80000000044444404440040f4dd0cc8c0c48c5ec400000000004240400004440084040447044474570000000000444440444400d0c088888884848ba50000000000040004000404004440404443444997000000000000400400444080044440444444477600000000000004040040404404044044043235420000000000000004400440004040044422444224000000000000000033300003302222022221222200000000000000004004444043303233323332230000000000000000044040320002200221221221000000000000000000300032020222202012212000000000000000000004430002200222122220110000000000000000000003302022220122202222000000000000000000000200211001100011000100000000000000000000002201001011111101100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x18fb1ee3c0018eb1ce38c6f8db1ae34c678cb18e30c5d8b715e2ac5189f13623c458870f61dc3385b0a800c2784800610c1f83b06e0cc1782b04e08c0f81b02603c05806ffdfdbf97eafbdf3be57b6f6000bd4002f4000bcd796f25e3bc5786f05dfbbd8a6ee5dbbb5766ebdfbbab7d6e85cfb95712e1dc2b83702dfdbeb7b6f2dddbac596e2dbdb6b6b6d2d9db2c416c2d7daeb596aad4da6b4b692d0d9bb35666cc597b2d656ca593b25646c858fb1d636c5589b1161ae6d84b07606c057faf75eabcd72ae35c2b7d6eadb5b302d6aad35a2b3dfeacb592fb560abf56ead559aad556aa549a918bea3545a8950ea1541c494fe9f61ba797469d5cbb4f4de9a533a614be96d2ba554828fd1ea3b4728de00a334628bdf8b5b452e6512a2143eac50da1942a84505a07408004f69eb3d312cf2b17872e9df19db3b275d369d139ea8ce39c53866f4dc99d336664cb99586a644c798d316d157e9854ca6052e97d2f65e4bb9732e25b4b49672ca52dd8c3f58e50dabb9360a4ed7c93754e72c989bf3664949191d236464898f9752fa479b514463b4758e942e39507a091be3746d8d9242344678cb18a29dce8a368e9ac4ea6313294c4a89325223c4588910a20c6387f0ee1d55e8530a2abd5284b0924b4ba9b508258c1e8cd06e0d41982d0560a411afb001ffbfe92f4066ecb77f2fe245bf67eafd1f9bf17defb9f63eb7d2f62965067aaf51e9bd28d2f41e7bce878f31e53c9790f19e2bc4782ebdd74db75923dd53a98c30f60bba5748fa9d039d736e1a5ac6a914e09c0c186ff049beb7c6f6de9cf378734dd5b935d6b8d6e1f439796d5dab3a1786d4da935169ed39a6b4c8c8ccd993f0660f1d9732d658cadba32864ec9992323644c8585c137dac2183b06732d4181b02692bf97eaf95c4b85e12df6ecdcd6e34a5b4b656c2d75acb5569ad273ee7000000000000000000000000000000000194800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x48364746253513452412344433221100
  weights := 0x4
  losses := 0x4000400040004000400040004000400040004000400040004000400030004000400030004000300020002000000000000000000000000000000000000000000000000000000000000000000000000
  rows := 0x8000800080008000800080007000700050006000400040004000400030004000200020002000200020002000100010001000000000000000000000000000000000000000000000000000000000000
  cols := 0x8000800080008000800080007000700050006000400040004000400030004000200020002000200020002000100010001000000000000000000000000000000000000000000000000000000000000
  lefts := 0x32003e0002001c007e0026006a007800a0006600ca006400d000dc00e00122013600fc012c0140
  rights := 0x9600a200a600ac00aa00aa00a600a000a400a200920088007c00680058004a0036002000100000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT40_40_0 : Receipt 40 T40_40_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 16) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board40 (p : Equiv.Perm (Fin 40)) (hr : Turn p) : Success p := by
  have he : Even 40 := ⟨20,rfl⟩
  exact useFree he hr paidT40_40_0 (by decide) rfl

private def T42_42_0 : Table where
  a := 42
  tag := 0
  many := false
  shift := 194
  width := 4
  arity := 1
  slotBits := 11
  indexBits := 5
  handles := 0x104401084190842108421084240908415084210842108421080002200842108421083210842108454210042108421054210842000008401064010442108421080210b084140042108295083a10800000108420c8421084210842108484200842108401182a11841c000000090042106401084210840001080200729c05420a515507000000004210840108421004010905280a738ae239ce739ce739c00000000084210842108401084200905280a0294e7294e2154a5000000000004842108401004000842000e738007bdc56b9ce2956000000000002100421084200840140e001c52b9ce2b9c5711ce20000000000000420084200042000e038a5280a522405211a46b4800000000000000240000400000210800108020084200841918b58000000000000001084210042108002805014a5294a5214652a500000000000000000000002000020080010840100421044210e2200000000000000000040008001084010002108400c6420c83198400000000000000000008020004014042006018c0318063108631000000000000000000000084000840000400c0018c6210c6310860000000000000000000000108400000188021084010842088421000000000000000000000004000841900210802088420884208440000000000000000000000008400c0310000108000882210042000000000000000000000000000c0000c4010042108020044108800000000000000000000000000018c40000210002108021084010000000000000000000000000000001080100421080010840108420000000000000000000000000000000000000000000000000000000000000000000000000000000000084008001004210842008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x6e2dc3b80006dedbbb736dedadb3b636bed6dabb5369ed0d9fb3b66ecbd95b27646c3d7fafb5c6b7001ad75a6b3d65ac7586afd5dab7566abd55aa7546a7d4da97526a3d43a834f69cd37a674c696d29a4f49691d1ba300068ad13a2000686d0ba1341e82d03a033fe7ed999ef3ce78ced9d760671ce19bf3666bccf98b30e60cbf97b2ee5ccb796b2ce58caf95b2ae54ca794b2864fc9d93725e49c9191b21e3fc7d8df1b000c698cf19631c61b471762dc598af15629c519df4eec1c4988f10e47c3f9070d619c2983305e0ac1382369606c0b81301e02cf5803635febfb7f2fddfacdd7e2fbdf6be97caf8deebdb7b2f4de1bc177eef5ddbb976eed5d9bb1b1eeb5d5ba974ee85cfb9d7330bdcab9371ee35c5b83702dfdb6b6b6d2d9db2b636c328daed896b35e64ab536a3215a4b4767ecf59db35666cc58bb159f6c4587b0d616c2583ce5606c0669afd86ebe615bdf5e6bb575ae55c6b7d6dad9582afea2abb572ade9ad2f562abe44beb5530b552aa153ece54da9952aa4545a8750a9ad34d8bb0b5ed30ba39ab0ee3da574aa94d78a4d496cad21a4147e8e51aa1542684507a0d9a282503a05406f55c49fd5d27e5709f53e67c4f79eb3d2794f09df3bb5de95cdb69e6ddf3c277226bdc29ab65e91cd2a3b45e664cb99131e634c396987b204b1be1546574ad95952e55547a8929e534a594932a5049f93b26a44e1890f7aebbc84ae720ab5c808ff33a3ec7b8f51e23bc9b8eb1c6385a28bb172cdd968b3162684f6a3115276c5293d13e2744d89512624445b870ca18c309a35068dcf38570aa62c2884f09a12c238430820f41d837022b754680b01201c02943001ffbfe8e4ff1fd3f97f0fd9fabf47e2f75ee5197b5325ec3d79331ce25bd37a5071e73cb792eca78ca2988eb9d6c4c757119d4ba874ee99e63a4790e85cf38770ce163a46f7f6e05c03cf7e6df5be37b6f2de1bbb76938d6dad4226b0fddab3556a8d4dd035069ed39a634b694d240044783e00000000000000000000000000000060cc15f9303744e7d803745fcbf57e2fb5f4be57baf679a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x374836462523244735131234454433221100
  weights := 0x4
  losses := 0x400040004000400040004000400040004000400040004000400040004000400040004000400030003000200000002000000000000000000000000000000000000000000000000000000000000000000000000
  rows := 0x800080008000800080007000800070007000600050006000400040004000400030003000200020002000200010002000100010000000000000000000000000000000000000000000000000000000000000000
  cols := 0x800080008000800080007000800070007000600050006000400040004000400030003000200020002000200010002000100010000000000000000000000000000000000000000000000000000000000000000
  lefts := 0x140000003e004000300052005e0096006000d8006c00a800e400b40110010400dc0136011e014a0152
  rights := 0xaa00b200bc00ba00b600b400b400b400aa00aa00a20096008a007a0066005a00460034002000100000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT42_42_0 : Receipt 42 T42_42_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 16) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board42 (p : Equiv.Perm (Fin 42)) (hr : Turn p) : Success p := by
  have he : Even 42 := ⟨21,rfl⟩
  exact useFree he hr paidT42_42_0 (by decide) rfl

private def T44_44_0 : Table where
  a := 44
  tag := 0
  many := false
  shift := 214
  width := 4
  arity := 1
  slotBits := 11
  indexBits := 4
  handles := 0x4241424344444444444444e7edeeeeeeeeedeeeeee00440443444044444444444ee4eee7eee0eeeeeedeee000444424042444443444044eae0eee0deeeddeeeded00004444444444444444444aad4de0eaeedeededeeee00000442444444434444440aee0dee00deeeadeeaade0000003444444444404404404d0d0ddddfd0adddaff700000003440444404404400000ed0d0da707dda777d700000000444440444440400447d0aaaaaaaa77aaa7aa0000000004440404444044470aaaa07077777774777700000000004444444040400dd400aaa00aaa44aac94400000000000440004404044040700744444444444b48000000000000440044004400a077740444404444494600000000000004400040000474004404044403434683000000000000000444404447007070444444434344460000000000000000000400040400433030333233322300000000000000004004004440400333303333332332000000000000000004040040404303033033032123320000000000000000000440044000303003332133311300000000000000000000444000033022220222212215000000000000000000004003433032202222212221120000000000000000000003303022000110011111111000000000000000000000002000220101111010011010000000000000000000000002220001100111011110000000000000000000000000000220201111001110111100000000000000000000000001001000000000000000000000000000000000000000001101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x78ef1be33c5f8af13e23c3f86f0be13c1f82f03e03bff7def9defbd779eebdd3b9f71ee1dbbb6769ecfd8bb0800ebfd7baef5ceb7d6800758eafd5baaf54ea7d4ba8f50e9fd3ba6f4ce95d27a3745e89d0ba073fe7bcef9af34e67ccb98f30001cbb96f2ce57cab94f28e4fc9b92f22e43c838ff6fe39c6f8d715e23c4384707e0dc1782703e05c07806ffdfdbf77e6fbdf5be77c6f7dedbd77a6f3de3bc3776ecdd7ba7746e6dc9b8f716e1db7b6b6ced8dafb5b6aed4da7b4b68ed0d9fb3b66ecce3db2763f41d89b0f896bfd7daf75d6b9d6babb56eacd57aab54ea8d4fa9b52ea4eeda8b50f48d3fa7b4e69be75a674be95d29a4b47e8bd15a074067fefd9f73e67bcf5ddf3c677ee59d73a76becdb1776f13cdd9b735e93cd3a3732663cbd95329e52ca39439264ec9b93325e4ad919238c73cc8b91321e42d799031fe3ec798eb1ce36c6b8d318e27c4d897bc623e978871061fc3dd970e61bc358670b615c2984b30e10c1f8370660bc0f81b02dfabf37e2fbdf6beb7d3b55f2e2d7c387696bdb7b3475e8bcf78ef15e1bbd776ee5cdb99b2fa3f6db9171f9cdc5d8170ee16b7b81996df65fc6f6eedc5b7b696ced8dafb5d682cfef2ed1672cdeeadcf662cbe90c7b65330592b2163ef058db1962ac4585b0760ab9d72e2fc5387d6ec2fae333e89ad35a2b3dbaac958eecd5fabd576ad558e7d516a2543a85adaa053fa7d4f71960aa756da9c5b2a6d4d69a533a634c29752ca574ab86ee5d777ae8ae3bcbb83a88e08a1f76eb0d0cab755683505a05406804fd9d99a3464e9c71646734e59c962e71587b0937e6f4dd9b94126c4d79ab34a5fe6297b8cedccbab6b2e2d6cb696b42259cb19612ba56cd395729e535e6923242efdda91b23285532aad22294c869ad20e414818fd1f63e479c1319231c62a17606acd2f8bb1727fc5a8b31622bc558a714a2844f89b0e2d858686b0d219c329b30c217c2e9510b21542985109a12c2484302e0555781140e034059a32a63fc01801139fe3f97eef7a96cda9fcf69ecc807af1e9eabd47a6f49fd3d07ecf35e53b1760ebe554a5856eadd53fd846e9dd33a5746e89d0ba09a8e0dc145470109dbf37d6f8dede63786eedd9ba3736e4dc5abc7b8a2d50000000000000000000000000000654ca6113270000000000000000000000000000000007f6fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x37484736344624134523124433221100
  weights := 0x4
  losses := 0x40004000400040004000400040004000400040004000400040004000400040004000400040004000300020002000200010001000000000000000000000000000000000000000000000000000000000000000000000000
  rows := 0x80008000800080008000800080007000600070005000500050005000400040004000400030003000200020002000200010001000100010001000000000000000000000000000000000000000000000000000000000000
  cols := 0x80008000800080008000800080007000600070005000500050005000400040004000400030003000200020002000200010001000100010001000000000000000000000000000000000000000000000000000000000000
  lefts := 0x24003e0032003c004e0070003800be006c00a800a200ca00e8011200a800ec01260166012a0146015a
  rights := 0xb200ba00bc00b800ba00bc00ba00b600b400b200b200a80098008a007c006a005a00480034002000100000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT44_44_0 : Receipt 44 T44_44_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 8) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 16) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board44 (p : Equiv.Perm (Fin 44)) (hr : Turn p) : Success p := by
  have he : Even 44 := ⟨22,rfl⟩
  exact useFree he hr paidT44_44_0 (by decide) rfl

private def T46_46_0 : Table where
  a := 46
  tag := 0
  many := false
  shift := 218
  width := 4
  arity := 1
  slotBits := 12
  indexBits := 5
  handles := 0x140501465194a5294a5294a5294b12c4f18c6118c6318c6312c63188000284a5294a5294a5294a5294a5296318c4b18c2318c631845f18c620000a52140529405294a5294a5280b12c551880118c6318c6318c23180000014a5294a5294a5294a5294a52c631046308c631046318c6308c60000000214a5014a5294a5280a5294102c62a0023004210829508414a8000000005294a5294a5014a5294052c000046100421082a10541508420000000000a5294a5294a529405014002a8e05420002a108295081cea8000000000014a5294a5294a5014a029411502008294a528075294d528e00000000000200802108401080200000000f701c0735a04b9cd6a52e680000000000005294a5014a028005001455280a51ce739ce529ce729ce00000000000000a5000a0294a5014aa380ea39c0701ce739ce52a187380000000000000014a5294a001405000ea3800739c0039ce529ce72a16000000000000000029400014a0280aa01c07000a5294a5294a5291093000000000000000000500005280052800701ca5280a521405210a42a080000000000000000000a50000500000294a0014a020084200841906420000000000000000000000a52940529ce001c05014a5294a521465294c0000000000000000000000000028000280a0014840100420c64210632000000000000000000000005000a0014a50140020c6300c6318c6318c6000000000000000000000000a028005014052008018c031806318c630800000000000000000000000000a5000a50000400c0018c6308c63084600000000000000000000000000014a50000018c0318c601846300c61100000000000000000000000000004000841900318c0308c6308c630846000000000000000000000000000008400c031800008400084010802100000000000000000000000000000000c0000c601802108401004210840000000000000000000000000000000018c20000210002108021084010000000000000000000000000000000000008801004210800108401084000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082008001004210842008400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x84200084000083e83d83c83b83a83983883783683583483383283183082f82e82d82c82b82982882682482382281f81e81c81981881700081381281181080f80e80d80c80b80a8098088078068058048028007fe7fd7fc7fb7fa7f87f77f67f37f27f17ec7e57e47e37e20007e07df7de0007dc7db7da7d97d87d77d67d57d382a7d17d07cf7cb7f581d7c77c67c47c27bf7bd7b67b57b47b37b27b17b07af7ae7ad7ac7ab7aa7a97a87a77a67a57a47a37a27a17a079e79d79a79979879679479379178f78778678578400078278178077f77e77d77c77b7ff7797787777747737727717c57e976d76c76776376275875775675575475375275175080174e74d74c74b74a7f974874774681a7f07ed74174073e73c73b73973873673473373273172972872772672572472372272172071f71e82571c82171a77071771579571271176470d70c70b7087077036fa6f96f86f76f66f56f46f36f26f16f07cc6ee6ed79c6eb6ea6e86e778e6e56e36e16e06de6db6d76d66cb8036c97d46c76c66c56c47cd6c26c17c86bf7eb7c17bc71373d7656b86b76b56df6b36d96ae6ad6a869c69b69a6996987766966957f46937ee71669076a79068d68c68b68a70a68868768668468268167e67d67c67966d66c8277ce6698206676666656647bb66266166065f65c65b65a6586ab65665565365265164d64c64b63e63d63c63b63a6397ea7c06367686347606e26316306da62c62b62762662562262162060f60e81b79b7c360a60978d60770e6056047056026af6006a967f5fd5fa5f95f65f55f35f15f05e07ef7427be5dc5db73a7375d85d76dc6855d46aa5d25d05cf6245cd5cc5ca5c85c55c35c25b15b07697667615ac65d7066b16d55a75a65a55fc5a25a161d59d59c59b59859679258158057f57e70457c57b57a57967a6505765f85745f457257157056f56d56c56a56856756675f73570962f54f6836a765454b64e54961f59f54659959354053f53c53b53a5375246b26d85216805d151e51d51c5cb51a5c75c451751651551453e51050f50d50a4f56ac4f367b5fb4f05f74ee5ef4ec4eb5424e94e74e64e44e350b4e14dd4dc62a4c54c462361e4c14c054456e5944bc5654ba50e4b74b64b54b24b14b04ad64f4964954945455c159756b48f48e53948c48b48a48948748548448248147f4685f25c646546446346251146045f45e4de45c45a45945845645545445143943859543653d4344335094df4b342f42e48042a42742540a5695125384064054b44034ae4014003ff3fe4283fc4243f93f63db3da3d94e04db45b3d53d442b4533d13d03cf3cd3cc3cb3ca50c3ab3aa4863a84573a63a53a43a33f83a039f39e39c39b39a0000004af00000000000000000000000000000000000034e34d45234b3fa3f73483c834634534434334234133f33e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x484737363525134634244523443322121100
  weights := 0x4
  losses := 0x4000400040004000400040004000400030004000400040004000400040004000400040004000400040003000300020002000100000001000000000000000000000000000000000000000000000000000000000000000000000000
  rows := 0x8000800080008000800080008000700070006000600060005000400040005000400030003000300030003000200020002000200010002000100010001000000000000000000000000000000000000000000000000000000000000
  cols := 0x8000800080008000800080008000700070006000600060005000400040005000400030003000300030003000200020002000200010002000100010001000000000000000000000000000000000000000000000000000000000000
  lefts := 0x4200300006004a0034002600bc0046008e00a000aa00e000d4004800ea00e0010a00fc015601360162014e
  rights := 0xba00c000be00c600bc00be00c400c600c000c400c400b800aa009e008e0080006a005c004a0038002800140000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT46_46_0 : Receipt 46 T46_46_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 6) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 12) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 18) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board46 (p : Equiv.Perm (Fin 46)) (hr : Turn p) : Success p := by
  have he : Even 46 := ⟨23,rfl⟩
  exact useFree he hr paidT46_46_0 (by decide) rfl

private def T48_48_0 : Table where
  a := 48
  tag := 0
  many := false
  shift := 226
  width := 4
  arity := 1
  slotBits := 12
  indexBits := 4
  handles := 0x545055545455545555555555e5e9edeeeeeeeeeeeeeeee0051555555255555555555555e5eeed0eeeeeeeefeeeeeed00025555505055555555555055c9e9e5ecedee0eeeedeeee00005555555505555555555550eede00ee0eeeeeedddedcf00000255555155505555555500e0e0ee00deededeccececc0000005555555555555555055e55e0ee9dddd0ddddcdcd9c0000000055505555555505555009edd00dd0cc9dc9dddc9c00000000555555555055555055e000ddd0cccc9cc9c9cccc0000000005555555555550005005dd0cdd00cddd99dd999d0000000000545500505050050cc0c509055999905ba9b995000000000000050550505505000000990909950599955598000000000000555550550500500c5990999599995599955b00000000000004500505555055990999905055555554588a0000000000000000005500505005950055500555445a54770000000000000002500055050590905005545544554568870000000000000000500055005500505554044440444444460000000000000000055000500005550044040444044242240000000000000000000555505555005040444444424244420000000000000000000000040004040044402044214441140000000000000000000050050055504002222022222222210000000000000000000005050040404202022022021122210000000000000000000000055004400020200222112221120000000000000000000000004440000220111101111011110000000000000000000000004004422022202122212221020000000000000000000000000220201100011001101101100000000000000000000000000030001101011110100110100000000000000000000000000002210001100111011110000000000000000000000000000000011010111100111011110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x8fe8fd8fc0008fa8f98f88f78f68f58f48f38f28f18f08ef8ee8ec8ea8e98e88e68e48e38e18df8dc8da8d88d78d58d38d28ce8cd8cc8cb8ca8c98c88c78c68c58c48c38c28c18c08bf8be8bd8bc8bb8ba8b98b88b78b58b48b38b08af8ab8aa8a68a589d89c89b89a89989800089600089489389289189088f88e88d88c88b88a8e588888788688588388288087e87d87c87987887687387287186c86b86a86986886786686500086386286186085f85e85d85c85a8588568558548538ac85084f8a484b84a84984483b83a8398388378368358348338328eb83082f82e82d82c82b8298848dd8268d982184d87781d81c81a81881581380a8098088078068058048038028018007ff7fe7fd7fc7fb8b27f97f87f77f67f57f47f27f17ee7ed7ec7ea7e87e77e57e30007d87d77d68ed7d47d37d27d17d07cf7ce7cd8e07cb7ca7c98a77c57c47c381b8417bf7be7b97b57b47a87a77a67a57a47a37a27a17a085979e79d79c79b79a8d479879779687484884579179078e78c78b78978878678478378278177777677577477377277177076f76e76d76c87f8a987b7687c27657637e976075f7b675b75a7597567557517467457447438b68e27408de73e8ad73c8228a27397f07377367347337e273172f72d72c72a7277237228e785b71382a7117108db70e8d170c70b81e70984381781276178d7b77027016ff72b6fd7256f86f76f26e46e36e26e16e07c86de6dd84c6db8467646d87bc7e46d56d46d36d27586d06cf6ce6cc6ca6c96c66c56c46c16b36b28818246af8a36ad6ac6ab6aa8116a86a76a66a56a26a16a069e6f569c69b6996986976936926918ae8d68a88a167e67d84281667a7ba6787b272e67567472667066f66b66a6696666656646516508757ef81964c64b7e164975c6476467536446f96426f36c763f63c63b63863763563363262084779281461c61b78a7876186177286cd6146f461261060f66860d60c60a6086056036025ef5ee7bb7b87b35ea6a37546fb7215e55e45e363e5e05df6615db5da5d95d65d47e65bd5bc5bb5ba7525b85b75b65b56c26965b263a5b06365ae5ad5ac5ab5a95a85a65a45a35a27b17857576735896cb6f169a5856945836635dd5805d75d157a57957657557457155c6fc7245596c861155655555460b55260760454f54e54d54c57854854754554252b6f65296c363d52663952463152252157c51f51d51c51a51954351751351266e4f94f86676624f54f457e5aa5d24f05a14ee5464eb4ea4e94e64e54e44e16954c84c74c657f6015d55a74c14c05734be4bd4bc4bb4b94b74b64b44b34b149863460649549449349254949048f48e51448c48a4894884864854844814674665d34645774624615415154e745d45c4b24584554534365a554a5724324314e842f4e242d42c42b42a45642845242542240540440351651148b3ff3fe4594833fb3fa3f93f73f63f53f45443d33d24b83d04873ce3cd3cc3cb4243c83c73c63c43c33c23c10004e3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x37484746252445341323443312221100
  weights := 0x4
  losses := 0x400040004000400040004000400040004000400040004000400040004000400040004000300040004000400030003000200010002000100000000000000000000000000000000000000000000000000000000000000000000000000000000
  rows := 0x800080008000800080008000800070008000600060006000500040004000400040004000400030003000300020003000200020002000200010001000100010000000000000000000000000000000000000000000000000000000000000000
  cols := 0x800080008000800080008000800070008000600060006000500040004000400040004000400030003000300020003000200020002000200010001000100010000000000000000000000000000000000000000000000000000000000000000
  lefts := 0x400000002a003c002e001000920044007800a0007200d800e0007a00a000f400fa00f8013a010a012e015201660172
  rights := 0xb200ba00c000ca00cc00ca00c800ca00ce00ce00c800c200b200a8009a008a0078006a005800440034001c00100000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT48_48_0 : Receipt 48 T48_48_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 6) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 12) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 18) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board48 (p : Equiv.Perm (Fin 48)) (hr : Turn p) : Success p := by
  have he : Even 48 := ⟨24,rfl⟩
  exact useFree he hr paidT48_48_0 (by decide) rfl

private def T50_50_0 : Table where
  a := 50
  tag := 0
  many := false
  shift := 246
  width := 4
  arity := 1
  slotBits := 12
  indexBits := 5
  handles := 0x1866018a6198c6318c6318c6318c633ccf3bdaf7bdef6bdef7bdef7bd8f7800631806318c6318c6318c6318c6318c6699ef7bdef7bdef7bdef7bdef7bde0000a6018c63180601806318c6318c033ccf3bc0f781e0781ef7bded7bdef6800001866318c6318c6318c6018c6318c6319ef7b00f7b5ef7bded83ded6b5a000000198c6318c6318c6318c6318c603ccf301ef6bdaf7bda07bdaf635ef7800000006318c6318c6198c6318c6018cf03ded7800f781ad6c1b0739cd731c000000000c6318c6300c6018c6018c63000f0340d6800d6b58d6358c6b1ac3800000000018c6318c6318c0018c6300c0699ad019ac6318c0398c6318a61d800000000000018c6000c6318c600006318003358c0018c01ce761ce7630e7380000000000006318c6318c6000c60180d334000318c0318c61d8c3b0ec63180000000000000066018c630006300000180033180630e001ce7398c73a128380000000000000018c63000601806000c06300c380e039ce739c08398e739d20000000000000000000c031806018c03000000007380e0398c031ce642cca4000000000000000000631800018c030006000e731806318c6318c6318c82252000000000000000000006000c0318c601ce7380c631806018c6318c5295094000000000000000000000000018c001807000c63000631800318c5298c6290800000000000000000000031800018c0300c601806000c5294a5194a528ca51800000000000000000000006000063000630006018a5280a52940528ca52944000000000000000000000000c60000600000318a0014a0280a528065194631800000000000000000000000000c631806318c001405014a528ca5194652946000000000000000000000000000000028000280a00146300c0318c2318c61180000000000000000000000000006000c0014a50140028c6300c6318c6118c200000000000000000000000000000a02800500c031806018c031806108463000000000000000000000000000000000c6000a50000300c0018c6108c6300440000000000000000000000000000000010630000018c01084200842100421080000000000000000000000000000000030006318c03084010842108421000200000000000000000000000000000000006300c0108000084000040108021000000000000000000000000000000000000080000420080210840100020004000000000000000000000000000000000000008420000200000000000000000000000000000000000000000000000000000000084010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0x9c29c19c00009be9bd9bc9bb9ba9b99b89b79b69b59b49b39b29b09af9ae9ad9ab9a99a79a69a59a29a19a099c99899799699399098f98e00098c98b98a98998898798698598498398298198097f97e97c97b97a97997897797597497297197096f96d96c96a96896396295d95c00095a95995895795600095400095200095094f94e94d94c94a9a894794694494299f93f93d96793893693593393193092a92992892792692592492392292192091f91e91d91c9ac91a91991891791691591491391191090f90c90b9079069029018f78f68f58f48f38f28f18f08ef8ee8ed8ec8eb8ea8e98e88e78e68e58e49438e28e18e08df8dd8dc8da8d88d78d68d38d28d08cd8cc8cb8c48c38c28c18c08bf8be8bd8bc8bb8ba8b98b88b78b68b58b48b28b08ae8ad8ac8ab9088a88a79008a38a28a189c89189088f88e88d88c88b97d8898889498868858849a388288187f96b93b87c9378778a58d187387287086e86b86985e85d85c85b85a8598588578568559769a485285185084f90e84d96684b84a84984884684584284184083e83c83b8398379b182a82982894b9aa82582482382282182099d99a99581c81b90381781681587189981181080b8078067f87f77f67f57f47f37f27f17f08b196e7ed7ec9657ea9327e87e77e68ce8a089d7e17e07de7dc7db7d97d87d67d47d37d27d17c57c40007c27c17c07bf99e99b7bc7bb9618d99058d57b68147b37b183d7ae7ad8087a97a87a77a47a379f79279179078f91294078c99478a9097888788fe78584478378278077f83677d77b77977877677376f76e94597375d88075b75a93975892f75675587475389b86d8687af7dd80974c74b74977774777174274173c72c72b72a96996481a7267258a472389e7b272080e83871d71c71b71a7a671871771671471271170e70d70c7099996f88db87a6f58ff6f36f26f16f08676ee6ed6ec6eb6e86e76e66e473f6e26e16df6de6dd6d96d86d790a9349048fd6c26c189a86c6be80c6bc80477a6b96b87726b46b36af6ae6ad6aa6a96a86936928cf84386f68e68d83568b7aa6896887a168674368473d70f68167e67d67a67967767567466089f7e286a65c65b7da7d765865777471565473e65265064f6ac64d64c64a64864564364262d62c80d80a8056286e97a274576d62362262168061e61d6a561961861761461283a5f95f85f75f67a05f45f35f25f170a6dc5ee67c5ec6785ea5e95e85e75e55e45e25e05df5de8037d57a56b75c371373b6e05bf6da5bd6a761b5ba61560f5b45b35b05af5ae5ab59474677059171065158e58d58c64b58a6476445875865855845b258057f57d57a56174055f70b67f55c67b55a6735585575b655555355255054f57b54d5495486b252d52c6ab6a65295285b85e66105245dd52257e51f51e51d51a5195185156db4fa4f94f85b96416135e34f34f25ad4f04ef4ee4ed4eb4e94e84e64e54e34c86766464c54c44c34c25814c04bf4be54a4bc4ba4b94b84b64b54b44b14954946114925b149048f57954b51b48b48a4e44864834814625e15825ac45e45d51c45b51645945845745648445448045144e42f42e42d54c0004bb42900000000000000000000000000000057c3fb3fa4ea3f84b7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3748364746132524344544332322121100
  weights := 0x4
  losses := 0x40004000400040004000400040004000400040004000400040004000400040004000400040004000300040003000400020002000200010001000100000000000000000000000000000000000000000000000000000000000000000000000000000000
  rows := 0x80008000800080008000800080007000700070006000600060005000500040004000400040004000300030003000300020002000200020001000100010001000100010001000000000000000000000000000000000000000000000000000000000000
  cols := 0x80008000800080008000800080007000700070006000600060005000500040004000400040004000300030003000300020002000200020001000100010001000100010001000000000000000000000000000000000000000000000000000000000000
  lefts := 0x26002c001e00300000008e003c006c0086008000d400c8007800ca00aa010a00cc011400fe011a016c01720122019e0182
  rights := 0xc800c600d400d600da00d800d200d200d000ce00ce00ca00be00b400a80098008a007a0068005800460034002000100000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT50_50_0 : Receipt 50 T50_50_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 6) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 12) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 18) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 24) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board50 (p : Equiv.Perm (Fin 50)) (hr : Turn p) : Success p := by
  have he : Even 50 := ⟨25,rfl⟩
  exact useFree he hr paidT50_50_0 (by decide) rfl

private def T52_52_0 : Table where
  a := 52
  tag := 0
  many := false
  shift := 260
  width := 4
  arity := 1
  slotBits := 12
  indexBits := 5
  handles := 0x146501445114a5294a5294a5294a5294ed2b54d5358d6b5ad6b5ad635ad635a0014a5288a5294a5294a5294a5294a5294ad635456b5ad6b5ad6b5ad6b5ad635a0000a5014052940529445294a5294a5014ac2b54d681ad035ad6018c635ad531a000005294a5294a5294a5294a5294a5294aa6b40d035ad6b5ad6358d6b18c6b58000000294a529405014a5294a5194a5280ad5340d035a0681a0635ad6a9ac6b4e000000014a529465294a5014a5014a0294a56814061c0c63190631503b20c53d4000000000a5294a0294a5294a5280a52800d381805314a5294a3814a528ea529400000000005294a5194a5294a5294a5014ad0358c6000c6020a6318a3bdcc3a900000000000029465294a02940529405281400340c029800298c2b0ec39d8761ca00000000000014a5294a5294a001405281802b0ac031475294a028ea5294751ce0000000000000005280002940528000014a5000e729c0029405294a5294a8594a0000000000000005294a5280a5000a50140551400028e701ce7394e729ca739ce00000000000000000140529400014a000005000a7280a528005294a5294a62ad00000000000000000014a500005014050014039c05280a0294a529405294a54146000000000000000000000180a501405280e00000001ca0280a51806528c634a0c00000000000000000000529400014a028007000e529405294a5194a3194a530ca00000000000000000000001400280a529405294a01946300c0318c6318c4318cc00000000000000000000000000014a001405000a51800318c0018c6310c631888000000000000000000000000a500005280a02940500c0018c4318c4318c6218c800000000000000000000000005000052800528005014631806310c031086218c80000000000000000000000000029400014000006310002100401084010822084400000000000000000000000000000a529405294a000c0300c631886308c2318c20000000000000000000000000000000000600006010002104020084200842080800000000000000000000000000000030006000c6300c001084200422104411080000000000000000000000000000000018060008020084010042008401040110800000000000000000000000000000000000630004200001004000842000421000200000000000000000000000000000000000210800000210042108020084010802000000000000000000000000000000000002000410840108401004210042100000000000000000000000000000000000000000840100400000000000000000000000000000000000000000000000000000000000400004000000000000000000000000000000000000000000000000000000000000210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0xa8ea8da8c000a8aa89a88a87a86a85a84a83a82a81a80a7fa7ea7da7ba7aa79a78a77a76a75a74a72a70a6fa6ca6ba6aa67a65a62a60a5da5aa59a58a57a56a55a54a53a52a51a50a4fa4ea4da4ca4ba4aa49a48a47a46a44a43a42a40a3fa3ea3da3ba3aa39a36a34a33a30a2fa2ea2aa25a24000a22000a20a1fa1e000a1ca1ba1aa19a18a17a16a15a14a12a11a10a73a0da0ba09a08a07a04a61a02a299fa9f99f89f59f09ef9ee9ed9ec9eb9ea9e99e89e79e69e59e49e39e29e19e09df9de9dc9db9da9d99d89d7a689d49d29d19d09cf9cd9cc9ca9c89c39c29bb9ba9b99b89b79b60009b40009b29b19b09af9ae9ad9ac9ab9aa9a8a0a9a59a49a29a0a0199d99b9c799699499399198f98e98698598498398298198097f97e97d97ca4597a979978a0e976975a3c97397297197096f96da2c96b96896796396295e95d95195094f94e94da7c94b94a949948947946945944943a6e94194093fa66a6393c93ba2b93993793693493293193092d92c92a92792692591c91b91a91991891791691591491391291191090f90e90d90c90a9089069059049039649008ff95c8fb8fa8f98f48e78e68e58e48e38e28e19dd8df8de9a78dc8db8daa058d88d78d59cb9998d29958cd8fd92b8c98c88c68c48c18bf8b28b18b08af8ae8ad8ac8ab8aa8a99d6a378a6a5e8a48a396a8a19c689f89e89d89c89a89989689589489289088f88d88ba1387c87ba419a9a0c877876a69874873a319ff9fc9f786e86d95f8698688678c78f186386285d859858848847846845844843a388418409099ce83d83c9c583a9908388378369288f88f583183082e82c82b829828826824823822821a71812a6d81080f80ea5fa009fd80a8099c193396192f8048668017ff8917fc7fb85a7f77f67f57f27f17ed7de7dd7dca35a3299e7d89f67d69657d48ce95a7d18987cf7ce7cc7cb88a7c97c77c57c47c27bf7bb7ba9a3a647a7a2d7a57a49977a298d7a079f8ca79d8f38c38be7fd82d85b7967957937c37917bd78c78b7867747737729c99c486c76e76d8fc76b8f680076886088c7657647637627f476075f75e75c75a7597567557547519fb73e9358d073b95b7397387377368bd73473373273172e72d72c72a78972872772572472371f71e71d9669929609597067058f28c270285e7008567c66fd6fc7be6f86f76f36f26f16ee6ed6ec6d56d49298978c56d06cf8896cd7f86cb6ca7ef6c878d6c67877576c36c06bf6bc6bb6b96b76b66a08f78328c069c69b82a8276986977c075d69478869269068f6f068d68c68a68868568368266b66a85f85c85766672f7f078f7b966166065f6c265c65b6e965765665565265088e6356346336327ee63062f62e62d75272262a6be6286ba62662562462362162061e61c61b61a8558257f36fb5fd75b7857265f97205f76eb6595f465364d5ee5ed5ea5e95e85e55cc7907bc5c97586915c65c55c468b5c26876845bf5be5bd5bc5ec5b85b75b55b259778a5957536c15926bd5906b558e58d5f058b5895885865855b358357f57e6f65615606ef6ea55d55c5f262264e5586195565b655355255154e54d54c54972152c52b52a5f368165161f5255245e752252152051f51d51b51a5185175154f86b86864f54f44f34f25b94f04ef4ee5804ec4ea4e94e84e64e54e40004c34c264f4c00004be00000000000000000000000000000048e61d5ba00048a0000000000000000000000000000000000000004594580005820000000000000000000000000000000000000005b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x3736254847344623244513441233221100
  weights := 0x4
  losses := 0x4000400040004000400040004000400040004000400040004000400040004000400040004000400040004000300030003000300020002000100010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  rows := 0x8000800080008000800080007000800080007000500060005000500050005000400040004000400030004000300030003000200020002000100010001000100000001000000000000000000000000000000000000000000000000000000000000000000000000
  cols := 0x8000800080008000800080007000800080007000500060005000500050005000400040004000400030004000300030003000200020002000100010001000100000001000000000000000000000000000000000000000000000000000000000000000000000000
  lefts := 0x1800460034000000a2002200800098006a00c200de008000c000a0010000aa0140010e014601260146014c01a2015c01c401ac
  rights := 0xcc00d600d800dc00da00da00da00d400dc00d600d200d000cc00c400b800ae009e008e007c006e005e0048003a002400140000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT52_52_0 : Receipt 52 T52_52_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 6) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 12) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 18) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 24) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board52 (p : Equiv.Perm (Fin 52)) (hr : Turn p) : Success p := by
  have he : Even 52 := ⟨26,rfl⟩
  exact useFree he hr paidT52_52_0 (by decide) rfl

private def T54_54_0 : Table where
  a := 54
  tag := 0
  many := false
  shift := 262
  width := 4
  arity := 1
  slotBits := 12
  indexBits := 4
  handles := 0x51505454535555555555555554f8fbfbf8fffffffffffff8ffff00550554550504555553555555555ffffbf0fffff0f0ffffffffff0003505555555555555555555505f5f8fbfff0ffffffffeefffeef0000554555555555555555555555f5ffff0feffffeffeefffeeeff0000005550555455505555555550ebf0fffb0bf0ffeb0bbbfffbbf000000555555555555555555505550ffe0f0feeeeeebeeeeebeeeb00000005555551555550550055050005e0f0ef0f0b0bfbffbfbff80000000055505555505055505500f8e50e0be0bbbbbbbbb8bbbb88000000000555550555505555055500eb0e0bebb8bbb80bb8b8bbbb0000000000555555045555055500e8e0bbbb00bb0dbbccb888b88700000000000350550505000050550500805088008885888558887a0000000000005555505555005055050bbbb0b888888088888858a50000000000000055000550050000b5500585800550555555a7595a000000000000005555500550055050bbb000b88085885885858888000000000000000050555000550000800885055500555554554a970000000000000000500000505050080550550505555550554565740000000000000000000500505055080000005505054404554444720000000000000000005550005505008005555055555455445553470000000000000000000050050555505555045440404434443334460000000000000000000000005500505005540044400444434443320000000000000000000005500055050550504004434433443414410000000000000000000000500055005500504344044340431434410000000000000000000000055000500004430033030333033131120000000000000000000000000555504444004030333333313133310000000000000000000000000000030003030031101033303331020000000000000000000000000040040033303003333011331311300000000000000000000000000003030030303101011011011011100000000000000000000000000000033003300010100111001110010000000000000000000000000000002110000110111101011011010000000000000000000000000000002001111011101011101110000000000000000000000000000000000110101000000000000000000000000000000000000000000000000010001000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  slots := 0xb62b61b60000b5eb5db5cb5bb5ab59b58b57b56b55b54b53b52b51b4fb4eb4cb4bb4ab49b45b42b3fb3db3bb3ab38b35b31b2cb2b000b29b28b27b26b25000b23000b21b20b1fb1eb1db1cb1bb1ab19b18b17b16b15b14b13b11b10b0eb0cb3eb0ab04b02b00affafdafbafaaf5af4000af2af1af0aefaeeaedaecaebaeaae9ae8ae7ae6ae5ae4ae3ae1ae0adfb46addadcadbadaad8ad6ad5ad2ad1ad0acdacbac8ac6ac3abeabdabcabbabaab9ab8ab7ab6ab5ab4ab3ab2ab1ab0aafaaeaadaacaabaaaaa8aa7aa6aa4aa3aa2aa1a9fa9ea9da9aa98a97a94a93a92a8e000a86a85a84000a82a81a80a7fa7ea7da7cb4da7aa79a78a77a76a74a73a72ad9a6fb39a6ba6aa69a66ac7a64a8da5ca5ba5aa57a50a4fa4ea4da4ca4ba4aa49a48a47a46a45a44a43a42a41a40a3fa3ea3ca3ba3ab07a38a37acea34a32a31a30a2fa2da2ca2aa28a23a22a19a18a17a16a15a14a13a12a11a10a0fa0eb47a0ca0bb0fb41a08b09a6cb33b01a009fea639fb9f9a279f49f29f19ef9ed9ec9e29e19e0b509de9dd9dc9db9dab489d8aa99d69d59d4a709d29d1b06b349ce9cd9cc9cb9c9a909c79c49c39bf9be9ba9b99ab9aa9a99a89a7ae29a59a49a39a2b439a099f99e99dad499b99a999accac9996995a8f99399199098e98c98b98a98798698498198097f97497397297197096fb1296d96c96b96a969b08967966965afc96296095e95d95c95b9c09589579b895395295194c93d93c00093a939b44937b0d935b3ca05b36b2f930a6792e92d92ba2b9f79289f392395598591f91e91c91a917915906905904903902b409008ff8fe8fda36a9b8faac48f88f79c68f5a268f38f28f18f08ee8ed8ea8e98e88e68e48e38e18dfa758ce8cdaa5a07a6e8c98c8acfaf98c5a95a61a5ea598c08bf9bb8bb8ba8b991d9498b58b48af8ab8aa898897896895894b32a9c891890961a2e88d88ca2588a9ee88888788698295094d88188087e87c87b879878876874873872871ad7860b3785e85d85cac5a62a5f858857a2198d9bd9898528b884f84d8e584a8498ac84584484384083f83b82ab30afea99a969fc824a588229c18209249b681d8ec81b81a8188178de81581381181080e80b807806a01aca7f1a910007ee9f57ec9eb7ea7e99207e794b91991484b87d8ad7e07df7dd80f7db8097d67d57d07bc7bb7baa29a248be7b67b59547b394e84e7b08b28e07ad7ac7ab7aa8427a87a77a67a47a27a179e79d79c799a5d78498f9267819b777f77e77d77c91377a7797787777747737727707d376e76d76b76a7697657647639c29f09bc9b574a74994a9187468b07448a881274174080a73c73b7377367357327317307177169838eb91b7127118dd70f84670d70c83d70a7d77087d179f7057027016fe6fd6fb6f96f86e094f8829166dc6db87a8776d86d780c7a56d47d26d26d06cf7346cd6cc6ca6c86c56c36c26a96a88b18ae8a96a477583e7d980569f69e69d70469a69972d69569469369068e8e267167066f66e83c66c66b66a66979a7686667006646fc66266166065f65d65c65a6586576568a787584173f6377a37cf76c63376663172f69762e69168b62862762462362261f6047da8086017a06d15fe5fd5fc6cb5fa6c76c45f75f65f55f46265f05ef5ed5ea5cd7d45cb79b7035c86ff5c66f75c45c362a5c15bf5be5bc5bb5eb5b95b55b473a59559473372e59159062c65e68c58c65558a5ee58758658558258158057d76755e55d55c62d6c168f65b55755662155455355255154f54d54c54a5495475286fa6c65255245235225f152051f51e5b651c51a5195185165155140004f14f068d4ee0004ec0000000000000000000000000000004ba6595f20004b60000000000000000000000000000000000000004834820005b80000000000000000000000000000000000000005ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  entries := 0x48472536463413452423443322121100
  weights := 0x4
  losses := 0x400040004000400040004000400040004000400040004000400040004000400040004000400040004000400040004000200030002000200010001000100010001000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  rows := 0x800080008000800080008000800070007000700060006000500060005000400040005000400040004000400030003000300030002000200020002000100010001000100010001000000010000000000000000000000000000000000000000000000000000000000000000
  cols := 0x800080008000800080008000800070007000700060006000500060005000400040005000400040004000400030003000300030002000200020002000100010001000100010001000000010000000000000000000000000000000000000000000000000000000000000000
  lefts := 0x2e000c0056000e005c0072005000a600d6006000a2009a0104009e011200a80114012a01240100017c014801be01a2016c019e
  rights := 0xd400d200da00da00da00da00d800da00da00da00d200d000d400cc00c400b600aa009c008a007e006e005c004a0034002400140000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 40000000 in
private theorem paidT54_54_0 : Receipt 54 T54_54_0 := by
  refine ⟨?_, ?_, ?_⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  refine joinSpan (b := 6) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 12) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 18) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  refine joinSpan (b := 24) ?_ ?_
  · apply fromSpan
    as_aux_lemma => decide +kernel
  apply fromSpan
  as_aux_lemma => decide +kernel

private theorem board54 (p : Equiv.Perm (Fin 54)) (hr : Turn p) : Success p := by
  have he : Even 54 := ⟨27,rfl⟩
  exact useFree he hr paidT54_54_0 (by decide) rfl

end RookCredit

set_option maxHeartbeats 2000000 in
theorem RookCredit.even_range :
    ∀ n : ℕ, Even n → 14 ≤ n → n ≤ 55 → ∀ p : Equiv.Perm (Fin n),
      Fin.revPerm * p * Fin.revPerm = p → RookCredit.Success p := by
  intro n he lo hi
  obtain ⟨m,hm⟩ := he
  have cases_n : n = 14 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨ n = 22 ∨ n = 24 ∨ n = 26 ∨ n = 28 ∨ n = 30 ∨ n = 32 ∨ n = 34 ∨ n = 36 ∨ n = 38 ∨ n = 40 ∨ n = 42 ∨ n = 44 ∨ n = 46 ∨ n = 48 ∨ n = 50 ∨ n = 52 ∨ n = 54 := by omega
  rcases cases_n with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Rook14.exchange
  · exact Rook16.exchange
  · intro p h
    exact RookCredit.board18 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board20 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board22 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board24 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board26 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board28 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board30 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board32 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board34 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board36 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board38 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board40 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board42 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board44 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board46 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board48 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board50 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board52 p (RookCredit.turn_of_eq h)
  · intro p h
    exact RookCredit.board54 p (RookCredit.turn_of_eq h)


theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  exact RookCredit.even_range

