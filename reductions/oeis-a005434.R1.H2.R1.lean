import OMAReductions.R_oeis_a005434_R1
import Mathlib

/-! Finite corrections to Rowland's twelve-step inequality.
The primitive block interpretation in `basic_fiber` follows the proof in
PR 224440 by @broniu155, based on @Brean0's root reduction (PR 141095). -/
namespace PeriodCorrection
open Finset OMA.S_oeis_a005434
private def signatures (n : ℕ) := univ.image (@autocorrelation n)
private def basic (n : ℕ) (s : Finset ℕ) : ℕ := (insert n (s.erase 0)).min' (by simp)
private def c (p : ℕ) (b : Fin p → Bool) (i : ℕ) :=
  if h : 0 < p then b ⟨i % p, Nat.mod_lt i h⟩ else false
private def primitive {p : ℕ} (b : Fin p → Bool) :=
  ∀ t : Fin p, 0 < t.val → ∃ i : Fin p, c p b i ≠ c p b (i.val + t.val)
private def border {p : ℕ} (r : ℕ) (b : Fin p → Bool) :=
  (Ioo 0 p).filter fun l =>
    ∀ i : Fin p, i.val < l → c p b i = c p b (i.val + (r + p - l))
private instance {p : ℕ} : DecidablePred (@primitive p) := fun b => by
  unfold primitive
  infer_instance

private def blocks (p : ℕ) := (univ : Finset (Fin p → Bool)).filter primitive
private def blockCount (p r : ℕ) := ((blocks p).image (border r)).card

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1600 in
private theorem basic_facts {p n : ℕ} (positive : 0 < p) (fits : 2*p ≤ n) :
    ((signatures n).filter fun s => basic n s = p).card = blockCount p (n%p) ∧
    ∀ s ∈ signatures n, basic n s = p → ∀ q, q<n → q+p≤n → (q∈s ↔ p∣q) := by
  classical
  let extend (n : ℕ) {p : ℕ} (b : Fin p → Bool) := fun i : Fin n => c p b i
  have cmod {p i j : ℕ} {b : Fin p → Bool} (h : i % p = j % p) :
      c p b i = c p b j := by
    by_cases hp : 0 < p
    · simp only [c, dif_pos hp]
      exact congrArg b (Fin.ext h)
    · simp [c, hp]
  have mem_sig {n : ℕ} (w : Fin n → Bool) (q : ℕ) :
      q ∈ autocorrelation w ↔ q < n ∧
        ∀ j : ℕ, ∀ h : j + q < n, w ⟨j, by omega⟩ = w ⟨j + q, h⟩ := by
    simp only [autocorrelation, mem_filter, mem_range]
    constructor
    · rintro ⟨hq, hw⟩
      exact ⟨hq, fun j hj => hw ⟨j, by omega⟩ hj⟩
    · rintro ⟨hq, hw⟩
      exact ⟨hq, fun j hj => hw j.val hj⟩
  have mem_basic {n p : ℕ} {s : Finset ℕ} (hp : 0 < p) (hpn : p < n) :
      basic n s = p ↔ p ∈ s ∧ ∀ q ∈ s, 0 < q → p ≤ q := by
    constructor
    · intro h
      have hb := min'_mem (insert n (s.erase 0)) (by simp : (insert n (s.erase 0)).Nonempty)
      change basic n s ∈ insert n (s.erase 0) at hb
      rw [h] at hb
      exact ⟨(mem_erase.mp ((mem_insert.mp hb).resolve_left (by omega))).2,
        fun q hq hq0 => h ▸ min'_le _ q (mem_insert_of_mem (mem_erase.mpr ⟨by omega, hq⟩))⟩
    · rintro ⟨h, hl⟩
      apply le_antisymm
      · exact min'_le _ p (mem_insert_of_mem (mem_erase.mpr ⟨by omega, h⟩))
      · apply le_min'
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · omega
        exact hl q (mem_erase.mp hq).2 (by have := (mem_erase.mp hq).1; omega)
  have period_iff {p n q : ℕ} {b : Fin p → Bool} (hp : 0 < p) (hn : p ≤ n)
      (hq : q + p ≤ n) (hqn : q < n) (hb : primitive b) :
      q ∈ autocorrelation (extend n b) ↔ p ∣ q := by
    rw [mem_sig, and_iff_right hqn]
    constructor
    · intro hall
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra hz
      let t : Fin p := ⟨q % p, Nat.mod_lt q hp⟩
      obtain ⟨i, hi⟩ := hb t (by dsimp [t]; omega)
      apply hi
      change c p b i.val = c p b (i.val + q % p)
      have he := hall i.val (by have := i.isLt; omega)
      exact he.trans (cmod (by rw [Nat.add_mod_mod]))
    · intro h j _
      exact cmod (by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod])
  have from_block {p n : ℕ} {b : Fin p → Bool} (hp : 0 < p) (hn : 2*p ≤ n) :
      basic n (autocorrelation (extend n b)) = p ↔ primitive b := by
    rw [mem_basic hp (by omega)]
    constructor
    · rintro ⟨_, h⟩ t ht
      by_contra! hh
      have get : ∀ j : ℕ, c p b j = c p b (j + t.val) := by
        intro j
        let i : Fin p := ⟨j % p, Nat.mod_lt j hp⟩
        exact (cmod (Nat.mod_mod _ _).symm).trans
          ((hh i).trans (cmod (by show (j % p + t.val) % p = _; rw [Nat.mod_add_mod])))
      have hm : t.val ∈ autocorrelation (extend n b) :=
        (mem_sig _ _).2 ⟨by have := t.isLt; omega, fun j _ => get j⟩
      have := h t.val hm ht
      have := t.isLt
      omega
    · intro hb
      refine ⟨(period_iff hp (by omega) (by omega) (by omega) hb).2 (dvd_refl p), ?_⟩
      intro q hq hq0
      by_contra! hlt
      have hd : p ∣ q := (period_iff hp (by omega) (by omega) (by omega) hb).1 hq
      exact (not_le.mpr hlt) (Nat.le_of_dvd hq0 hd)
  have image_blocks {p n : ℕ} (hp : 0 < p) (hn : 2*p ≤ n) :
      ((signatures n).filter fun s => basic n s = p) =
        (blocks p).image (fun b => autocorrelation (extend n b)) := by
    ext s
    simp only [signatures, mem_filter, mem_image, mem_univ, true_and, blocks]
    constructor
    · rintro ⟨⟨w, rfl⟩, h⟩
      let b (i : Fin p) := w ⟨i.val, by have := i.isLt; omega⟩
      have hper := (mem_sig w p).1 ((mem_basic hp (by omega)).1 h).1
      have same : ∀ j : ℕ, ∀ hj : j < n, w ⟨j, hj⟩ = c p b j := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ih =>
          intro hj
          by_cases hjp : j < p
          · simp [c, b, hp, Nat.mod_eq_of_lt hjp]
          · have e : j - p + p = j := by omega
            have eq := hper.2 (j-p) (by omega)
            have ei := ih (j-p) (by omega) (by omega)
            rw [show (⟨j-p+p, _⟩ : Fin n) = ⟨j, hj⟩ from Fin.ext e] at eq
            exact eq.symm.trans (ei.trans (cmod (by nth_rw 2 [← e]; rw [Nat.add_mod_right])))
      have he : extend n b = w := funext fun i => (same i.val i.isLt).symm
      exact ⟨b, (from_block hp hn).1 (he ▸ h), by rw [he]⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨extend n b, rfl⟩, (from_block hp hn).2 hb⟩
  have mem_border {n p l : ℕ} {b : Fin p → Bool} (hp : 0 < p) (hn : 2*p ≤ n)
      (hl : 0 < l) (hlp : l < p) :
      l ∈ border (n % p) b ↔ n - l ∈ autocorrelation (extend n b) := by
    have e : n - l + p = p * (n / p) + (n % p + p - l) := by
      have := Nat.mod_add_div n p
      omega
    have shift : ∀ j : ℕ, c p b (j + (n-l)) = c p b (j + (n % p + p - l)) := by
      intro j
      apply cmod
      calc
        (j + (n-l)) % p = (j + (n-l) + p) % p := by rw [Nat.add_mod_right]
        _ = (j + (n % p + p - l) + (n / p) * p) % p := by
          rw [Nat.add_assoc, e, Nat.mul_comm p (n / p)]
          congr 1
          omega
        _ = _ := by rw [Nat.add_mul_mod_self_right]
    simp only [border, mem_filter, mem_Ioo, hl, hlp, and_self, true_and,
      mem_sig, show n-l<n by omega, extend]
    constructor
    · intro h j hj
      have hjl : j < l := by omega
      exact (h ⟨j, by omega⟩ hjl).trans (shift j).symm
    · intro h i hi
      exact (h i.val (by omega)).trans (shift i.val)
  have card_blocks {p n : ℕ} (hp : 0 < p) (hn : 2*p ≤ n) :
      ((signatures n).filter fun s => basic n s = p).card = blockCount p (n % p) := by
    rw [image_blocks hp hn]
    let project (s : Finset ℕ) := (Ioo 0 p).filter fun l => n-l ∈ s
    have project_sig (b : Fin p → Bool) : project (autocorrelation (extend n b)) = border (n%p) b := by
      ext l
      by_cases hl : 0 < l ∧ l < p
      · simpa [project, mem_filter, mem_Ioo, hl] using (mem_border hp hn hl.1 hl.2 (b := b)).symm
      · simp [project, border, mem_filter, mem_Ioo, hl]
    have hinj : Set.InjOn project ↑((blocks p).image fun b => autocorrelation (extend n b)) := by
      intro s hs t ht h
      obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hs)
      obtain ⟨d, hd, rfl⟩ := mem_image.mp (mem_coe.mp ht)
      have hbp := (mem_filter.mp hb).2
      have hdp := (mem_filter.mp hd).2
      ext q
      by_cases hqn : q < n
      · by_cases hqp : q+p ≤ n
        · rw [period_iff hp (by omega) hqp hqn hbp, period_iff hp (by omega) hqp hqn hdp]
        · have he : n-(n-q) = q := by omega
          have hq : n-q ∈ Ioo 0 p := by simp [mem_Ioo]; omega
          have hm : n-q ∈ project (autocorrelation (extend n b)) ↔
                    n-q ∈ project (autocorrelation (extend n d)) := by rw [h]
          simpa [project, mem_filter, hq, he] using hm
      · simp [mem_sig, hqn]
    have himg : (((blocks p).image fun b => autocorrelation (extend n b)).image project) =
        (blocks p).image (border (n%p)) := by
      rw [image_image]
      exact image_congr fun b _ => project_sig b
    rw [← card_image_of_injOn hinj, himg]
    rfl
  refine ⟨card_blocks positive fits, ?_⟩
  intro s hs hb q hqn hqp
  have hs' : s ∈ (blocks p).image (fun b => autocorrelation (extend n b)) := by
    rw [← image_blocks positive fits]
    exact mem_filter.mpr ⟨hs,hb⟩
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hs'
  exact period_iff positive (by omega) hqp hqn (mem_filter.mp hb').2

private theorem basic_fiber {p n : ℕ} (positive : 0 < p) (fits : 2*p ≤ n) :
    ((signatures n).filter fun s => basic n s = p).card = blockCount p (n%p) :=
  (basic_facts positive fits).1

private def chosen : Finset ℕ := (Icc 1 12).filter (fun p => ¬ p ∣ 12)
private def midCount (n : ℕ) := ((signatures n).filter fun s => 12 < basic n s ∧ 2*basic n s ≤ n).card
private def restrictedCount (start n : ℕ) :=
  ((signatures n).filter fun s => 2*basic n s ≤ n ∧ (start<24 ∨ 12∉s)).card

private theorem split_even_count {start n : ℕ} (hst : 24 ≤ start) (hn : 24 ≤ n) :
    restrictedCount start n = midCount n + ∑ p ∈ chosen, blockCount p (n%p) := by
  classical
  have positive (s : Finset ℕ) : 0 < basic n s := by
    have hm : basic n s ∈ insert n (s.erase 0) := min'_mem _ _
    rcases mem_insert.mp hm with h | h
    · omega
    · have := (mem_erase.mp h).1
      omega
  have gate (s : Finset ℕ) (hs : s ∈ signatures n) (hshort : 2*basic n s ≤ n) :
      12 ∉ s ↔ ¬ basic n s ∣ 12 :=
    not_congr ((basic_facts (positive s) hshort).2 s hs rfl 12 (by omega) (by omega))
  let X := (signatures n).filter fun s => 2*basic n s ≤ n ∧ 12∉s
  have hr : restrictedCount start n = X.card := by
    simp [restrictedCount,X,show ¬start<24 by omega]
  have bigEq : X.filter (fun s => 12<basic n s) =
      (signatures n).filter (fun s => 12<basic n s ∧ 2*basic n s ≤ n) := by
    ext s
    simp only [X,mem_filter]
    constructor
    · rintro ⟨⟨hs,hh,_⟩,big⟩
      exact ⟨hs,big,hh⟩
    · rintro ⟨hs,big,hh⟩
      exact ⟨⟨hs,hh,(gate s hs hh).2 (fun hdiv => (not_lt_of_ge (Nat.le_of_dvd (by decide) hdiv)) big)⟩,big⟩
  have smallEq : X.filter (fun s => ¬12<basic n s) =
      (signatures n).filter (fun s => basic n s ∈ chosen) := by
    ext s
    simp only [X,chosen,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨hs,hh,hg⟩,hle⟩
      exact ⟨hs,⟨positive s,by omega⟩,(gate s hs hh).1 hg⟩
    · rintro ⟨hs,⟨hp,hle⟩,hdiv⟩
      have hh : 2*basic n s≤n := by omega
      exact ⟨⟨hs,hh,(gate s hs hh).2 hdiv⟩,by omega⟩
  have hf := Finset.sum_card_fiberwise_eq_card_filter (signatures n) chosen (basic n)
  have split := Finset.card_filter_add_card_filter_not (s:=X) (fun s => 12<basic n s)
  rw [bigEq,smallEq,←hf] at split
  rw [hr,←split]
  apply congrArg ((midCount n)+·)
  apply sum_congr rfl
  intro p hp
  have hm := mem_Icc.mp (mem_filter.mp hp).1
  exact basic_fiber (by omega) (by omega)

end PeriodCorrection

-- Credit: @ZedingZhang
namespace OMA.R_oeis_a005434_R1_H2_R1
open Finset OMA.S_oeis_a005434

/-- The eleven positive even starts below length 24. -/
def H1 : Prop :=
  let low (n : ℕ) := ((univ.image (@autocorrelation n)).filter (fun s =>
    2*(insert n (s.erase 0)).min' (by simp) ≤ n)).card
  ∀ k : ℕ, 1≤k → k<12 → (low (2*k+1) : ℤ)-low (2*k) - (low (2*k+13)-low (2*k+12)) < (a (k+6):ℤ)-a k

/-- Finite table of primitive cyclic binary blocks. Each row has at most 11 phases. -/
def H2 : Prop :=
  let row : ℕ → List ℕ := fun
    | 5 => [5, 3, 3, 3, 4]
    | 7 => [9, 6, 6, 5, 5, 6, 8]
    | 8 => [9, 7, 7, 7, 5, 7, 8, 10]
    | 9 => [14, 10, 10, 7, 7, 8, 9, 10, 13]
    | 10 => [14, 13, 10, 11, 8, 10, 9, 11, 13, 17]
    | 11 => [26, 16, 16, 15, 11, 12, 12, 12, 14, 17, 21]
    | _ => []
  let c (p : ℕ) (b : Fin p → Bool) (i : ℕ) := if h : 0 < p then b ⟨i%p,Nat.mod_lt i h⟩ else false
  ∀ p ∈ (Icc 1 12).filter (fun p : ℕ => ¬p∣12), ∀ r : ℕ, r < p →
    let prims := (univ : Finset (Fin p → Bool)).filter (fun b => ∀ t : Fin p, 0 < t.val →
      ∃ i : Fin p, c p b i ≠ c p b (i.val+t.val))
    (prims.image (fun b => (Ioo 0 p).filter (fun l => ∀ i : Fin p, i.val < l →
      c p b i = c p b (i.val+(r+p-l))))).card = (row p).getD r 0

/-- Only least periods 13 through half the word length remain in the unknown count. -/
def H3 : Prop :=
  let row : ℕ → List ℕ := fun
    | 5 => [5, 3, 3, 3, 4]
    | 7 => [9, 6, 6, 5, 5, 6, 8]
    | 8 => [9, 7, 7, 7, 5, 7, 8, 10]
    | 9 => [14, 10, 10, 7, 7, 8, 9, 10, 13]
    | 10 => [14, 13, 10, 11, 8, 10, 9, 11, 13, 17]
    | 11 => [26, 16, 16, 15, 11, 12, 12, 12, 14, 17, 21]
    | _ => []
  let sector (n : ℕ) : ℤ := ∑ p ∈ (Icc 1 12).filter (fun p : ℕ => ¬p∣12), ((row p).getD (n%p) 0 : ℕ)
  let mid (n : ℕ) := ((univ.image (@autocorrelation n)).filter (fun s =>
    let p := (insert n (s.erase 0)).min' (by simp)
    12<p ∧ 2*p≤n)).card
  ∀ k : ℕ, 12≤k →
    let n := 2*k
    0 < (mid (n+13):ℤ)-mid (n+12)-mid (n+1)+mid n + sector (n+13)-sector (n+12)-sector (n+1)+sector n + a (k+6)-a k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005434_R1.H2 := by
  classical
  intro early table later
  let row : ℕ → List ℕ := fun
    | 5 => [5, 3, 3, 3, 4]
    | 7 => [9, 6, 6, 5, 5, 6, 8]
    | 8 => [9, 7, 7, 7, 5, 7, 8, 10]
    | 9 => [14, 10, 10, 7, 7, 8, 9, 10, 13]
    | 10 => [14, 13, 10, 11, 8, 10, 9, 11, 13, 17]
    | 11 => [26, 16, 16, 15, 11, 12, 12, 12, 14, 17, 21]
    | _ => []
  let sector (n : ℕ) : ℤ := ∑ p ∈ PeriodCorrection.chosen, ((row p).getD (n%p) 0 : ℕ)
  have compute {p r : ℕ} (hp : p ∈ PeriodCorrection.chosen) (hr : r<p) :
      PeriodCorrection.blockCount p r = (row p).getD r 0 := table p hp r hr
  have combine {n start : ℕ} (hs : 24 ≤ start) (hn : 24 ≤ n) :
      (PeriodCorrection.restrictedCount start n : ℤ) = PeriodCorrection.midCount n + sector n := by
    rw [PeriodCorrection.split_even_count hs hn, Nat.cast_add, Nat.cast_sum]
    apply congrArg ((PeriodCorrection.midCount n : ℤ)+·)
    apply sum_congr rfl
    intro p hp
    have pos := (mem_Icc.mp (mem_filter.mp hp).1).1
    rw [compute hp (Nat.mod_lt _ (by omega))]
  intro k hk
  change (PeriodCorrection.restrictedCount (2*k) (2*k+1) : ℤ) - PeriodCorrection.restrictedCount (2*k) (2*k) -
    (PeriodCorrection.restrictedCount (2*k) (2*k+13) - PeriodCorrection.restrictedCount (2*k) (2*k+12)) < (a (k+6):ℤ)-a k
  by_cases h : k<12
  · have hsmall : 2*k<24 := by omega
    simpa only [PeriodCorrection.restrictedCount,PeriodCorrection.signatures, PeriodCorrection.basic,hsmall,true_or,and_true] using early k hk h
  · have z := later k (by omega)
    change 0 < (PeriodCorrection.midCount (2*k+13):ℤ)-PeriodCorrection.midCount (2*k+12)-PeriodCorrection.midCount (2*k+1)+PeriodCorrection.midCount (2*k) + sector (2*k+13)-sector (2*k+12)-sector (2*k+1)+sector (2*k) + a (k+6)-a k at z
    rw [combine (by omega) (by omega),combine (by omega) (by omega),combine (by omega) (by omega),combine (by omega) (by omega)]
    omega

end OMA.R_oeis_a005434_R1_H2_R1

