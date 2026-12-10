import OMAReductions.R_oeis_a005434_R1_H2_R1
import Mathlib

-- Credit: @ZedingZhang
/-! Exact counts of cyclic binary border profiles, proved by reflecting bits
back to the finite sets in the statement. -/
namespace RowlandNumerics
open Finset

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

private def packBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.bit (f 0) (packBits (fun i => f (i+1)) n)

private theorem pack_lt (f : ℕ → Bool) (n : ℕ) : packBits f n < 2^n := by
  induction n generalizing f with
  | zero => simp [packBits]
  | succ n ih =>
    have h := ih (fun i => f (i+1))
    cases b : f 0 <;> simp [packBits,b,Nat.bit,pow_succ] <;> omega

private theorem pack_bit (f : ℕ → Bool) {n j : ℕ} (hj : j<n) :
    (packBits f n).testBit j = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ j =>
      rw [packBits,Nat.testBit_bit_succ]
      exact ih _ (by omega)

private def word (p w : ℕ) (i : Fin p) : Bool := w.testBit i.val

private theorem codes_cover {p : ℕ} (hp : 0 < p) (b : Fin p → Bool) :
    ∃ w < 2^p, word p w = b := by
  let f (i : ℕ) := b ⟨i%p, Nat.mod_lt _ hp⟩
  refine ⟨packBits f p, pack_lt f p, ?_⟩
  funext i
  change (packBits f p).testBit i.val = b i
  rw [pack_bit f i.isLt]
  exact congrArg b (Fin.ext (Nat.mod_eq_of_lt i.isLt))

private def profileCode (p : ℕ) (s : Finset ℕ) : ℕ := packBits (fun i => decide (i∈s)) p

private def gather (p r : ℕ) : List ℕ → ℕ
  | [] => 0
  | w::ws => if primitive (word p w) then
      (2^profileCode p (border r (word p w))) ||| gather p r ws else gather p r ws

private theorem gather_mem (p r : ℕ) (ws : List ℕ) (j : ℕ) :
    (gather p r ws).testBit j = true ↔
      ∃ w ∈ ws, primitive (word p w) ∧ profileCode p (border r (word p w)) = j := by
  induction ws with
  | nil => simp [gather]
  | cons w ws ih =>
    by_cases h : primitive (word p w)
    · simp [gather,h,Nat.testBit_or,Nat.testBit_two_pow,ih]
    · simp [gather,h,ih]

private def measured (p mask : ℕ) := ((range (2^p)).filter (fun j => mask.testBit j)).card

private theorem measured_eq {p : ℕ} (hp : 0<p) (r : ℕ) :
    blockCount p r = measured p (gather p r (List.range (2^p))) := by
  classical
  let ss := (blocks p).image (border r)
  have bound (s : Finset ℕ) (hs : s ∈ ss) {l : ℕ} (hl : l ∈ s) : l<p := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hs
    exact (mem_Ioo.mp (mem_filter.mp hl).1).2
  have inj : Set.InjOn (profileCode p) ↑ss := by
    intro s hs t ht he
    ext l
    by_cases hl : l<p
    · have bit := congrArg (fun x : ℕ => x.testBit l) he
      simpa only [profileCode,pack_bit _ hl,decide_eq_decide] using bit
    · exact ⟨fun h => False.elim (hl (bound s hs h)), fun h => False.elim (hl (bound t ht h))⟩
  have equal : ss.image (profileCode p) =
      (range (2^p)).filter (fun j => (gather p r (List.range (2^p))).testBit j) := by
    ext j
    constructor
    · intro hj
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
      obtain ⟨w,hw,e⟩ := codes_cover hp b
      subst b
      refine mem_filter.mpr ⟨mem_range.mpr (pack_lt _ _), (gather_mem ..).2 ?_⟩
      exact ⟨w,List.mem_range.mpr hw,(mem_filter.mp hb).2,rfl⟩
    · intro hj
      obtain ⟨w,hw,hprim,rfl⟩ := (gather_mem ..).1 (mem_filter.mp hj).2
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨word p w,mem_filter.mpr ⟨mem_univ _,hprim⟩,rfl⟩,rfl⟩
  change ss.card = _
  rw [← card_image_of_injOn inj,equal]
  rfl

private def doubled (p w : ℕ) := w ||| (w <<< p)

private theorem doubled_bit {p w t : ℕ} (hw : w < 2^p) (ht : t < 2*p) :
    (doubled p w).testBit t = w.testBit (t%p) := by
  by_cases below : t < p
  · simp [doubled,Nat.testBit_shiftLeft,show ¬ t ≥ p by omega,Nat.mod_eq_of_lt below]
  · have above : p ≤ t := by omega
    have vanish := Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide : 0<2) above))
    have rem : t%p = t-p := by rw [Nat.mod_eq_sub_mod above, Nat.mod_eq_of_lt (by omega : t-p<p)]
    simp [doubled,Nat.testBit_shiftLeft,above,vanish,rem]

private def equalPrefix (p w t l : ℕ) := decide (w % 2^l = (doubled p w >>> (t%p)) % 2^l)

private theorem equalPrefix_spec {p w l : ℕ} (hp : 0<p) (hw : w<2^p) (hl : l≤p) (t : ℕ) :
    equalPrefix p w t l = true ↔ ∀ i < l, w.testBit i = w.testBit ((i+t)%p) := by
  change decide (_ = _) = true ↔ _
  rw [decide_eq_true_eq]
  have bit (i : ℕ) (hi : i<l) : (doubled p w >>> (t%p)).testBit i = w.testBit ((i+t)%p) := by
    have fit := Nat.mod_lt t hp
    rw [Nat.testBit_shiftRight,doubled_bit hw (by omega),Nat.mod_add_mod,Nat.add_comm t i]
  constructor
  · intro h i hi
    have hi' := congrArg (fun x : ℕ => x.testBit i) h
    simpa [Nat.testBit_mod_two_pow,hi,bit i hi] using hi'
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < l
    · simpa [Nat.testBit_mod_two_pow,hi,bit i hi] using h i hi
    · simp [Nat.testBit_mod_two_pow,hi]

private def primitiveBits (p w : ℕ) :=
  (List.range p).all (fun t => (t == 0) || !(equalPrefix p w t p))

private theorem primitiveBits_spec {p w : ℕ} (hp : 0<p) (hw : w<2^p) :
    primitiveBits p w = true ↔ primitive (word p w) := by
  rw [primitiveBits,List.all_eq_true]
  constructor
  · intro h t ht
    by_contra! same
    have allsame : equalPrefix p w t.val p = true := (equalPrefix_spec hp hw le_rfl _).2 (by
      intro i hi
      simpa [c,word,hp,Nat.mod_eq_of_lt hi] using same ⟨i,hi⟩)
    have stop := h t.val (List.mem_range.mpr t.isLt)
    simp [Nat.ne_of_gt ht,allsame] at stop
  · intro h t ht
    have fit := List.mem_range.mp ht
    by_cases zero : t=0
    · simp [zero]
    · obtain ⟨i,hi⟩ := h ⟨t,fit⟩ (show 0 < t from Nat.pos_of_ne_zero zero)
      have neg : equalPrefix p w t p ≠ true := by
        intro he
        apply hi
        simpa [c,word,hp,Nat.mod_eq_of_lt i.isLt] using (equalPrefix_spec hp hw le_rfl _).1 he i.val i.isLt
      cases he : equalPrefix p w t p <;> simp_all

private def profileBits (p r w : ℕ) :=
  packBits (fun l => decide (0<l) && equalPrefix p w (r+p-l) l) p

private theorem profileBits_spec {p w : ℕ} (hp : 0<p) (hw : w<2^p) (r : ℕ) :
    profileBits p r w = profileCode p (border r (word p w)) := by
  apply Nat.eq_of_testBit_eq
  intro l
  by_cases fit : l<p
  · simp only [profileBits,profileCode,pack_bit _ fit]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq, border,mem_filter,mem_Ioo]
    constructor
    · rintro ⟨pos,h⟩
      refine ⟨⟨pos,fit⟩,?_⟩
      intro i hi
      simpa [c,word,hp,Nat.mod_eq_of_lt i.isLt] using (equalPrefix_spec hp hw (by omega) _).1 h i.val hi
    · rintro ⟨⟨pos,_⟩,h⟩
      refine ⟨pos,(equalPrefix_spec hp hw (by omega) _).2 ?_⟩
      intro i hi
      have hip : i<p := by omega
      simpa [c,word,hp,Nat.mod_eq_of_lt hip] using h ⟨i,hip⟩ hi
  · have bound := Nat.pow_le_pow_right (by decide : 0<2) (show p≤l by omega)
    have a : profileBits p r w < 2^l := (pack_lt _ _).trans_le bound
    have b : profileCode p (border r (word p w)) < 2^l := (pack_lt _ _).trans_le bound
    rw [Nat.testBit_lt_two_pow a,Nat.testBit_lt_two_pow b]

private def gatherBits (p r : ℕ) : List ℕ → ℕ
  | [] => 0
  | w::ws => (if primitiveBits p w then 2^profileBits p r w else 0) ||| gatherBits p r ws

private theorem gatherBits_eq (p r : ℕ) (hp : 0<p) (ws : List ℕ) (bounds : ∀ w∈ws, w<2^p) :
    gatherBits p r ws = gather p r ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := bounds w (List.mem_cons_self ..)
    have tail := ih (fun x hx => bounds x (List.mem_cons_of_mem _ hx))
    by_cases h : primitive (word p w)
    · have he := (primitiveBits_spec hp hw).2 h
      simp [gatherBits,gather,h,he,profileBits_spec hp hw,tail]
    · have he : primitiveBits p w ≠ true := fun he => h ((primitiveBits_spec hp hw).1 he)
      simp [gatherBits,gather,h,he,tail]


private theorem certifies {p r mask total : ℕ} (hp : 0<p)
    (bits : PLift (gatherBits p r (List.range (2^p)) = mask))
    (size : PLift (measured p mask = total)) : blockCount p r = total := by
  rw [measured_eq hp r, ← gatherBits_eq p r hp _ (fun _ hw => List.mem_range.mp hw),
    bits.down, size.down]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits5_0 : PLift (gatherBits 5 0 (List.range 32) = 1109) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size5_0 : PLift (measured 5 1109 = 5) := ⟨rfl⟩
private theorem row5_0 : blockCount 5 0 = 5 :=
  certifies (by decide) bits5_0 size5_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits5_1 : PLift (gatherBits 5 1 (List.range 32) = 1092) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size5_1 : PLift (measured 5 1092 = 3) := ⟨rfl⟩
private theorem row5_1 : blockCount 5 1 = 3 :=
  certifies (by decide) bits5_1 size5_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits5_2 : PLift (gatherBits 5 2 (List.range 32) = 16464) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size5_2 : PLift (measured 5 16464 = 3) := ⟨rfl⟩
private theorem row5_2 : blockCount 5 2 = 3 :=
  certifies (by decide) bits5_2 size5_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits5_3 : PLift (gatherBits 5 3 (List.range 32) = 17664) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size5_3 : PLift (measured 5 17664 = 3) := ⟨rfl⟩
private theorem row5_3 : blockCount 5 3 = 3 :=
  certifies (by decide) bits5_3 size5_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits5_4 : PLift (gatherBits 5 4 (List.range 32) = 1075118080) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size5_4 : PLift (measured 5 1075118080 = 4) := ⟨rfl⟩
private theorem row5_4 : blockCount 5 4 = 4 :=
  certifies (by decide) bits5_4 size5_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits7_0 : PLift (gatherBits 7 0 (List.range 128) = 4398046790997) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size7_0 : PLift (measured 7 4398046790997 = 9) := ⟨rfl⟩
private theorem row7_0 : blockCount 7 0 = 9 :=
  certifies (by decide) bits7_0 size7_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits7_1 : PLift (gatherBits 7 1 (List.range 128) = 274878186564) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size7_1 : PLift (measured 7 274878186564 = 6) := ⟨rfl⟩
private theorem row7_1 : blockCount 7 1 = 6 :=
  certifies (by decide) bits7_1 size7_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits7_2 : PLift (gatherBits 7 2 (List.range 128) = 275952713808) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size7_2 : PLift (measured 7 275952713808 = 6) := ⟨rfl⟩
private theorem row7_2 : blockCount 7 2 = 6 :=
  certifies (by decide) bits7_2 size7_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits7_3 : PLift (gatherBits 7 3 (List.range 128) = 4399120270592) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size7_3 : PLift (measured 7 4399120270592 = 5) := ⟨rfl⟩
private theorem row7_3 : blockCount 7 3 = 5 :=
  certifies (by decide) bits7_3 size7_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits7_4 : PLift (gatherBits 7 4 (List.range 128) = 4611686019502505984) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size7_4 : PLift (measured 7 4611686019502505984 = 5) := ⟨rfl⟩
private theorem row7_4 : blockCount 7 4 = 5 :=
  certifies (by decide) bits7_4 size7_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits7_5 : PLift (gatherBits 7 5 (List.range 128) = 4611690781546119168) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size7_5 : PLift (measured 7 4611690781546119168 = 6) := ⟨rfl⟩
private theorem row7_5 : blockCount 7 5 = 6 :=
  certifies (by decide) bits7_5 size7_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits7_6 : PLift (gatherBits 7 6 (List.range 128) = 85070591730253983858763146538275307520) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size7_6 : PLift (measured 7 85070591730253983858763146538275307520 = 8) := ⟨rfl⟩
private theorem row7_6 : blockCount 7 6 = 8 :=
  certifies (by decide) bits7_6 size7_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits8_0 : PLift (gatherBits 8 0 (List.range 256) = 343597401429) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size8_0 : PLift (measured 8 343597401429 = 9) := ⟨rfl⟩
private theorem row8_0 : blockCount 8 0 = 9 :=
  certifies (by decide) bits8_0 size8_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits8_1 : PLift (gatherBits 8 1 (List.range 256) = 18889465931479654876228) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size8_1 : PLift (measured 8 18889465931479654876228 = 7) := ⟨rfl⟩
private theorem row8_1 : blockCount 8 1 = 7 :=
  certifies (by decide) bits8_1 size8_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits8_2 : PLift (gatherBits 8 2 (List.range 256) = 344672190544) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size8_2 : PLift (measured 8 344672190544 = 7) := ⟨rfl⟩
private theorem row8_2 : blockCount 8 2 = 7 :=
  certifies (by decide) bits8_2 size8_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits8_3 : PLift (gatherBits 8 3 (List.range 256) = 18894077621896128513280) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size8_3 : PLift (measured 8 18894077621896128513280 = 7) := ⟨rfl⟩
private theorem row8_3 : blockCount 8 3 = 7 :=
  certifies (by decide) bits8_3 size8_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits8_4 : PLift (gatherBits 8 4 (List.range 256) = 4611686019502505984) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size8_4 : PLift (measured 8 4611686019502505984 = 5) := ⟨rfl⟩
private theorem row8_4 : blockCount 8 4 = 5 :=
  certifies (by decide) bits8_4 size8_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits8_5 : PLift (gatherBits 8 5 (List.range 256) = 85070591730234615870455342639488172032) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size8_5 : PLift (measured 8 85070591730234615870455342639488172032 = 7) := ⟨rfl⟩
private theorem row8_5 : blockCount 8 5 = 7 :=
  certifies (by decide) bits8_5 size8_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits8_6 : PLift (gatherBits 8 6 (List.range 256) = 85070591730253983858763146538275307520) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size8_6 : PLift (measured 8 85070591730253983858763146538275307520 = 8) := ⟨rfl⟩
private theorem row8_6 : blockCount 8 6 = 8 :=
  certifies (by decide) bits8_6 size8_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits8_7 : PLift (gatherBits 8 7 (List.range 256) = 28948022309329048855892747748749748832814609009212763865647206029553215471616) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size8_7 : PLift (measured 8 28948022309329048855892747748749748832814609009212763865647206029553215471616 = 10) := ⟨rfl⟩
private theorem row8_7 : blockCount 8 7 = 10 :=
  certifies (by decide) bits8_7 size8_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_0 : PLift (gatherBits 9 0 (List.range 512) = 1496577676626844588240573268701473812127968056919381) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_0 : PLift (measured 9 1496577676626844588240573268701473812127968056919381 = 14) := ⟨rfl⟩
private theorem row9_0 : blockCount 9 0 = 14 :=
  certifies (by decide) bits9_0 size9_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_1 : PLift (gatherBits 9 1 (List.range 512) = 1180591625408589612100) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_1 : PLift (measured 9 1180591625408589612100 = 10) := ⟨rfl⟩
private theorem row9_1 : blockCount 9 1 = 10 :=
  certifies (by decide) bits9_1 size9_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_2 : PLift (gatherBits 9 2 (List.range 512) = 5575186299632655785385114771469170887376976) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_2 : PLift (measured 9 5575186299632655785385114771469170887376976 = 10) := ⟨rfl⟩
private theorem row9_2 : blockCount 9 2 = 10 :=
  certifies (by decide) bits9_2 size9_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_3 : PLift (gatherBits 9 3 (List.range 512) = 5575186299632655785383934179852507924153600) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_3 : PLift (measured 9 5575186299632655785383934179852507924153600 = 7) := ⟨rfl⟩
private theorem row9_3 : blockCount 9 3 = 7 :=
  certifies (by decide) bits9_3 size9_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_4 : PLift (gatherBits 9 4 (List.range 512) = 85070591730253958683569171944239857664) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_4 : PLift (measured 9 85070591730253958683569171944239857664 = 7) := ⟨rfl⟩
private theorem row9_4 : blockCount 9 4 = 7 :=
  certifies (by decide) bits9_4 size9_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_5 : PLift (gatherBits 9 5 (List.range 512) = 1496577676626929658832303503317344267470314412179456) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_5 : PLift (measured 9 1496577676626929658832303503317344267470314412179456 = 8) := ⟨rfl⟩
private theorem row9_5 : blockCount 9 5 = 8 :=
  certifies (by decide) bits9_5 size9_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_6 : PLift (gatherBits 9 6 (List.range 512) = 28948022309329048855892746252171976963402566758140394993723159148516557717504) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_6 : PLift (measured 9 28948022309329048855892746252171976963402566758140394993723159148516557717504 = 9) := ⟨rfl⟩
private theorem row9_6 : blockCount 9 6 = 9 :=
  certifies (by decide) bits9_6 size9_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_7 : PLift (gatherBits 9 7 (List.range 512) = 28948022309329048855892747748749748832814609009212763865647206029553215471616) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_7 : PLift (measured 9 28948022309329048855892747748749748832814609009212763865647206029553215471616 = 10) := ⟨rfl⟩
private theorem row9_7 : blockCount 9 7 = 10 :=
  certifies (by decide) bits9_7 size9_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits9_8 : PLift (gatherBits 9 8 (List.range 512) = 3351951982485649274893506249551461531869841455148100584175632538774437463871395837174073345007670539346134678446707826968101164601178569394528812294733824) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size9_8 : PLift (measured 9 3351951982485649274893506249551461531869841455148100584175632538774437463871395837174073345007670539346134678446707826968101164601178569394528812294733824 = 13) := ⟨rfl⟩
private theorem row9_8 : blockCount 9 8 = 13 :=
  certifies (by decide) bits9_8 size9_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_0 : PLift (gatherBits 10 0 (List.range 1024) = 89202980794122492566144348830119343863186773) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_0 : PLift (measured 10 89202980794122492566144348830119343863186773 = 14) := ⟨rfl⟩
private theorem row10_0 : blockCount 10 0 = 14 :=
  certifies (by decide) bits10_0 size10_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_1 : PLift (gatherBits 10 1 (List.range 1024) = 31828687130226345097944463881396533766429193656953889359549391293132637586665066664838212) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_1 : PLift (measured 10 31828687130226345097944463881396533766429193656953889359549391293132637586665066664838212 = 13) := ⟨rfl⟩
private theorem row10_1 : blockCount 10 1 = 13 :=
  certifies (by decide) bits10_1 size10_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_2 : PLift (gatherBits 10 2 (List.range 1024) = 1480351212259863707728) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_2 : PLift (measured 10 1480351212259863707728 = 10) := ⟨rfl⟩
private theorem row10_2 : blockCount 10 2 = 10 :=
  certifies (by decide) bits10_2 size10_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_3 : PLift (gatherBits 10 3 (List.range 1024) = 5923720513951427006609907453928844740805888) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_3 : PLift (measured 10 5923720513951427006609907453928844740805888 = 11) := ⟨rfl⟩
private theorem row10_3 : blockCount 10 3 = 11 :=
  certifies (by decide) bits10_3 size10_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_4 : PLift (gatherBits 10 4 (List.range 1024) = 89203065864714222820101556659765390263779328) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_4 : PLift (measured 10 89203065864714222820101556659765390263779328 = 8) := ⟨rfl⟩
private theorem row10_4 : blockCount 10 4 = 8 :=
  certifies (by decide) bits10_4 size10_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_5 : PLift (gatherBits 10 5 (List.range 1024) = 31828687130255293120253792930252426514177943304620501071188408165489416472274428728705024) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_5 : PLift (measured 10 31828687130255293120253792930252426514177943304620501071188408165489416472274428728705024 = 10) := ⟨rfl⟩
private theorem row10_5 : blockCount 10 5 = 10 :=
  certifies (by decide) bits10_5 size10_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_6 : PLift (gatherBits 10 6 (List.range 1024) = 28948022309329048855892746252171976963402566758140394993723159148516557717504) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_6 : PLift (measured 10 28948022309329048855892746252171976963402566758140394993723159148516557717504 = 9) := ⟨rfl⟩
private theorem row10_6 : blockCount 10 6 = 9 :=
  certifies (by decide) bits10_6 size10_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_7 : PLift (gatherBits 10 7 (List.range 1024) = 3351951982485649274893506249551461531869841455148098344430890360930441007518415692222777903590581749670256714295454327322447683466852289692637965466992640) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_7 : PLift (measured 10 3351951982485649274893506249551461531869841455148098344430890360930441007518415692222777903590581749670256714295454327322447683466852289692637965466992640 = 11) := ⟨rfl⟩
private theorem row10_7 : blockCount 10 7 = 11 :=
  certifies (by decide) bits10_7 size10_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_8 : PLift (gatherBits 10 8 (List.range 1024) = 3351951982485649274893506249551461531869841455148100584175632538774437463871395837174073345007670539346134678446707826968101164601178569394528812294733824) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_8 : PLift (measured 10 3351951982485649274893506249551461531869841455148100584175632538774437463871395837174073345007670539346134678446707826968101164601178569394528812294733824 = 13) := ⟨rfl⟩
private theorem row10_8 : blockCount 10 8 = 13 :=
  certifies (by decide) bits10_8 size10_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits10_9 : PLift (gatherBits 10 9 (List.range 1024) = 44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005300094296008300814036435837448061854357224423114866601528298845211017790857733544959777576915648936867604029811367482523487733554462506534629802838035266895617378830812297483659507289965053076345256369192960) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size10_9 : PLift (measured 10 44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005300094296008300814036435837448061854357224423114866601528298845211017790857733544959777576915648936867604029811367482523487733554462506534629802838035266895617378830812297483659507289965053076345256369192960 = 17) := ⟨rfl⟩
private theorem row10_9 : blockCount 10 9 = 17 :=
  certifies (by decide) bits10_9 size10_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_0 : PLift (gatherBits 11 0 (List.range 2048) = 20065826040452474621738395244141115820123061381619162977212070095324448220432589806036630768881181530864650607514107620783400081950197469930914838511154424413579562440504076395456211646828020801327053751637) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_0 : PLift (measured 11 20065826040452474621738395244141115820123061381619162977212070095324448220432589806036630768881181530864650607514107620783400081950197469930914838511154424413579562440504076395456211646828020801327053751637 = 26) := ⟨rfl⟩
private theorem row11_0 : blockCount 11 0 = 26 :=
  certifies (by decide) bits11_0 size11_0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_1 : PLift (gatherBits 11 1 (List.range 2048) = 253266331108459042877954581524118722595974501479640924072000569439126758509088631982403994686743232270789042556973643275789915278046406442831328058439745219693309039581996532804) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_1 : PLift (measured 11 253266331108459042877954581524118722595974501479640924072000569439126758509088631982403994686743232270789042556973643275789915278046406442831328058439745219693309039581996532804 = 16) := ⟨rfl⟩
private theorem row11_1 : blockCount 11 1 = 16 :=
  certifies (by decide) bits11_1 size11_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_2 : PLift (gatherBits 11 2 (List.range 2048) = 3685510180489786476798393145496356338786055879312930105836138965083617346086082863367255267646371578723034997009362659967205784030864492632559254437402126854290161744) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_2 : PLift (measured 11 3685510180489786476798393145496356338786055879312930105836138965083617346086082863367255267646371578723034997009362659967205784030864492632559254437402126854290161744 = 16) := ⟨rfl⟩
private theorem row11_2 : blockCount 11 2 = 16 :=
  certifies (by decide) bits11_2 size11_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_3 : PLift (gatherBits 11 3 (List.range 2048) = 14396524142538228424993723224595141948383030778566133225922417832357880258148761186918067785596639288699533932411106124344879557527560520749258310129976292684088576) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_3 : PLift (measured 11 14396524142538228424993723224595141948383030778566133225922417832357880258148761186918067785596639288699533932411106124344879557527560520749258310129976292684088576 = 15) := ⟨rfl⟩
private theorem row11_3 : blockCount 11 3 = 15 :=
  certifies (by decide) bits11_3 size11_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_4 : PLift (gatherBits 11 4 (List.range 2048) = 14396524142538228424993723224595141948383030778566133225922417832357880258148761215375160584581776805045195100891001952748039694928142411525507571804915349214003200) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_4 : PLift (measured 11 14396524142538228424993723224595141948383030778566133225922417832357880258148761215375160584581776805045195100891001952748039694928142411525507571804915349214003200 = 11) := ⟨rfl⟩
private theorem row11_4 : blockCount 11 4 = 11 :=
  certifies (by decide) bits11_4 size11_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_5 : PLift (gatherBits 11 5 (List.range 2048) = 3685510180489786476798393145496356338786055879312930105836138965083617346086122649224270941935702130086115811550936102526649589617211166137031555604589217192863596544) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_5 : PLift (measured 11 3685510180489786476798393145496356338786055879312930105836138965083617346086122649224270941935702130086115811550936102526649589617211166137031555604589217192863596544 = 12) := ⟨rfl⟩
private theorem row11_5 : blockCount 11 5 = 12 :=
  certifies (by decide) bits11_5 size11_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_6 : PLift (gatherBits 11 6 (List.range 2048) = 253266331108459042877957933476101208245249394985890475533532439280581906609672807614942729338277838765608682596265762762480116090166625924885839330615597529693128584880684269568) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_6 : PLift (measured 11 253266331108459042877957933476101208245249394985890475533532439280581906609672807614942729338277838765608682596265762762480116090166625924885839330615597529693128584880684269568 = 12) := ⟨rfl⟩
private theorem row11_6 : blockCount 11 6 = 12 :=
  certifies (by decide) bits11_6 size11_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_7 : PLift (gatherBits 11 7 (List.range 2048) = 20065826040452474621738395244141115820123061381619166329164052580973723113938839357498162638722636678962995038404468511438548687582958320278238577347236886633801788096266274314564508409160430542595339321344) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_7 : PLift (measured 11 20065826040452474621738395244141115820123061381619166329164052580973723113938839357498162638722636678962995038404468511438548687582958320278238577347236886633801788096266274314564508409160430542595339321344 = 12) := ⟨rfl⟩
private theorem row11_7 : blockCount 11 7 = 12 :=
  certifies (by decide) bits11_7 size11_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_8 : PLift (gatherBits 11 8 (List.range 2048) = 44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868534446393955841865646212581804451773055399704725886121835617842076445023079591764315451708551816961376973805825021267813779585784530254778233611218350768128) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_8 : PLift (measured 11 44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005280028469967848339414697442203604155623211857659868534446393955841865646212581804451773055399704725886121835617842076445023079591764315451708551816961376973805825021267813779585784530254778233611218350768128 = 14) := ⟨rfl⟩
private theorem row11_8 : blockCount 11 8 = 14 :=
  certifies (by decide) bits11_8 size11_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_9 : PLift (gatherBits 11 9 (List.range 2048) = 44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005300094296008300814036435837448061854357224423114866601528298845211017790857733544959777576915648936867604029811367482523487733554462506534629802838035266895617378830812297483659507289965053076345256369192960) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_9 : PLift (measured 11 44942328371557897693232629769725618340449424473557664318357520289433168951375240783177119330601884005300094296008300814036435837448061854357224423114866601528298845211017790857733544959777576915648936867604029811367482523487733554462506534629802838035266895617378830812297483659507289965053076345256369192960 = 17) := ⟨rfl⟩
private theorem row11_9 : blockCount 11 9 = 17 :=
  certifies (by decide) bits11_9 size11_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def bits11_10 : PLift (gatherBits 11 10 (List.range 2048) = 8079251517827751825178719172167487990111025667428871008032586356881163784716972723299300352880728365922179490230474504873529889787622730273772038096612070780157719341825249022937549437597413026699014409596419529443883755296349778656458238806993232315036060609452283766104052296732675429429061641207722220831414970309616864916586111219170087071116523116147619200059075308668643243303150679444736391541333170951173478441648694523934329824163087150492778869639276314710779032442123486207112687633729112828150992941077444586559438104326695289932771322573505682098254557504835454598679681434013514788166303143123874742272) := ⟨rfl⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def size11_10 : PLift (measured 11 8079251517827751825178719172167487990111025667428871008032586356881163784716972723299300352880728365922179490230474504873529889787622730273772038096612070780157719341825249022937549437597413026699014409596419529443883755296349778656458238806993232315036060609452283766104052296732675429429061641207722220831414970309616864916586111219170087071116523116147619200059075308668643243303150679444736391541333170951173478441648694523934329824163087150492778869639276314710779032442123486207112687633729112828150992941077444586559438104326695289932771322573505682098254557504835454598679681434013514788166303143123874742272 = 21) := ⟨rfl⟩
private theorem row11_10 : blockCount 11 10 = 21 :=
  certifies (by decide) bits11_10 size11_10

end RowlandNumerics

namespace OMA.Solution_oeis_a005434_R1_H2_R1_H2
open Finset RowlandNumerics

set_option maxHeartbeats 4000000 in
theorem main : OMA.R_oeis_a005434_R1_H2_R1.H2 := by
  intro p hp r hr
  change blockCount p r = _
  have allowed : (Icc 1 12).filter (fun p : ℕ => ¬p ∣ 12) =
      ({5,7,8,9,10,11} : Finset ℕ) := by decide
  rw [allowed] at hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact row5_0
    · exact row5_1
    · exact row5_2
    · exact row5_3
    · exact row5_4
  · have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row7_0
    · exact row7_1
    · exact row7_2
    · exact row7_3
    · exact row7_4
    · exact row7_5
    · exact row7_6
  · have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row8_0
    · exact row8_1
    · exact row8_2
    · exact row8_3
    · exact row8_4
    · exact row8_5
    · exact row8_6
    · exact row8_7
  · have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row9_0
    · exact row9_1
    · exact row9_2
    · exact row9_3
    · exact row9_4
    · exact row9_5
    · exact row9_6
    · exact row9_7
    · exact row9_8
  · have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row10_0
    · exact row10_1
    · exact row10_2
    · exact row10_3
    · exact row10_4
    · exact row10_5
    · exact row10_6
    · exact row10_7
    · exact row10_8
    · exact row10_9
  · have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row11_0
    · exact row11_1
    · exact row11_2
    · exact row11_3
    · exact row11_4
    · exact row11_5
    · exact row11_6
    · exact row11_7
    · exact row11_8
    · exact row11_9
    · exact row11_10

end OMA.Solution_oeis_a005434_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a005434_R1_H2_R1.H2 :=
  OMA.Solution_oeis_a005434_R1_H2_R1_H2.main
