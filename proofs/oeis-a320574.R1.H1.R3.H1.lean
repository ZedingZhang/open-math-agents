import OMAReductions.R_oeis_a320574_R1_H1_R3
import Mathlib

/-!
# Integer gap-price certificates for all board sizes from 5 through 256

Credit: @ZedingZhang. The ordered-pair computations, bit population count,
permutation lower certificate and ordinary distance threshold masks are
reused from @dogaozden, PR 248619 (Apache-2.0). The diagonal discount, its
threshold masks and the permutation/price data here certify transposition
symmetry. Every finite equality is checked by kernel reduction.
-/
namespace DiagonalRookNumerics
open OMA.S_oeis_a320574 Finset
open scoped BigOperators

private def PriceWitness (n : ℕ) : Prop :=
  ∃ (τ : Equiv.Perm (Fin n)) (W C : ℕ) (q u : ℕ → ℕ),
    (∀ x y, 0 < x → x < n → 0 < y → y < n → W ≤ q x+q y+u (x*x+y*y)) ∧
    (∀ x, 0 < x → x < n → W ≤ q x+u (x*x+x*x)) ∧
    (∀ x y, x < n → y < n → x*x+y*y < C) ∧
    (∑ d ∈ Finset.Ico 1 n, (n-d)*q d) + (∑ b ∈ Finset.range C, u b) < numD n τ * W

private abbrev Pt (n : ℕ) := Fin n × Fin n

private def ordered {n : ℕ} (a b : Fin n) : Pt n := if a < b then (a,b) else (b,a)

private def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) : Pt n := ordered (σ p.1) (σ p.2)

private def gap {n : ℕ} (p : Pt n) : ℕ := p.2.val - p.1.val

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

private def rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * rep q a n + a

private theorem rep_geom (q a n : ℕ) : (2^q-1)*rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

private theorem rep_scale (q a n : ℕ) : rep q a n = a * rep q 1 n := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep,rep,ih]; ring

private theorem rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [rep_scale,hdiv]

private theorem rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

private def repeatMask (w q a : ℕ) : ℕ :=
  a * (((1 <<< (q*(w/q+1)))-1)/((1 <<< q)-1))

private def lowBits (w : ℕ) : ℕ := (1 <<< w)-1

private theorem lowBits_eq (w : ℕ) : lowBits w = 2^w-1 := by
  rw [lowBits, Nat.one_shiftLeft]

private theorem repeatMask_bit {w q a i : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) : (repeatMask w q a).testBit i = a.testBit (i%q) := by
  have hr := Nat.mod_add_div w q
  have hb := Nat.mod_lt w hq
  have hbound : i < q*(w/q+1) := by rw [Nat.mul_succ]; omega
  simp only [repeatMask, Nat.one_shiftLeft]
  rw [← rep_eq hq, rep_bit hq ha hbound]

private theorem lowBits_bit (w i : ℕ) : (lowBits w).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa [lowBits_eq] using h

private def digit (x h i : ℕ) : ℕ := (x >>> (h*i)) &&& ((1 <<< h)-1)

private theorem digit_eq (x h i : ℕ) : digit x h i = (x / 2^(h*i)) % 2^h := by
  simp [digit, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

private theorem digit_lt (x h i : ℕ) : digit x h i < 2^h := by
  rw [digit_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem digit_bit (x h i j : ℕ) : (digit x h i).testBit j =
    (decide (j<h) && x.testBit (j+h*i)) := by
  simp [digit_eq, Nat.testBit_div_two_pow]

private theorem digit_and (x y h i : ℕ) : digit (x &&& y) h i = digit x h i &&& digit y h i := by
  simp [digit_eq, Nat.and_div_two_pow, Nat.and_mod_two_pow]

private theorem digit_repeat {h c i : ℕ} (hh : 0 < h) (hi : i<c) :
    digit (repeatMask ((2*h)*c) (2*h) (lowBits h)) (2*h) i = lowBits h := by
  have hw : lowBits h < 2^(2*h) := by
    have H := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show h≤2*h by omega)
    rw [lowBits_eq]
    have hp := Nat.two_pow_pos h
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [digit_bit, lowBits_bit]
  by_cases hj : j < 2*h
  · have hb : j+(2*h)*i < (2*h)*c := by
      have H := Nat.mul_le_mul_left (2*h) (show i+1≤c by omega)
      rw [Nat.mul_succ] at H
      omega
    rw [repeatMask_bit (by omega) hw hb]
    simp [hj, Nat.add_mod, Nat.mod_eq_of_lt hj, lowBits_bit]
  · simp [hj, show ¬ j<h by omega]

private theorem digit_add {x y h c : ℕ}
    (hn : ∀ i<c, digit x h i + digit y h i < 2^h) (i : ℕ) (hi : i<c) :
    digit (x+y) h i = digit x h i + digit y h i := by
  have hd : ∀ j ≤ c, (x+y)/2^(h*j) = x/2^(h*j) + y/2^(h*j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hj' : j<c := by omega
      simp only [Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]
      rw [ih (by omega), Nat.add_div (Nat.two_pow_pos h)]
      have H := hn j hj'
      simp only [digit_eq] at H
      simp [Nat.not_le.mpr H]
  simp only [digit_eq]
  rw [hd i hi.le, Nat.add_mod]
  exact Nat.mod_eq_of_lt (by simpa only [digit_eq] using hn i hi)

private def stepMask (h c : ℕ) : ℕ := repeatMask ((2*h)*c) (2*h) (lowBits h)

private def step (h c x : ℕ) : ℕ :=
  let m := stepMask h c
  (x &&& m) + ((x >>> h) &&& m)

private theorem digit_step_low {h c x i : ℕ} (hh : 0<h) (hi : i<c) :
    digit (x &&& stepMask h c) (2*h) i = digit x h (2*i) := by
  rw [digit_and, stepMask, digit_repeat hh hi]
  simp only [digit_eq, lowBits_eq, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (2*h)*i = h*(2*i) by ring]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : h≤2*h))

private theorem digit_step_high {h c x i : ℕ} (hh : 0<h) (hi : i<c) :
    digit ((x >>> h) &&& stepMask h c) (2*h) i = digit x h (2*i+1) := by
  rw [digit_step_low hh hi]
  simp only [digit_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  rw [show h+h*(2*i) = h*(2*i+1) by ring]

private theorem digit_step {h c x i : ℕ} (hh : 0<h) (hi : i<c)
    (hc : ∀ j<c, digit x h (2*j) + digit x h (2*j+1) < 2^(2*h)) :
    digit (step h c x) (2*h) i = digit x h (2*i) + digit x h (2*i+1) := by
  unfold step
  rw [digit_add _ i hi, digit_step_low hh hi, digit_step_high hh hi]
  intro j hj
  rw [digit_step_high hh hj, digit_step_low hh hj]
  exact hc j hj

private def sumDigits (h c x : ℕ) : ℕ := ∑ j ∈ Finset.range c, digit x h j

private theorem pairSum (f : ℕ → ℕ) (c : ℕ) :
    ∑ j ∈ Finset.range (2*c), f j = ∑ j ∈ Finset.range c, (f (2*j) + f (2*j+1)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [show 2*(c+1) = 2*c+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

private def foldUp (h : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => digit x h 0
  | k+1 => foldUp (2*h) (step h (2^k) x) k

private theorem foldUp_sound (k h x : ℕ) (hh : 0<h)
    (hb : ∀ i<2^k, digit x h i ≤ h) : foldUp h x k = sumDigits h (2^k) x := by
  induction k generalizing h x with
  | zero => simp [foldUp, sumDigits]
  | succ k ih =>
    have stepEq (i : ℕ) (hi : i<2^k) :
        digit (step h (2^k) x) (2*h) i = digit x h (2*i) + digit x h (2*i+1) := by
      apply digit_step hh hi
      intro j hj
      have a := hb (2*j) (by rw [pow_succ]; omega)
      have b := hb (2*j+1) (by rw [pow_succ]; omega)
      have H := Nat.lt_two_pow_self (n := 2*h)
      omega
    have hb' (i : ℕ) (hi : i<2^k) : digit (step h (2^k) x) (2*h) i ≤ 2*h := by
      rw [stepEq i hi]
      have a := hb (2*i) (by rw [pow_succ]; omega)
      have b := hb (2*i+1) (by rw [pow_succ]; omega)
      omega
    rw [foldUp, ih _ _ (by omega) hb']
    unfold sumDigits
    rw [pow_succ', pairSum]
    exact Finset.sum_congr rfl fun i hi => stepEq i (Finset.mem_range.mp hi)

private def pop (k x : ℕ) : ℕ := foldUp 1 x k

private theorem pop_sound (k x : ℕ) :
    pop k x = ((Finset.range (2^k)).filter (fun i => x.testBit i = true)).card := by
  rw [pop, foldUp_sound _ _ _ (by decide) (fun i _ => by have H := digit_lt x 1 i; simp at H; omega)]
  unfold sumDigits
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp only [digit_eq, one_mul, pow_one]
  by_cases H : x.testBit i = true
  · simp [Nat.testBit_eq_decide_div_mod_eq] at H
    simp [H, show x.testBit i = true by simpa [Nat.testBit_eq_decide_div_mod_eq] using H]
  · have hh : x / 2^i % 2 < 2 := Nat.mod_lt _ (by decide)
    have hh' : x / 2^i % 2 ≠ 1 := by
      simpa [Nat.testBit_eq_decide_div_mod_eq] using H
    simp [H, show x / 2^i % 2 = 0 by omega]

private theorem absDiff_gap {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Pt n) :
    gap (act σ p) = (σ p.1).val - (σ p.2).val + ((σ p.2).val - (σ p.1).val) := by
  by_cases h : σ p.1 < σ p.2
  · simp [act,ordered,gap,h,Nat.sub_eq_zero_of_le h.le]
  · simp [act,ordered,gap,h,Nat.sub_eq_zero_of_le (le_of_not_gt h)]

private def exactSq (a b : ℕ × ℕ) : ℕ :=
  let d := a.2-b.2+(b.2-a.2)
  let e := b.1-a.1
  e*e+d*d

private def addRow (a : ℕ × ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | b::bs, m => addRow a bs (m ||| (1 <<< exactSq a b))

private def rowsMask : List (ℕ × ℕ) → ℕ → ℕ
  | [], m => m
  | a::as, m => (addRow a as 0) ||| (rowsMask as m)

private theorem or_color (m c k : ℕ) : (m ||| (1 <<< c)).testBit k = (m.testBit k || decide (c=k)) := by
  rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]

private theorem addRow_bit (a : ℕ × ℕ) (as : List (ℕ × ℕ)) (m k : ℕ)
    (h : (addRow a as m).testBit k = true) :
    m.testBit k = true ∨ ∃ b ∈ as, exactSq a b = k := by
  induction as generalizing m with
  | nil => exact Or.inl h
  | cons b bs ih =>
    rw [addRow] at h
    rcases ih _ h with hs | ⟨c,hc,he⟩
    · rw [or_color, Bool.or_eq_true] at hs
      exact hs.imp id fun hb => ⟨b,List.mem_cons_self,of_decide_eq_true hb⟩
    · exact Or.inr ⟨c,List.mem_cons_of_mem _ hc,he⟩

private theorem rowsMask_bit {n : ℕ} (σ : Equiv.Perm (Fin n)) (as : List (ℕ × ℕ)) (m k : ℕ)
    (matchRow : ∀ a ∈ as, ∃ i : Fin n, a = (i.val,(σ i).val))
    (ordered : as.Pairwise fun a b => a.1 < b.1)
    (h : (rowsMask as m).testBit k = true) :
    m.testBit k = true ∨ k ∈ (allPairs n).image (color σ) := by
  induction as generalizing m with
  | nil => exact Or.inl h
  | cons a as ih =>
    have ho := List.pairwise_cons.mp ordered
    rw [rowsMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with ha | hb
    · rcases addRow_bit a as 0 k ha with hm | ⟨b,hb,he⟩
      · simp at hm
      · have lt := ho.1 b hb
        obtain ⟨i,hi⟩ := matchRow a List.mem_cons_self
        obtain ⟨j,hj⟩ := matchRow b (List.mem_cons_of_mem _ hb)
        subst a; subst b
        have hl : i < j := lt
        right
        refine Finset.mem_image.mpr ⟨(i,j),by simp [allPairs,hl],?_⟩
        rw [← he]
        unfold color
        rw [absDiff_gap]
        simp [exactSq,gap,pow_two]
    · exact ih m (fun b hmem => matchRow b (List.mem_cons_of_mem _ hmem)) ho.2 hb

private theorem witnessPop {n : ℕ} (σ : Equiv.Perm (Fin n)) (as : List (ℕ × ℕ)) (r : ℕ)
    (matchRow : ∀ a ∈ as, ∃ i : Fin n, a = (i.val,(σ i).val))
    (ordered : as.Pairwise fun a b => a.1 < b.1) : pop r (rowsMask as 0) ≤ numD n σ := by
  rw [count_eq,pop_sound]
  apply Finset.card_le_card
  intro k hk
  exact (rowsMask_bit σ as 0 k matchRow ordered ((Finset.mem_filter.mp hk).2)).resolve_left (by simp)

private def sqMask (a : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  a.foldl (fun m (y,w) => if w<t then m ||| (1 <<< (y*y)) else m) 0

private def diagMask (a : List (ℕ × ℕ)) (W t : ℕ) : ℕ :=
  let pref := (List.range (W+1)).map (sqMask a)
  a.foldl (fun m (x,w) => m ||| (pref[t+1-w]! <<< (x*x))) 0

private theorem bit_of_fold (f : α → ℕ) (as : List α) (m k : ℕ) (a : α) (ha : a ∈ as)
    (h : (f a).testBit k = true) :
    ((as.foldl (fun m a => m ||| f a) m)).testBit k = true := by
  have keep (bs : List α) (m : ℕ) (hm : m.testBit k = true) :
      ((bs.foldl (fun m a => m ||| f a) m)).testBit k = true := by
    induction bs generalizing m with
    | nil => exact hm
    | cons b bs ih =>
      simp only [List.foldl_cons]
      apply ih
      simp [Nat.testBit_or,hm]
  induction as generalizing m with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with hEq|hb
    · subst b
      exact keep _ _ (by simp [Nat.testBit_or,h])
    · exact ih _ hb

private theorem sqMask_bit (a : List (ℕ × ℕ)) (t y w : ℕ) (hr : (y,w) ∈ a)
    (h : w < t) : (sqMask a t).testBit (y*y) = true := by
  unfold sqMask
  have he : (fun m (p : ℕ × ℕ) => if p.2<t then m ||| (1 <<< (p.1*p.1)) else m) =
      fun m p => m ||| (if p.2<t then (1 <<< (p.1*p.1)) else 0) := by
    funext m p
    split <;> simp
  rw [he]
  exact bit_of_fold _ a 0 _ (y,w) hr (by simp [h,Nat.shiftLeft_eq,Nat.testBit_two_pow])

private theorem diagMask_bit (a : List (ℕ × ℕ)) (W t x y v w : ℕ)
    (ht : t < W) (ha : (x,v) ∈ a) (hb : (y,w) ∈ a) (h : v+w≤t) :
    (diagMask a W t).testBit (x*x+y*y) = true := by
  unfold diagMask
  let pref := (List.range (W+1)).map (sqMask a)
  change (List.foldl (fun m (p : ℕ × ℕ) => m ||| (pref[t+1-p.2]! <<< (p.1*p.1))) 0 a).testBit (x*x+y*y) = true
  have hi : t+1-v < pref.length := by simpa [pref] using (show t+1-v < W+1 by omega)
  apply bit_of_fold _ a 0 _ (x,v) ha
  have eq : pref[t+1-v]! = sqMask a (t+1-v) := by
    simp [pref,getElem!_pos,hi,show t+1-v < W+1 by omega]
  simp only [Nat.testBit_shiftLeft]
  change (decide (x*x+y*y ≥ x*x) && (pref[t+1-v]!).testBit (x*x+y*y-x*x)) = true
  rw [show x*x+y*y-x*x=y*y by omega,eq, sqMask_bit a _ y w hb (by omega)]
  simp

private def bitVal (m k : ℕ) : ℕ := if m.testBit k then 1 else 0

private theorem pop_as_sum (r m : ℕ) : pop r m = ∑ k ∈ Finset.range (2^r), bitVal m k := by
  rw [pop_sound,Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  cases h : m.testBit i <;> simp [h,bitVal]

private theorem sum_range_fold (W : ℕ) (f : ℕ → ℕ) :
    (List.range W).foldl (fun s t => s+f t) 0 = ∑ t ∈ Finset.range W, f t := by
  induction W with
  | zero => rfl
  | succ W ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]

private theorem colorCap {n r : ℕ} (hc : 2*(n-1)*(n-1) < 2^r) (x y : ℕ) (hx : x<n) (hy : y<n) :
    x*x+y*y < 2^r := by
  have ax : x ≤ n-1 := by omega
  have ay : y ≤ n-1 := by omega
  have xx := Nat.mul_le_mul ax ax
  have yy := Nat.mul_le_mul ay ay
  have hh : 2*(n-1)*(n-1) = (n-1)*(n-1)+(n-1)*(n-1) := by ring
  omega

private def coords (n : ℕ) (ps : List ℕ) : List (ℕ × ℕ) := (List.range n).zip ps

private def gaps (n : ℕ) (qs : List ℕ) : List (ℕ × ℕ) := (List.range' 1 (n-1)).zip qs

private def permFun {n : ℕ} (ps : List ℕ) (hlen : ps.length = n)
    (hrange : ps.all (· < n) = true) (i : Fin n) : Fin n :=
  have hi : i.val < ps.length := hlen.symm ▸ i.isLt
  ⟨ps[i.val], of_decide_eq_true (List.all_eq_true.mp hrange _ (List.getElem_mem hi))⟩

private noncomputable def permData {n : ℕ} (ps : List ℕ) (hlen : ps.length = n)
    (hrange : ps.all (· < n) = true) (hd : ps.Nodup) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (permFun ps hlen hrange) (Finite.injective_iff_bijective.mp fun i j h =>
    Fin.ext (hd.getElem_inj_iff.mp (congrArg Fin.val h)))

private theorem coords_match {n : ℕ} (ps : List ℕ) (hlen : ps.length = n)
    (hrange : ps.all (· < n) = true) (hd : ps.Nodup) :
    ∀ a ∈ coords n ps, ∃ i : Fin n, a = (i.val,(permData ps hlen hrange hd i).val) := by
  intro a ha
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp ha
  have jn : j<n := by simpa [coords,hlen] using hj
  refine ⟨⟨j,jn⟩,?_⟩
  rw [← h]
  simp only [coords,List.getElem_zip,List.getElem_range]
  rfl

private theorem coords_pairwise (n : ℕ) (ps : List ℕ) : (coords n ps).Pairwise fun a b => a.1 < b.1 := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj h
  simpa only [coords,List.getElem_zip,List.getElem_range] using h

private def gapWeight (qs : List ℕ) (d : ℕ) : ℕ := qs[d-1]!

private theorem gapWeight_mem {n d : ℕ} (qs : List ℕ) (hlen : qs.length = n-1)
    (hd : 0<d) (hn : d<n) : (d,gapWeight qs d) ∈ gaps n qs := by
  change (d,gapWeight qs d) ∈ (List.range' 1 (n-1)).zip qs
  have hi : d-1 < ((List.range' 1 (n-1)).zip qs).length := by simp [hlen]; omega
  have he := List.getElem_mem hi
  rw [List.getElem_zip,List.getElem_range'] at he
  simpa [gapWeight,getElem!_pos,show d-1 < qs.length by omega,show 1+(d-1)=d by omega] using he

private def gapBudget (n : ℕ) (qs : List ℕ) : ℕ :=
  (gaps n qs).foldl (fun s (d,v) => s+(n-d)*v) 0

private theorem gapBudget_eq {n : ℕ} (qs : List ℕ) (hlen : qs.length = n-1) :
    gapBudget n qs = ∑ d ∈ Finset.Ico 1 n, (n-d)*gapWeight qs d := by
  let f (d : ℕ) := (n-d)*gapWeight qs d
  have eq : gaps n qs = (List.range (n-1)).map (fun i => (i+1,gapWeight qs (i+1))) := by
    apply List.ext_getElem
    · simp [gaps,hlen]
    · intro i hi hj
      have il : i<qs.length := by simpa [gaps,hlen] using hi
      simp [gaps,List.getElem_zip,List.getElem_range',gapWeight,getElem!_pos,il,Nat.add_comm]
  unfold gapBudget
  rw [eq,List.foldl_map]
  change ((List.range (n-1)).foldl (fun s t => s+f (t+1)) 0) = _
  rw [sum_range_fold]
  refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i hi j hj h
    omega
  · intro d hd
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hd
    exact ⟨d-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intros; rfl

private def fixedMask (a : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  a.foldl (fun m p => m ||| (if p.2 ≤ t then 1 <<< (p.1*p.1+p.1*p.1) else 0)) 0

private def bothMask (a : List (ℕ × ℕ)) (W t : ℕ) : ℕ :=
  diagMask a W t ||| fixedMask a t

private theorem fixedMask_bit (a : List (ℕ × ℕ)) (t x w : ℕ)
    (mem : (x,w) ∈ a) (le : w ≤ t) : (fixedMask a t).testBit (x*x+x*x) = true := by
  unfold fixedMask
  apply bit_of_fold _ a 0 _ (x,w) mem
  simp [le,Nat.shiftLeft_eq,Nat.testBit_two_pow]

private def coupon (a : List (ℕ × ℕ)) (W s : ℕ) : ℕ :=
  ∑ t ∈ Finset.range W, bitVal (bothMask a W t) s

private theorem covers (a : List (ℕ × ℕ)) (W s z : ℕ)
    (bits : ∀ t, z ≤ t → t < W → (bothMask a W t).testBit s = true) :
    W ≤ z + coupon a W s := by
  have lower : (Finset.Ico z W).card ≤ coupon a W s := by
    rw [Finset.card_eq_sum_ones]
    calc
      _ ≤ ∑ t ∈ Finset.Ico z W, bitVal (bothMask a W t) s := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ht
        simp [bitVal,bits t lo hi]
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
  rw [Nat.card_Ico] at lower
  omega

private theorem ordinaryCoupon (a : List (ℕ × ℕ)) (W x y v w : ℕ)
    (hx : (x,v) ∈ a) (hy : (y,w) ∈ a) : W ≤ v+w+coupon a W (x*x+y*y) := by
  apply covers
  intro t lo hi
  simp [bothMask,Nat.testBit_or,diagMask_bit a W t x y v w hi hx hy lo]

private theorem fixedCoupon (a : List (ℕ × ℕ)) (W x v : ℕ)
    (hx : (x,v) ∈ a) : W ≤ v+coupon a W (x*x+x*x) := by
  apply covers
  intro t lo _hi
  simp [bothMask,Nat.testBit_or,fixedMask_bit a t x v hx lo]

private def couponTotal (a : List (ℕ × ℕ)) (W r : ℕ) : ℕ :=
  (List.range W).foldl (fun s t => s + pop r (bothMask a W t)) 0

private theorem couponTotal_eq (a : List (ℕ × ℕ)) (W r : ℕ) :
    couponTotal a W r = ∑ s ∈ Finset.range (2^r), coupon a W s := by
  rw [couponTotal,sum_range_fold]
  unfold coupon
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => pop_as_sum r (bothMask a W t)

private theorem certify {n : ℕ} (ps qs : List ℕ) (W r : ℕ)
    (hp : ps.length = n) (hrange : ps.all (· < n) = true) (hd : ps.Nodup)
    (hq : qs.length = n-1) (hc : 2*(n-1)*(n-1) < 2^r)
    (win : gapBudget n qs + couponTotal (gaps n qs) W r < pop r (rowsMask (coords n ps) 0) * W) :
    PriceWitness n := by
  let τ := permData ps hp hrange hd
  let data := gaps n qs
  have low := witnessPop τ (coords n ps) r (coords_match ps hp hrange hd) (coords_pairwise n ps)
  refine ⟨τ,W,2^r,gapWeight qs,coupon data W,?_,?_,colorCap hc,?_⟩
  · intro x y hx hxn hy hyn
    exact ordinaryCoupon data W x y _ _ (gapWeight_mem qs hq hx hxn) (gapWeight_mem qs hq hy hyn)
  · intro x hx hxn
    exact fixedCoupon data W x _ (gapWeight_mem qs hq hx hxn)
  · rw [← gapBudget_eq qs hq, ← couponTotal_eq]
    exact win.trans_le (Nat.mul_le_mul_right W low)


private def perm5 : List ℕ := [3, 4, 0, 2, 1]
private def price5 : List ℕ := [0, 0, 1, 1]
set_option maxRecDepth 100000 in
private def budget5 : PLift (gapBudget 5 price5 = 3) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons5 : PLift (couponTotal (gaps 5 price5) 1 6 = 3) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances5 : PLift (pop 6 (rowsMask (coords 5 perm5) 0) = 8) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board5 : PriceWitness 5 := by
  apply certify (n := 5) perm5 price5 1 6 rfl rfl (by decide) rfl (by decide)
  rw [budget5.down,coupons5.down,distances5.down]
  decide

private def perm6 : List ℕ := [4, 1, 2, 0, 3, 5]
private def price6 : List ℕ := [0, 0, 0, 1, 1]
set_option maxRecDepth 100000 in
private def budget6 : PLift (gapBudget 6 price6 = 3) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons6 : PLift (couponTotal (gaps 6 price6) 1 6 = 6) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances6 : PLift (pop 6 (rowsMask (coords 6 perm6) 0) = 11) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board6 : PriceWitness 6 := by
  apply certify (n := 6) perm6 price6 1 6 rfl rfl (by decide) rfl (by decide)
  rw [budget6.down,coupons6.down,distances6.down]
  decide

private def perm7 : List ℕ := [6, 5, 4, 1, 2, 0, 3]
private def price7 : List ℕ := [0, 0, 0, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget7 : PLift (gapBudget 7 price7 = 6) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons7 : PLift (couponTotal (gaps 7 price7) 1 7 = 6) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances7 : PLift (pop 7 (rowsMask (coords 7 perm7) 0) = 15) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board7 : PriceWitness 7 := by
  apply certify (n := 7) perm7 price7 1 7 rfl rfl (by decide) rfl (by decide)
  rw [budget7.down,coupons7.down,distances7.down]
  decide

private def perm8 : List ℕ := [5, 3, 4, 7, 2, 1, 0, 6]
private def price8 : List ℕ := [0, 0, 0, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget8 : PLift (gapBudget 8 price8 = 10) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons8 : PLift (couponTotal (gaps 8 price8) 1 7 = 6) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances8 : PLift (pop 7 (rowsMask (coords 8 perm8) 0) = 20) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board8 : PriceWitness 8 := by
  apply certify (n := 8) perm8 price8 1 7 rfl rfl (by decide) rfl (by decide)
  rw [budget8.down,coupons8.down,distances8.down]
  decide

private def perm9 : List ℕ := [7, 6, 0, 5, 8, 3, 4, 1, 2]
private def price9 : List ℕ := [0, 0, 0, 0, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget9 : PLift (gapBudget 9 price9 = 10) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons9 : PLift (couponTotal (gaps 9 price9) 1 8 = 10) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances9 : PLift (pop 8 (rowsMask (coords 9 perm9) 0) = 25) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board9 : PriceWitness 9 := by
  apply certify (n := 9) perm9 price9 1 8 rfl rfl (by decide) rfl (by decide)
  rw [budget9.down,coupons9.down,distances9.down]
  decide

private def perm10 : List ℕ := [0, 9, 2, 8, 5, 6, 7, 3, 1, 4]
private def price10 : List ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget10 : PLift (gapBudget 10 price10 = 10) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons10 : PLift (couponTotal (gaps 10 price10) 1 8 = 15) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances10 : PLift (pop 8 (rowsMask (coords 10 perm10) 0) = 30) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board10 : PriceWitness 10 := by
  apply certify (n := 10) perm10 price10 1 8 rfl rfl (by decide) rfl (by decide)
  rw [budget10.down,coupons10.down,distances10.down]
  decide

private def perm11 : List ℕ := [4, 7, 3, 2, 1, 0, 8, 6, 9, 10, 5]
private def price11 : List ℕ := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget11 : PLift (gapBudget 11 price11 = 15) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons11 : PLift (couponTotal (gaps 11 price11) 1 8 = 15) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances11 : PLift (pop 8 (rowsMask (coords 11 perm11) 0) = 36) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board11 : PriceWitness 11 := by
  apply certify (n := 11) perm11 price11 1 8 rfl rfl (by decide) rfl (by decide)
  rw [budget11.down,coupons11.down,distances11.down]
  decide

private def perm12 : List ℕ := [6, 10, 8, 9, 7, 5, 0, 11, 4, 1, 3, 2]
private def price12 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget12 : PLift (gapBudget 12 price12 = 15) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons12 : PLift (couponTotal (gaps 12 price12) 1 8 = 21) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances12 : PLift (pop 8 (rowsMask (coords 12 perm12) 0) = 43) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board12 : PriceWitness 12 := by
  apply certify (n := 12) perm12 price12 1 8 rfl rfl (by decide) rfl (by decide)
  rw [budget12.down,coupons12.down,distances12.down]
  decide

private def perm13 : List ℕ := [10, 5, 4, 1, 0, 7, 12, 8, 9, 3, 11, 2, 6]
private def price13 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget13 : PLift (gapBudget 13 price13 = 21) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons13 : PLift (couponTotal (gaps 13 price13) 1 9 = 21) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances13 : PLift (pop 9 (rowsMask (coords 13 perm13) 0) = 49) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board13 : PriceWitness 13 := by
  apply certify (n := 13) perm13 price13 1 9 rfl rfl (by decide) rfl (by decide)
  rw [budget13.down,coupons13.down,distances13.down]
  decide

private def perm14 : List ℕ := [5, 6, 9, 12, 13, 10, 0, 11, 8, 4, 7, 1, 3, 2]
private def price14 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget14 : PLift (gapBudget 14 price14 = 21) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons14 : PLift (couponTotal (gaps 14 price14) 1 9 = 27) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances14 : PLift (pop 9 (rowsMask (coords 14 perm14) 0) = 57) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board14 : PriceWitness 14 := by
  apply certify (n := 14) perm14 price14 1 9 rfl rfl (by decide) rfl (by decide)
  rw [budget14.down,coupons14.down,distances14.down]
  decide

private def perm15 : List ℕ := [5, 9, 10, 8, 12, 13, 14, 0, 2, 7, 6, 1, 4, 11, 3]
private def price15 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget15 : PLift (gapBudget 15 price15 = 21) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons15 : PLift (couponTotal (gaps 15 price15) 1 9 = 34) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances15 : PLift (pop 9 (rowsMask (coords 15 perm15) 0) = 65) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board15 : PriceWitness 15 := by
  apply certify (n := 15) perm15 price15 1 9 rfl rfl (by decide) rfl (by decide)
  rw [budget15.down,coupons15.down,distances15.down]
  decide

private def perm16 : List ℕ := [9, 1, 2, 6, 5, 8, 11, 7, 13, 12, 14, 0, 15, 4, 3, 10]
private def price16 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget16 : PLift (gapBudget 16 price16 = 28) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons16 : PLift (couponTotal (gaps 16 price16) 1 9 = 34) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances16 : PLift (pop 9 (rowsMask (coords 16 perm16) 0) = 72) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board16 : PriceWitness 16 := by
  apply certify (n := 16) perm16 price16 1 9 rfl rfl (by decide) rfl (by decide)
  rw [budget16.down,coupons16.down,distances16.down]
  decide

private def perm17 : List ℕ := [2, 3, 5, 11, 1, 10, 8, 7, 12, 15, 9, 16, 14, 13, 6, 0, 4]
private def price17 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget17 : PLift (gapBudget 17 price17 = 36) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons17 : PLift (couponTotal (gaps 17 price17) 1 10 = 34) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances17 : PLift (pop 10 (rowsMask (coords 17 perm17) 0) = 83) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board17 : PriceWitness 17 := by
  apply certify (n := 17) perm17 price17 1 10 rfl rfl (by decide) rfl (by decide)
  rw [budget17.down,coupons17.down,distances17.down]
  decide

private def perm18 : List ℕ := [14, 16, 9, 12, 3, 13, 8, 7, 4, 5, 2, 1, 0, 11, 6, 15, 10, 17]
private def price18 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget18 : PLift (gapBudget 18 price18 = 36) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons18 : PLift (couponTotal (gaps 18 price18) 1 10 = 42) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances18 : PLift (pop 10 (rowsMask (coords 18 perm18) 0) = 93) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board18 : PriceWitness 18 := by
  apply certify (n := 18) perm18 price18 1 10 rfl rfl (by decide) rfl (by decide)
  rw [budget18.down,coupons18.down,distances18.down]
  decide

private def perm19 : List ℕ := [13, 5, 10, 6, 11, 14, 4, 2, 8, 17, 3, 9, 7, 1, 18, 12, 16, 15, 0]
private def price19 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget19 : PLift (gapBudget 19 price19 = 45) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons19 : PLift (couponTotal (gaps 19 price19) 1 10 = 42) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances19 : PLift (pop 10 (rowsMask (coords 19 perm19) 0) = 99) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board19 : PriceWitness 19 := by
  apply certify (n := 19) perm19 price19 1 10 rfl rfl (by decide) rfl (by decide)
  rw [budget19.down,coupons19.down,distances19.down]
  decide

private def perm20 : List ℕ := [9, 2, 8, 3, 13, 6, 7, 4, 12, 0, 19, 18, 16, 15, 17, 11, 5, 10, 14, 1]
private def price20 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget20 : PLift (gapBudget 20 price20 = 45) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons20 : PLift (couponTotal (gaps 20 price20) 1 10 = 52) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances20 : PLift (pop 10 (rowsMask (coords 20 perm20) 0) = 109) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board20 : PriceWitness 20 := by
  apply certify (n := 20) perm20 price20 1 10 rfl rfl (by decide) rfl (by decide)
  rw [budget20.down,coupons20.down,distances20.down]
  decide

private def perm21 : List ℕ := [6, 20, 4, 19, 16, 17, 9, 14, 0, 1, 5, 3, 12, 18, 15, 10, 8, 11, 2, 13, 7]
private def price21 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget21 : PLift (gapBudget 21 price21 = 55) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons21 : PLift (couponTotal (gaps 21 price21) 1 10 = 52) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances21 : PLift (pop 10 (rowsMask (coords 21 perm21) 0) = 119) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board21 : PriceWitness 21 := by
  apply certify (n := 21) perm21 price21 1 10 rfl rfl (by decide) rfl (by decide)
  rw [budget21.down,coupons21.down,distances21.down]
  decide

private def perm22 : List ℕ := [12, 9, 7, 8, 11, 2, 0, 4, 10, 3, 15, 14, 16, 6, 20, 5, 21, 1, 17, 13, 18, 19]
private def price22 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget22 : PLift (gapBudget 22 price22 = 55) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons22 : PLift (couponTotal (gaps 22 price22) 1 10 = 61) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances22 : PLift (pop 10 (rowsMask (coords 22 perm22) 0) = 132) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board22 : PriceWitness 22 := by
  apply certify (n := 22) perm22 price22 1 10 rfl rfl (by decide) rfl (by decide)
  rw [budget22.down,coupons22.down,distances22.down]
  decide

private def perm23 : List ℕ := [11, 16, 12, 19, 9, 17, 21, 10, 6, 5, 13, 15, 0, 18, 22, 2, 1, 7, 8, 14, 3, 20, 4]
private def price23 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget23 : PLift (gapBudget 23 price23 = 55) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons23 : PLift (couponTotal (gaps 23 price23) 1 10 = 72) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances23 : PLift (pop 10 (rowsMask (coords 23 perm23) 0) = 142) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board23 : PriceWitness 23 := by
  apply certify (n := 23) perm23 price23 1 10 rfl rfl (by decide) rfl (by decide)
  rw [budget23.down,coupons23.down,distances23.down]
  decide

private def perm24 : List ℕ := [16, 13, 12, 17, 11, 15, 20, 5, 9, 22, 10, 3, 14, 18, 21, 7, 1, 4, 23, 0, 2, 19, 8, 6]
private def price24 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget24 : PLift (gapBudget 24 price24 = 55) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons24 : PLift (couponTotal (gaps 24 price24) 1 11 = 83) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances24 : PLift (pop 11 (rowsMask (coords 24 perm24) 0) = 155) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board24 : PriceWitness 24 := by
  apply certify (n := 24) perm24 price24 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget24.down,coupons24.down,distances24.down]
  decide

private def perm25 : List ℕ := [9, 3, 7, 8, 19, 12, 4, 2, 6, 22, 15, 5, 21, 10, 0, 24, 1, 14, 17, 16, 23, 18, 20, 11, 13]
private def price25 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget25 : PLift (gapBudget 25 price25 = 55) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons25 : PLift (couponTotal (gaps 25 price25) 1 11 = 94) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances25 : PLift (pop 11 (rowsMask (coords 25 perm25) 0) = 166) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board25 : PriceWitness 25 := by
  apply certify (n := 25) perm25 price25 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget25.down,coupons25.down,distances25.down]
  decide

private def perm26 : List ℕ := [10, 14, 8, 23, 2, 12, 3, 5, 13, 9, 25, 0, 6, 11, 24, 16, 7, 1, 20, 15, 18, 21, 22, 17, 19, 4]
private def price26 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget26 : PLift (gapBudget 26 price26 = 55) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons26 : PLift (couponTotal (gaps 26 price26) 1 11 = 108) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances26 : PLift (pop 11 (rowsMask (coords 26 perm26) 0) = 178) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board26 : PriceWitness 26 := by
  apply certify (n := 26) perm26 price26 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget26.down,coupons26.down,distances26.down]
  decide

private def perm27 : List ℕ := [7, 10, 25, 20, 16, 15, 22, 11, 17, 19, 21, 23, 14, 18, 6, 1, 5, 12, 13, 24, 8, 4, 9, 2, 3, 0, 26]
private def price27 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget27 : PLift (gapBudget 27 price27 = 66) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons27 : PLift (couponTotal (gaps 27 price27) 1 11 = 108) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances27 : PLift (pop 11 (rowsMask (coords 27 perm27) 0) = 193) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board27 : PriceWitness 27 := by
  apply certify (n := 27) perm27 price27 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget27.down,coupons27.down,distances27.down]
  decide

private def perm28 : List ℕ := [19, 21, 1, 6, 7, 0, 25, 9, 14, 18, 12, 8, 17, 24, 10, 2, 15, 26, 5, 4, 13, 11, 27, 3, 22, 16, 23, 20]
private def price28 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget28 : PLift (gapBudget 28 price28 = 78) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons28 : PLift (couponTotal (gaps 28 price28) 1 11 = 108) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances28 : PLift (pop 11 (rowsMask (coords 28 perm28) 0) = 206) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board28 : PriceWitness 28 := by
  apply certify (n := 28) perm28 price28 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget28.down,coupons28.down,distances28.down]
  decide

private def perm29 : List ℕ := [24, 11, 17, 2, 1, 4, 9, 3, 21, 23, 16, 7, 8, 19, 15, 12, 5, 10, 22, 28, 25, 20, 6, 14, 27, 18, 26, 0, 13]
private def price29 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget29 : PLift (gapBudget 29 price29 = 78) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons29 : PLift (couponTotal (gaps 29 price29) 1 11 = 122) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances29 : PLift (pop 11 (rowsMask (coords 29 perm29) 0) = 220) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board29 : PriceWitness 29 := by
  apply certify (n := 29) perm29 price29 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget29.down,coupons29.down,distances29.down]
  decide

private def perm30 : List ℕ := [13, 23, 26, 10, 15, 22, 11, 21, 6, 24, 3, 19, 12, 29, 0, 16, 18, 8, 7, 5, 9, 28, 14, 1, 2, 4, 17, 25, 27, 20]
private def price30 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget30 : PLift (gapBudget 30 price30 = 78) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons30 : PLift (couponTotal (gaps 30 price30) 1 11 = 135) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances30 : PLift (pop 11 (rowsMask (coords 30 perm30) 0) = 234) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board30 : PriceWitness 30 := by
  apply certify (n := 30) perm30 price30 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget30.down,coupons30.down,distances30.down]
  decide

private def perm31 : List ℕ := [22, 12, 17, 13, 4, 14, 3, 7, 0, 6, 21, 10, 27, 11, 2, 9, 16, 8, 1, 20, 19, 15, 29, 23, 5, 26, 18, 30, 28, 24, 25]
private def price31 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget31 : PLift (gapBudget 31 price31 = 91) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons31 : PLift (couponTotal (gaps 31 price31) 1 11 = 135) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances31 : PLift (pop 11 (rowsMask (coords 31 perm31) 0) = 250) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board31 : PriceWitness 31 := by
  apply certify (n := 31) perm31 price31 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget31.down,coupons31.down,distances31.down]
  decide

private def perm32 : List ℕ := [31, 28, 2, 9, 3, 7, 0, 14, 1, 5, 29, 27, 23, 20, 22, 24, 17, 19, 13, 12, 8, 15, 10, 26, 25, 16, 21, 6, 11, 4, 18, 30]
private def price32 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget32 : PLift (gapBudget 32 price32 = 91) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons32 : PLift (couponTotal (gaps 32 price32) 1 11 = 151) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances32 : PLift (pop 11 (rowsMask (coords 32 perm32) 0) = 267) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board32 : PriceWitness 32 := by
  apply certify (n := 32) perm32 price32 1 11 rfl rfl (by decide) rfl (by decide)
  rw [budget32.down,coupons32.down,distances32.down]
  decide

private def perm33 : List ℕ := [21, 14, 24, 8, 26, 32, 17, 19, 20, 22, 18, 7, 16, 29, 4, 15, 25, 10, 12, 11, 30, 9, 27, 31, 23, 0, 3, 28, 2, 1, 6, 13, 5]
private def price33 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget33 : PLift (gapBudget 33 price33 = 91) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons33 : PLift (couponTotal (gaps 33 price33) 1 12 = 165) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances33 : PLift (pop 12 (rowsMask (coords 33 perm33) 0) = 280) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board33 : PriceWitness 33 := by
  apply certify (n := 33) perm33 price33 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget33.down,coupons33.down,distances33.down]
  decide

private def perm34 : List ℕ := [14, 22, 1, 23, 5, 29, 4, 30, 0, 2, 11, 10, 33, 26, 28, 27, 17, 12, 31, 32, 13, 25, 9, 7, 19, 24, 15, 16, 21, 18, 3, 8, 6, 20]
private def price34 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget34 : PLift (gapBudget 34 price34 = 105) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons34 : PLift (couponTotal (gaps 34 price34) 1 12 = 165) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances34 : PLift (pop 12 (rowsMask (coords 34 perm34) 0) = 294) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board34 : PriceWitness 34 := by
  apply certify (n := 34) perm34 price34 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget34.down,coupons34.down,distances34.down]
  decide

private def perm35 : List ℕ := [32, 2, 4, 33, 10, 34, 31, 20, 9, 3, 5, 22, 7, 28, 30, 16, 0, 19, 11, 8, 13, 18, 15, 6, 1, 12, 21, 26, 24, 25, 23, 29, 27, 14, 17]
private def price35 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget35 : PLift (gapBudget 35 price35 = 105) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons35 : PLift (couponTotal (gaps 35 price35) 1 12 = 183) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances35 : PLift (pop 12 (rowsMask (coords 35 perm35) 0) = 312) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board35 : PriceWitness 35 := by
  apply certify (n := 35) perm35 price35 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget35.down,coupons35.down,distances35.down]
  decide

private def perm36 : List ℕ := [14, 23, 6, 5, 34, 4, 9, 17, 2, 10, 22, 21, 24, 11, 13, 12, 20, 3, 30, 8, 28, 25, 1, 35, 33, 29, 19, 32, 7, 27, 18, 31, 0, 15, 26, 16]
private def price36 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget36 : PLift (gapBudget 36 price36 = 120) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons36 : PLift (couponTotal (gaps 36 price36) 1 12 = 183) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances36 : PLift (pop 12 (rowsMask (coords 36 perm36) 0) = 327) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board36 : PriceWitness 36 := by
  apply certify (n := 36) perm36 price36 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget36.down,coupons36.down,distances36.down]
  decide

private def perm37 : List ℕ := [10, 24, 7, 25, 12, 36, 5, 18, 28, 20, 22, 11, 32, 19, 9, 31, 27, 35, 23, 33, 3, 16, 17, 4, 1, 13, 6, 14, 26, 34, 15, 29, 21, 0, 30, 8, 2]
private def price37 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget37 : PLift (gapBudget 37 price37 = 120) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons37 : PLift (couponTotal (gaps 37 price37) 1 12 = 200) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances37 : PLift (pop 12 (rowsMask (coords 37 perm37) 0) = 344) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board37 : PriceWitness 37 := by
  apply certify (n := 37) perm37 price37 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget37.down,coupons37.down,distances37.down]
  decide

private def perm38 : List ℕ := [16, 7, 12, 18, 17, 6, 35, 20, 8, 3, 4, 14, 9, 5, 31, 1, 11, 21, 22, 2, 36, 25, 28, 33, 34, 10, 27, 26, 19, 15, 13, 32, 0, 29, 37, 30, 23, 24]
private def price38 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget38 : PLift (gapBudget 38 price38 = 120) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons38 : PLift (couponTotal (gaps 38 price38) 1 12 = 218) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances38 : PLift (pop 12 (rowsMask (coords 38 perm38) 0) = 362) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board38 : PriceWitness 38 := by
  apply certify (n := 38) perm38 price38 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget38.down,coupons38.down,distances38.down]
  decide

private def perm39 : List ℕ := [38, 28, 12, 9, 1, 4, 11, 32, 5, 8, 3, 30, 29, 10, 34, 14, 17, 13, 21, 15, 26, 6, 19, 36, 25, 22, 35, 31, 27, 7, 0, 18, 33, 20, 16, 24, 23, 37, 2]
private def price39 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget39 : PLift (gapBudget 39 price39 = 136) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons39 : PLift (couponTotal (gaps 39 price39) 1 12 = 218) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances39 : PLift (pop 12 (rowsMask (coords 39 perm39) 0) = 382) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board39 : PriceWitness 39 := by
  apply certify (n := 39) perm39 price39 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget39.down,coupons39.down,distances39.down]
  decide

private def perm40 : List ℕ := [39, 5, 33, 35, 34, 26, 38, 19, 24, 13, 30, 17, 36, 3, 20, 31, 23, 18, 27, 32, 1, 21, 4, 2, 14, 37, 12, 0, 28, 10, 8, 11, 25, 9, 22, 7, 29, 6, 15, 16]
private def price40 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget40 : PLift (gapBudget 40 price40 = 136) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons40 : PLift (couponTotal (gaps 40 price40) 1 12 = 234) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances40 : PLift (pop 12 (rowsMask (coords 40 perm40) 0) = 403) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board40 : PriceWitness 40 := by
  apply certify (n := 40) perm40 price40 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget40.down,coupons40.down,distances40.down]
  decide

private def perm41 : List ℕ := [35, 27, 33, 25, 24, 13, 14, 16, 29, 19, 21, 32, 38, 22, 36, 3, 10, 18, 26, 17, 34, 23, 20, 1, 5, 39, 12, 8, 11, 9, 2, 4, 6, 30, 31, 15, 28, 7, 0, 40, 37]
private def price41 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget41 : PLift (gapBudget 41 price41 = 153) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons41 : PLift (couponTotal (gaps 41 price41) 1 12 = 234) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances41 : PLift (pop 12 (rowsMask (coords 41 perm41) 0) = 417) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board41 : PriceWitness 41 := by
  apply certify (n := 41) perm41 price41 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget41.down,coupons41.down,distances41.down]
  decide

private def perm42 : List ℕ := [34, 16, 28, 31, 0, 33, 15, 40, 39, 35, 13, 29, 23, 32, 37, 21, 10, 26, 20, 22, 36, 38, 25, 41, 6, 4, 12, 7, 5, 11, 18, 9, 30, 1, 14, 19, 2, 3, 8, 27, 24, 17]
private def price42 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget42 : PLift (gapBudget 42 price42 = 153) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons42 : PLift (couponTotal (gaps 42 price42) 1 12 = 254) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances42 : PLift (pop 12 (rowsMask (coords 42 perm42) 0) = 435) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board42 : PriceWitness 42 := by
  apply certify (n := 42) perm42 price42 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget42.down,coupons42.down,distances42.down]
  decide

private def perm43 : List ℕ := [5, 21, 19, 28, 22, 6, 14, 3, 25, 12, 7, 1, 10, 23, 31, 24, 18, 9, 20, 8, 42, 40, 26, 13, 17, 37, 39, 11, 15, 0, 32, 29, 27, 41, 36, 35, 16, 33, 2, 34, 38, 30, 4]
private def price43 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget43 : PLift (gapBudget 43 price43 = 171) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons43 : PLift (couponTotal (gaps 43 price43) 1 12 = 254) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances43 : PLift (pop 12 (rowsMask (coords 43 perm43) 0) = 459) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board43 : PriceWitness 43 := by
  apply certify (n := 43) perm43 price43 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget43.down,coupons43.down,distances43.down]
  decide

private def perm44 : List ℕ := [8, 12, 4, 0, 14, 11, 28, 19, 13, 5, 17, 23, 38, 20, 2, 33, 43, 6, 1, 41, 25, 15, 3, 29, 21, 16, 18, 27, 36, 42, 35, 31, 26, 24, 32, 40, 37, 7, 10, 9, 34, 39, 22, 30]
private def price44 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget44 : PLift (gapBudget 44 price44 = 171) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons44 : PLift (couponTotal (gaps 44 price44) 1 12 = 275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances44 : PLift (pop 12 (rowsMask (coords 44 perm44) 0) = 480) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board44 : PriceWitness 44 := by
  apply certify (n := 44) perm44 price44 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget44.down,coupons44.down,distances44.down]
  decide

private def perm45 : List ℕ := [1, 24, 2, 20, 16, 3, 30, 7, 13, 42, 36, 11, 44, 5, 21, 22, 28, 39, 27, 34, 12, 26, 19, 15, 35, 37, 40, 33, 38, 31, 29, 41, 23, 17, 43, 25, 32, 10, 14, 9, 0, 18, 6, 4, 8]
private def price45 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget45 : PLift (gapBudget 45 price45 = 171) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons45 : PLift (couponTotal (gaps 45 price45) 1 12 = 296) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances45 : PLift (pop 12 (rowsMask (coords 45 perm45) 0) = 495) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board45 : PriceWitness 45 := by
  apply certify (n := 45) perm45 price45 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget45.down,coupons45.down,distances45.down]
  decide

private def perm46 : List ℕ := [16, 26, 15, 32, 28, 45, 21, 25, 7, 35, 42, 39, 38, 33, 1, 18, 12, 41, 44, 27, 37, 43, 36, 20, 30, 9, 11, 31, 10, 24, 23, 2, 14, 6, 8, 40, 13, 0, 5, 19, 4, 17, 22, 29, 34, 3]
private def price46 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget46 : PLift (gapBudget 46 price46 = 190) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons46 : PLift (couponTotal (gaps 46 price46) 1 12 = 296) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances46 : PLift (pop 12 (rowsMask (coords 46 perm46) 0) = 521) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board46 : PriceWitness 46 := by
  apply certify (n := 46) perm46 price46 1 12 rfl rfl (by decide) rfl (by decide)
  rw [budget46.down,coupons46.down,distances46.down]
  decide

private def perm47 : List ℕ := [18, 30, 19, 42, 25, 12, 39, 28, 26, 1, 34, 15, 41, 32, 33, 7, 10, 8, 43, 40, 36, 46, 27, 9, 13, 22, 23, 3, 24, 17, 14, 44, 45, 2, 11, 4, 21, 29, 0, 6, 35, 20, 31, 5, 38, 16, 37]
private def price47 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget47 : PLift (gapBudget 47 price47 = 190) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons47 : PLift (couponTotal (gaps 47 price47) 1 13 = 317) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances47 : PLift (pop 13 (rowsMask (coords 47 perm47) 0) = 544) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board47 : PriceWitness 47 := by
  apply certify (n := 47) perm47 price47 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget47.down,coupons47.down,distances47.down]
  decide

private def perm48 : List ℕ := [44, 8, 36, 33, 32, 42, 28, 21, 4, 16, 35, 30, 17, 46, 24, 31, 20, 43, 41, 0, 13, 26, 25, 9, 39, 27, 45, 12, 47, 3, 38, 34, 6, 40, 18, 29, 10, 23, 15, 2, 14, 7, 11, 1, 5, 19, 22, 37]
private def price48 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget48 : PLift (gapBudget 48 price48 = 210) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons48 : PLift (couponTotal (gaps 48 price48) 1 13 = 317) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances48 : PLift (pop 13 (rowsMask (coords 48 perm48) 0) = 565) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board48 : PriceWitness 48 := by
  apply certify (n := 48) perm48 price48 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget48.down,coupons48.down,distances48.down]
  decide

private def perm49 : List ℕ := [17, 12, 25, 8, 14, 29, 5, 22, 7, 9, 10, 30, 47, 15, 11, 27, 2, 1, 26, 28, 18, 13, 37, 6, 20, 44, 3, 16, 40, 38, 41, 34, 35, 48, 19, 4, 36, 39, 46, 23, 0, 21, 33, 42, 45, 43, 31, 24, 32]
private def price49 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget49 : PLift (gapBudget 49 price49 = 210) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons49 : PLift (couponTotal (gaps 49 price49) 1 13 = 339) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances49 : PLift (pop 13 (rowsMask (coords 49 perm49) 0) = 591) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board49 : PriceWitness 49 := by
  apply certify (n := 49) perm49 price49 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget49.down,coupons49.down,distances49.down]
  decide

private def perm50 : List ℕ := [18, 40, 17, 34, 41, 21, 36, 43, 46, 23, 35, 30, 44, 39, 27, 24, 47, 49, 42, 6, 32, 37, 5, 38, 11, 20, 9, 28, 26, 2, 22, 48, 16, 8, 29, 19, 33, 4, 25, 15, 31, 14, 45, 10, 0, 12, 13, 3, 1, 7]
private def price50 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget50 : PLift (gapBudget 50 price50 = 231) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons50 : PLift (couponTotal (gaps 50 price50) 1 13 = 339) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances50 : PLift (pop 13 (rowsMask (coords 50 perm50) 0) = 608) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board50 : PriceWitness 50 := by
  apply certify (n := 50) perm50 price50 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget50.down,coupons50.down,distances50.down]
  decide

private def perm51 : List ℕ := [17, 20, 10, 12, 11, 14, 15, 16, 7, 3, 25, 4, 29, 5, 26, 21, 32, 24, 23, 46, 38, 6, 27, 39, 31, 1, 9, 18, 41, 35, 47, 28, 44, 8, 43, 40, 34, 49, 22, 2, 50, 48, 33, 37, 13, 30, 36, 0, 45, 42, 19]
private def price51 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget51 : PLift (gapBudget 51 price51 = 231) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons51 : PLift (couponTotal (gaps 51 price51) 1 13 = 361) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances51 : PLift (pop 13 (rowsMask (coords 51 perm51) 0) = 638) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board51 : PriceWitness 51 := by
  apply certify (n := 51) perm51 price51 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget51.down,coupons51.down,distances51.down]
  decide

private def perm52 : List ℕ := [3, 14, 35, 28, 32, 50, 1, 13, 15, 51, 25, 17, 37, 48, 44, 36, 39, 20, 33, 29, 47, 24, 42, 43, 22, 34, 23, 41, 31, 18, 2, 38, 8, 49, 19, 6, 26, 12, 7, 46, 5, 45, 9, 16, 30, 40, 21, 4, 10, 27, 11, 0]
private def price52 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget52 : PLift (gapBudget 52 price52 = 231) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons52 : PLift (couponTotal (gaps 52 price52) 1 13 = 387) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances52 : PLift (pop 13 (rowsMask (coords 52 perm52) 0) = 655) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board52 : PriceWitness 52 := by
  apply certify (n := 52) perm52 price52 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget52.down,coupons52.down,distances52.down]
  decide

private def perm53 : List ℕ := [3, 11, 18, 50, 17, 5, 14, 28, 47, 10, 22, 30, 6, 4, 52, 41, 46, 1, 15, 12, 36, 48, 45, 26, 51, 24, 19, 23, 34, 16, 7, 2, 35, 0, 39, 21, 20, 44, 8, 9, 31, 37, 42, 32, 49, 38, 40, 29, 33, 25, 43, 27, 13]
private def price53 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget53 : PLift (gapBudget 53 price53 = 253) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons53 : PLift (couponTotal (gaps 53 price53) 1 13 = 387) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances53 : PLift (pop 13 (rowsMask (coords 53 perm53) 0) = 683) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board53 : PriceWitness 53 := by
  apply certify (n := 53) perm53 price53 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget53.down,coupons53.down,distances53.down]
  decide

private def perm54 : List ℕ := [16, 4, 33, 10, 11, 22, 14, 20, 27, 15, 21, 18, 6, 3, 34, 40, 1, 24, 17, 5, 43, 9, 35, 0, 8, 45, 39, 28, 47, 52, 36, 29, 13, 2, 42, 26, 7, 53, 50, 46, 30, 37, 41, 25, 51, 38, 12, 32, 48, 31, 49, 23, 19, 44]
private def price54 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget54 : PLift (gapBudget 54 price54 = 253) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons54 : PLift (couponTotal (gaps 54 price54) 1 13 = 409) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances54 : PLift (pop 13 (rowsMask (coords 54 perm54) 0) = 700) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board54 : PriceWitness 54 := by
  apply certify (n := 54) perm54 price54 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget54.down,coupons54.down,distances54.down]
  decide

private def perm55 : List ℕ := [46, 38, 11, 12, 54, 29, 32, 14, 0, 49, 30, 2, 15, 13, 8, 31, 5, 9, 1, 33, 23, 27, 18, 34, 20, 42, 24, 19, 21, 16, 4, 51, 45, 25, 44, 17, 53, 47, 40, 35, 22, 6, 26, 3, 10, 37, 52, 41, 39, 7, 28, 36, 43, 50, 48]
private def price55 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget55 : PLift (gapBudget 55 price55 = 276) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons55 : PLift (couponTotal (gaps 55 price55) 1 13 = 409) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances55 : PLift (pop 13 (rowsMask (coords 55 perm55) 0) = 726) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board55 : PriceWitness 55 := by
  apply certify (n := 55) perm55 price55 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget55.down,coupons55.down,distances55.down]
  decide

private def perm56 : List ℕ := [34, 15, 24, 28, 17, 19, 55, 6, 25, 10, 23, 26, 5, 12, 9, 27, 16, 22, 2, 33, 21, 41, 32, 30, 14, 47, 46, 37, 44, 11, 7, 29, 42, 39, 4, 3, 31, 36, 45, 40, 20, 35, 49, 8, 18, 51, 52, 48, 43, 38, 1, 13, 0, 53, 54, 50]
private def price56 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget56 : PLift (gapBudget 56 price56 = 276) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons56 : PLift (couponTotal (gaps 56 price56) 1 13 = 434) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances56 : PLift (pop 13 (rowsMask (coords 56 perm56) 0) = 747) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board56 : PriceWitness 56 := by
  apply certify (n := 56) perm56 price56 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget56.down,coupons56.down,distances56.down]
  decide

private def perm57 : List ℕ := [21, 12, 29, 6, 9, 14, 8, 5, 22, 26, 2, 19, 30, 3, 7, 50, 13, 27, 18, 48, 45, 37, 23, 54, 4, 32, 0, 51, 40, 36, 16, 11, 34, 25, 41, 44, 17, 47, 49, 15, 39, 1, 10, 28, 24, 52, 33, 56, 31, 55, 42, 43, 46, 53, 38, 35, 20]
private def price57 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget57 : PLift (gapBudget 57 price57 = 276) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons57 : PLift (couponTotal (gaps 57 price57) 1 13 = 460) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances57 : PLift (pop 13 (rowsMask (coords 57 perm57) 0) = 776) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board57 : PriceWitness 57 := by
  apply certify (n := 57) perm57 price57 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget57.down,coupons57.down,distances57.down]
  decide

private def perm58 : List ℕ := [8, 5, 19, 4, 0, 13, 21, 2, 9, 1, 20, 28, 43, 7, 22, 44, 10, 24, 15, 32, 40, 38, 33, 54, 47, 52, 42, 48, 57, 18, 35, 26, 45, 50, 41, 6, 39, 51, 53, 37, 55, 3, 27, 23, 36, 31, 34, 16, 46, 56, 11, 29, 30, 49, 17, 12, 14, 25]
private def price58 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget58 : PLift (gapBudget 58 price58 = 300) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons58 : PLift (couponTotal (gaps 58 price58) 1 13 = 460) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances58 : PLift (pop 13 (rowsMask (coords 58 perm58) 0) = 804) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board58 : PriceWitness 58 := by
  apply certify (n := 58) perm58 price58 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget58.down,coupons58.down,distances58.down]
  decide

private def perm59 : List ℕ := [13, 21, 3, 16, 23, 31, 2, 38, 1, 18, 10, 20, 5, 15, 11, 54, 35, 46, 9, 52, 53, 39, 36, 48, 0, 22, 47, 45, 24, 28, 40, 25, 41, 6, 19, 17, 34, 42, 27, 26, 58, 14, 7, 56, 44, 32, 51, 50, 33, 57, 49, 29, 30, 37, 55, 43, 4, 8, 12]
private def price59 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget59 : PLift (gapBudget 59 price59 = 300) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons59 : PLift (couponTotal (gaps 59 price59) 1 13 = 484) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances59 : PLift (pop 13 (rowsMask (coords 59 perm59) 0) = 829) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board59 : PriceWitness 59 := by
  apply certify (n := 59) perm59 price59 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget59.down,coupons59.down,distances59.down]
  decide

private def perm60 : List ℕ := [0, 28, 50, 30, 36, 47, 51, 46, 24, 43, 27, 49, 59, 55, 48, 26, 13, 44, 35, 57, 5, 42, 34, 29, 56, 2, 3, 20, 1, 10, 54, 31, 6, 18, 41, 21, 45, 16, 4, 53, 37, 25, 38, 19, 58, 17, 52, 8, 7, 9, 12, 11, 32, 23, 22, 33, 40, 39, 14, 15]
private def price60 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget60 : PLift (gapBudget 60 price60 = 325) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons60 : PLift (couponTotal (gaps 60 price60) 1 13 = 484) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances60 : PLift (pop 13 (rowsMask (coords 60 perm60) 0) = 859) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board60 : PriceWitness 60 := by
  apply certify (n := 60) perm60 price60 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget60.down,coupons60.down,distances60.down]
  decide

private def perm61 : List ℕ := [34, 10, 20, 44, 56, 11, 33, 30, 1, 22, 32, 9, 12, 2, 15, 54, 19, 4, 6, 7, 43, 29, 35, 5, 36, 17, 45, 16, 0, 24, 31, 13, 21, 49, 41, 27, 28, 37, 18, 42, 53, 47, 8, 46, 58, 38, 60, 39, 51, 14, 23, 52, 59, 48, 55, 50, 57, 3, 26, 25, 40]
private def price61 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget61 : PLift (gapBudget 61 price61 = 325) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons61 : PLift (couponTotal (gaps 61 price61) 1 13 = 512) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances61 : PLift (pop 13 (rowsMask (coords 61 perm61) 0) = 887) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board61 : PriceWitness 61 := by
  apply certify (n := 61) perm61 price61 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget61.down,coupons61.down,distances61.down]
  decide

private def perm62 : List ℕ := [24, 3, 10, 8, 11, 12, 2, 58, 60, 37, 52, 17, 49, 29, 6, 46, 41, 61, 19, 26, 0, 1, 15, 13, 34, 44, 5, 16, 36, 18, 4, 14, 48, 28, 21, 30, 43, 54, 35, 59, 56, 9, 51, 57, 39, 23, 53, 22, 50, 55, 33, 32, 27, 31, 40, 7, 45, 47, 20, 42, 38, 25]
private def price62 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget62 : PLift (gapBudget 62 price62 = 351) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons62 : PLift (couponTotal (gaps 62 price62) 1 13 = 512) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances62 : PLift (pop 13 (rowsMask (coords 62 perm62) 0) = 910) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board62 : PriceWitness 62 := by
  apply certify (n := 62) perm62 price62 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget62.down,coupons62.down,distances62.down]
  decide

private def perm63 : List ℕ := [40, 54, 61, 46, 42, 51, 56, 23, 45, 41, 52, 55, 38, 16, 59, 20, 26, 35, 53, 13, 62, 47, 30, 12, 60, 24, 49, 34, 4, 33, 8, 1, 58, 7, 17, 15, 27, 28, 14, 11, 48, 25, 0, 22, 36, 3, 18, 43, 2, 19, 6, 5, 57, 29, 31, 10, 39, 32, 37, 21, 50, 44, 9]
private def price63 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget63 : PLift (gapBudget 63 price63 = 351) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons63 : PLift (couponTotal (gaps 63 price63) 1 13 = 542) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances63 : PLift (pop 13 (rowsMask (coords 63 perm63) 0) = 945) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board63 : PriceWitness 63 := by
  apply certify (n := 63) perm63 price63 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget63.down,coupons63.down,distances63.down]
  decide

private def perm64 : List ℕ := [60, 58, 49, 52, 55, 51, 1, 29, 50, 14, 24, 35, 4, 22, 46, 63, 23, 36, 53, 48, 15, 12, 38, 62, 47, 43, 42, 33, 32, 59, 25, 28, 6, 2, 26, 20, 17, 3, 10, 0, 13, 44, 11, 16, 31, 7, 45, 8, 30, 54, 56, 9, 57, 18, 5, 37, 40, 41, 61, 21, 27, 34, 19, 39]
private def price64 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget64 : PLift (gapBudget 64 price64 = 351) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons64 : PLift (couponTotal (gaps 64 price64) 1 13 = 570) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances64 : PLift (pop 13 (rowsMask (coords 64 perm64) 0) = 971) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board64 : PriceWitness 64 := by
  apply certify (n := 64) perm64 price64 1 13 rfl rfl (by decide) rfl (by decide)
  rw [budget64.down,coupons64.down,distances64.down]
  decide

private def perm65 : List ℕ := [56, 10, 26, 58, 43, 30, 47, 60, 38, 42, 50, 37, 23, 44, 27, 52, 46, 29, 33, 51, 53, 54, 41, 21, 1, 25, 61, 36, 17, 32, 64, 31, 63, 19, 49, 18, 15, 28, 39, 0, 34, 55, 48, 59, 62, 57, 22, 3, 45, 4, 16, 13, 9, 8, 14, 6, 2, 7, 40, 24, 11, 20, 35, 12, 5]
private def price65 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget65 : PLift (gapBudget 65 price65 = 378) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons65 : PLift (couponTotal (gaps 65 price65) 1 14 = 570) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances65 : PLift (pop 14 (rowsMask (coords 65 perm65) 0) = 1005) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board65 : PriceWitness 65 := by
  apply certify (n := 65) perm65 price65 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget65.down,coupons65.down,distances65.down]
  decide

private def perm66 : List ℕ := [31, 49, 51, 54, 41, 45, 32, 61, 56, 42, 53, 26, 60, 62, 58, 52, 50, 46, 39, 37, 35, 18, 30, 28, 25, 64, 6, 47, 27, 44, 57, 9, 1, 24, 5, 16, 43, 22, 0, 21, 3, 48, 17, 65, 63, 14, 2, 15, 4, 33, 55, 20, 59, 8, 34, 36, 7, 29, 40, 19, 12, 11, 23, 13, 10, 38]
private def price66 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget66 : PLift (gapBudget 66 price66 = 378) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons66 : PLift (couponTotal (gaps 66 price66) 1 14 = 598) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances66 : PLift (pop 14 (rowsMask (coords 66 perm66) 0) = 1027) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board66 : PriceWitness 66 := by
  apply certify (n := 66) perm66 price66 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget66.down,coupons66.down,distances66.down]
  decide

private def perm67 : List ℕ := [40, 35, 2, 14, 18, 17, 36, 57, 0, 64, 3, 9, 21, 5, 55, 59, 60, 29, 10, 8, 4, 45, 22, 16, 7, 24, 26, 56, 41, 66, 11, 1, 65, 23, 42, 37, 50, 39, 15, 51, 52, 31, 19, 58, 49, 62, 43, 47, 61, 12, 32, 63, 25, 53, 54, 34, 20, 46, 33, 6, 30, 44, 28, 27, 38, 13, 48]
private def price67 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget67 : PLift (gapBudget 67 price67 = 406) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons67 : PLift (couponTotal (gaps 67 price67) 1 14 = 598) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances67 : PLift (pop 14 (rowsMask (coords 67 perm67) 0) = 1051) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board67 : PriceWitness 67 := by
  apply certify (n := 67) perm67 price67 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget67.down,coupons67.down,distances67.down]
  decide

private def perm68 : List ℕ := [25, 54, 21, 62, 28, 13, 2, 59, 22, 4, 34, 63, 53, 48, 45, 32, 64, 33, 47, 46, 56, 44, 42, 58, 67, 23, 36, 61, 15, 40, 12, 38, 52, 1, 49, 31, 5, 30, 65, 57, 29, 27, 39, 6, 19, 41, 17, 8, 14, 37, 55, 43, 66, 7, 26, 18, 16, 3, 24, 51, 35, 11, 10, 9, 0, 20, 60, 50]
private def price68 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget68 : PLift (gapBudget 68 price68 = 406) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons68 : PLift (couponTotal (gaps 68 price68) 1 14 = 627) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances68 : PLift (pop 14 (rowsMask (coords 68 perm68) 0) = 1082) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board68 : PriceWitness 68 := by
  apply certify (n := 68) perm68 price68 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget68.down,coupons68.down,distances68.down]
  decide

private def perm69 : List ℕ := [30, 57, 45, 36, 48, 53, 16, 64, 62, 11, 6, 22, 15, 20, 23, 40, 4, 8, 37, 7, 26, 5, 59, 49, 43, 41, 29, 3, 14, 12, 52, 38, 32, 25, 34, 67, 27, 19, 58, 17, 54, 18, 2, 46, 42, 28, 51, 1, 39, 21, 47, 31, 13, 10, 60, 68, 65, 35, 9, 61, 0, 56, 55, 63, 50, 24, 44, 33, 66]
private def price69 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget69 : PLift (gapBudget 69 price69 = 435) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons69 : PLift (couponTotal (gaps 69 price69) 1 14 = 627) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances69 : PLift (pop 14 (rowsMask (coords 69 perm69) 0) = 1112) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board69 : PriceWitness 69 := by
  apply certify (n := 69) perm69 price69 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget69.down,coupons69.down,distances69.down]
  decide

private def perm70 : List ℕ := [3, 56, 20, 18, 53, 0, 49, 28, 12, 24, 19, 15, 26, 14, 22, 2, 11, 40, 65, 31, 47, 8, 16, 9, 25, 32, 37, 54, 6, 58, 4, 1, 66, 42, 48, 51, 64, 23, 30, 41, 5, 27, 52, 38, 7, 17, 68, 43, 13, 60, 44, 50, 34, 57, 29, 67, 35, 63, 45, 36, 10, 69, 55, 62, 21, 33, 46, 59, 39, 61]
private def price70 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget70 : PLift (gapBudget 70 price70 = 435) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons70 : PLift (couponTotal (gaps 70 price70) 1 14 = 661) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances70 : PLift (pop 14 (rowsMask (coords 70 perm70) 0) = 1148) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board70 : PriceWitness 70 := by
  apply certify (n := 70) perm70 price70 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget70.down,coupons70.down,distances70.down]
  decide

private def perm71 : List ℕ := [12, 47, 10, 4, 11, 18, 22, 0, 45, 6, 69, 14, 24, 70, 1, 15, 31, 20, 21, 23, 26, 27, 28, 32, 2, 7, 59, 34, 33, 62, 16, 38, 13, 67, 42, 60, 36, 19, 61, 39, 8, 46, 66, 25, 58, 9, 29, 48, 41, 63, 55, 65, 5, 49, 37, 53, 50, 35, 64, 52, 68, 17, 3, 30, 57, 40, 54, 56, 51, 44, 43]
private def price71 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget71 : PLift (gapBudget 71 price71 = 435) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons71 : PLift (couponTotal (gaps 71 price71) 1 14 = 689) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances71 : PLift (pop 14 (rowsMask (coords 71 perm71) 0) = 1180) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board71 : PriceWitness 71 := by
  apply certify (n := 71) perm71 price71 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget71.down,coupons71.down,distances71.down]
  decide

private def perm72 : List ℕ := [10, 25, 38, 33, 30, 24, 41, 17, 7, 21, 27, 26, 9, 11, 18, 4, 22, 58, 28, 2, 14, 20, 71, 43, 1, 23, 54, 16, 56, 19, 3, 46, 12, 36, 53, 60, 49, 35, 8, 0, 13, 42, 57, 67, 69, 64, 15, 50, 61, 32, 39, 44, 37, 6, 62, 31, 45, 29, 70, 52, 66, 68, 65, 63, 59, 5, 51, 55, 47, 34, 40, 48]
private def price72 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget72 : PLift (gapBudget 72 price72 = 465) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons72 : PLift (couponTotal (gaps 72 price72) 1 14 = 689) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances72 : PLift (pop 14 (rowsMask (coords 72 perm72) 0) = 1201) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board72 : PriceWitness 72 := by
  apply certify (n := 72) perm72 price72 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget72.down,coupons72.down,distances72.down]
  decide

private def perm73 : List ℕ := [5, 72, 3, 26, 59, 64, 41, 47, 36, 24, 14, 25, 29, 0, 7, 18, 1, 48, 23, 44, 13, 15, 22, 6, 8, 32, 11, 17, 2, 40, 28, 46, 38, 42, 9, 56, 70, 62, 4, 21, 51, 68, 71, 20, 34, 30, 16, 65, 54, 10, 39, 49, 50, 53, 69, 33, 52, 12, 58, 43, 35, 55, 61, 60, 57, 67, 63, 66, 31, 27, 19, 37, 45]
private def price73 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget73 : PLift (gapBudget 73 price73 = 465) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons73 : PLift (couponTotal (gaps 73 price73) 1 14 = 722) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances73 : PLift (pop 14 (rowsMask (coords 73 perm73) 0) = 1234) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board73 : PriceWitness 73 := by
  apply certify (n := 73) perm73 price73 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget73.down,coupons73.down,distances73.down]
  decide

private def perm74 : List ℕ := [36, 8, 47, 40, 6, 28, 29, 25, 15, 4, 32, 31, 63, 33, 73, 34, 9, 3, 14, 23, 66, 20, 21, 10, 50, 27, 2, 58, 13, 5, 41, 0, 1, 71, 57, 7, 43, 39, 61, 64, 51, 26, 37, 42, 30, 55, 72, 59, 45, 53, 35, 11, 49, 44, 17, 60, 22, 12, 69, 67, 70, 18, 19, 48, 56, 54, 52, 65, 24, 46, 38, 62, 16, 68]
private def price74 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget74 : PLift (gapBudget 74 price74 = 496) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons74 : PLift (couponTotal (gaps 74 price74) 1 14 = 722) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances74 : PLift (pop 14 (rowsMask (coords 74 perm74) 0) = 1272) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board74 : PriceWitness 74 := by
  apply certify (n := 74) perm74 price74 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget74.down,coupons74.down,distances74.down]
  decide

private def perm75 : List ℕ := [10, 0, 19, 65, 8, 9, 16, 6, 1, 54, 7, 71, 64, 27, 11, 2, 68, 69, 18, 55, 12, 3, 29, 62, 36, 14, 23, 50, 59, 56, 26, 72, 15, 4, 40, 47, 28, 35, 30, 34, 58, 21, 61, 70, 39, 32, 60, 25, 52, 63, 38, 67, 51, 66, 53, 24, 37, 17, 73, 13, 41, 20, 74, 46, 44, 22, 48, 42, 5, 57, 49, 31, 43, 45, 33]
private def price75 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget75 : PLift (gapBudget 75 price75 = 496) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons75 : PLift (couponTotal (gaps 75 price75) 1 14 = 753) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances75 : PLift (pop 14 (rowsMask (coords 75 perm75) 0) = 1308) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board75 : PriceWitness 75 := by
  apply certify (n := 75) perm75 price75 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget75.down,coupons75.down,distances75.down]
  decide

private def perm76 : List ℕ := [13, 50, 33, 44, 11, 19, 24, 1, 51, 34, 22, 18, 37, 31, 6, 42, 4, 36, 72, 14, 16, 12, 27, 29, 2, 15, 9, 39, 25, 0, 41, 8, 54, 40, 45, 32, 68, 17, 73, 66, 67, 58, 62, 10, 23, 30, 53, 28, 75, 63, 35, 5, 21, 46, 57, 49, 52, 70, 7, 71, 74, 38, 43, 65, 59, 69, 61, 48, 47, 3, 64, 26, 56, 60, 20, 55]
private def price76 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget76 : PLift (gapBudget 76 price76 = 496) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons76 : PLift (couponTotal (gaps 76 price76) 1 14 = 784) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances76 : PLift (pop 14 (rowsMask (coords 76 perm76) 0) = 1337) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board76 : PriceWitness 76 := by
  apply certify (n := 76) perm76 price76 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget76.down,coupons76.down,distances76.down]
  decide

private def perm77 : List ℕ := [12, 40, 47, 34, 27, 20, 33, 17, 32, 60, 36, 58, 66, 13, 29, 35, 75, 67, 24, 22, 65, 25, 38, 57, 41, 3, 70, 8, 52, 49, 10, 45, 50, 48, 14, 56, 23, 0, 2, 43, 72, 28, 64, 53, 61, 46, 44, 37, 26, 18, 59, 31, 21, 39, 42, 54, 55, 74, 30, 7, 68, 76, 73, 63, 9, 51, 6, 1, 5, 19, 15, 71, 62, 16, 11, 69, 4]
private def price77 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget77 : PLift (gapBudget 77 price77 = 528) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons77 : PLift (couponTotal (gaps 77 price77) 1 14 = 784) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances77 : PLift (pop 14 (rowsMask (coords 77 perm77) 0) = 1368) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board77 : PriceWitness 77 := by
  apply certify (n := 77) perm77 price77 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget77.down,coupons77.down,distances77.down]
  decide

private def perm78 : List ℕ := [18, 51, 40, 62, 64, 77, 2, 48, 65, 8, 9, 24, 0, 23, 26, 16, 12, 50, 5, 3, 72, 17, 37, 22, 69, 38, 71, 52, 27, 53, 42, 75, 36, 28, 70, 67, 19, 66, 44, 49, 59, 55, 68, 32, 20, 31, 7, 56, 60, 45, 73, 21, 29, 76, 46, 34, 43, 47, 54, 39, 41, 6, 74, 4, 35, 10, 33, 13, 1, 63, 61, 58, 11, 14, 15, 57, 25, 30]
private def price78 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget78 : PLift (gapBudget 78 price78 = 528) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons78 : PLift (couponTotal (gaps 78 price78) 1 14 = 821) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances78 : PLift (pop 14 (rowsMask (coords 78 perm78) 0) = 1405) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board78 : PriceWitness 78 := by
  apply certify (n := 78) perm78 price78 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget78.down,coupons78.down,distances78.down]
  decide

private def perm79 : List ℕ := [53, 31, 74, 34, 3, 68, 73, 70, 62, 69, 39, 72, 1, 64, 54, 58, 66, 59, 77, 65, 50, 23, 78, 40, 67, 21, 32, 42, 36, 49, 4, 60, 17, 35, 6, 11, 51, 56, 48, 43, 52, 22, 46, 28, 63, 9, 20, 13, 55, 33, 30, 2, 61, 0, 12, 47, 29, 16, 8, 5, 76, 24, 75, 71, 14, 27, 19, 44, 26, 37, 45, 41, 25, 38, 15, 7, 10, 57, 18]
private def price79 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget79 : PLift (gapBudget 79 price79 = 561) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons79 : PLift (couponTotal (gaps 79 price79) 1 14 = 821) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances79 : PLift (pop 14 (rowsMask (coords 79 perm79) 0) = 1436) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board79 : PriceWitness 79 := by
  apply certify (n := 79) perm79 price79 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget79.down,coupons79.down,distances79.down]
  decide

private def perm80 : List ℕ := [16, 19, 26, 29, 17, 15, 49, 11, 28, 5, 44, 9, 22, 78, 37, 0, 51, 48, 76, 24, 43, 13, 6, 39, 56, 35, 18, 2, 7, 54, 30, 31, 69, 52, 12, 25, 1, 75, 4, 14, 8, 70, 50, 40, 74, 67, 45, 33, 27, 60, 64, 79, 65, 57, 53, 20, 66, 3, 42, 23, 46, 41, 34, 55, 59, 71, 58, 73, 10, 38, 77, 32, 61, 63, 62, 72, 47, 68, 36, 21]
private def price80 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget80 : PLift (gapBudget 80 price80 = 561) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons80 : PLift (couponTotal (gaps 80 price80) 1 14 = 854) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances80 : PLift (pop 14 (rowsMask (coords 80 perm80) 0) = 1471) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board80 : PriceWitness 80 := by
  apply certify (n := 80) perm80 price80 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget80.down,coupons80.down,distances80.down]
  decide

private def perm81 : List ℕ := [40, 9, 8, 1, 43, 17, 10, 3, 0, 49, 12, 24, 71, 60, 68, 77, 41, 11, 76, 15, 61, 56, 30, 32, 74, 31, 23, 64, 25, 48, 50, 65, 37, 27, 33, 80, 67, 69, 42, 53, 18, 55, 28, 51, 78, 22, 52, 2, 39, 46, 59, 38, 62, 29, 35, 13, 66, 20, 47, 14, 72, 54, 7, 73, 21, 34, 5, 79, 57, 6, 75, 70, 16, 45, 63, 4, 26, 36, 58, 44, 19]
private def price81 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget81 : PLift (gapBudget 81 price81 = 595) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons81 : PLift (couponTotal (gaps 81 price81) 1 14 = 854) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances81 : PLift (pop 14 (rowsMask (coords 81 perm81) 0) = 1504) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board81 : PriceWitness 81 := by
  apply certify (n := 81) perm81 price81 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget81.down,coupons81.down,distances81.down]
  decide

private def perm82 : List ℕ := [40, 62, 37, 30, 51, 34, 28, 32, 77, 38, 12, 59, 46, 43, 69, 63, 71, 72, 47, 75, 44, 65, 73, 49, 66, 31, 41, 19, 48, 23, 55, 57, 54, 81, 27, 74, 52, 68, 14, 22, 58, 29, 36, 45, 5, 6, 3, 26, 70, 53, 76, 42, 67, 50, 10, 35, 16, 17, 8, 11, 80, 33, 7, 61, 39, 25, 4, 21, 24, 1, 13, 79, 78, 56, 64, 9, 18, 0, 20, 60, 2, 15]
private def price82 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget82 : PLift (gapBudget 82 price82 = 595) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons82 : PLift (couponTotal (gaps 82 price82) 1 14 = 888) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances82 : PLift (pop 14 (rowsMask (coords 82 perm82) 0) = 1530) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board82 : PriceWitness 82 := by
  apply certify (n := 82) perm82 price82 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget82.down,coupons82.down,distances82.down]
  decide

private def perm83 : List ℕ := [79, 71, 62, 52, 64, 61, 81, 11, 73, 66, 31, 10, 55, 14, 70, 59, 49, 50, 40, 46, 54, 39, 60, 48, 5, 42, 38, 77, 53, 67, 76, 2, 63, 33, 12, 82, 51, 35, 80, 56, 0, 37, 74, 32, 43, 78, 28, 16, 20, 24, 65, 47, 57, 75, 58, 3, 7, 1, 6, 9, 44, 26, 19, 27, 13, 17, 21, 4, 69, 29, 18, 25, 72, 36, 22, 23, 34, 8, 45, 30, 68, 15, 41]
private def price83 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget83 : PLift (gapBudget 83 price83 = 595) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons83 : PLift (couponTotal (gaps 83 price83) 1 14 = 925) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances83 : PLift (pop 14 (rowsMask (coords 83 perm83) 0) = 1572) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board83 : PriceWitness 83 := by
  apply certify (n := 83) perm83 price83 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget83.down,coupons83.down,distances83.down]
  decide

private def perm84 : List ℕ := [59, 56, 53, 41, 49, 66, 9, 78, 80, 46, 74, 54, 68, 79, 63, 58, 77, 37, 50, 65, 47, 76, 40, 75, 13, 82, 28, 57, 39, 4, 7, 71, 61, 81, 83, 38, 26, 35, 8, 60, 43, 17, 20, 55, 22, 6, 2, 27, 34, 45, 51, 30, 1, 14, 44, 52, 5, 36, 48, 11, 23, 67, 31, 16, 15, 0, 32, 21, 72, 70, 25, 10, 73, 29, 64, 3, 62, 24, 33, 69, 19, 12, 18, 42]
private def price84 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget84 : PLift (gapBudget 84 price84 = 630) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons84 : PLift (couponTotal (gaps 84 price84) 1 14 = 925) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances84 : PLift (pop 14 (rowsMask (coords 84 perm84) 0) = 1617) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board84 : PriceWitness 84 := by
  apply certify (n := 84) perm84 price84 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget84.down,coupons84.down,distances84.down]
  decide

private def perm85 : List ℕ := [30, 51, 18, 12, 62, 73, 77, 78, 84, 58, 75, 70, 5, 81, 32, 44, 50, 72, 79, 40, 59, 76, 7, 65, 20, 60, 31, 53, 33, 37, 1, 45, 54, 13, 46, 63, 80, 69, 74, 52, 42, 56, 34, 57, 38, 19, 24, 8, 71, 43, 16, 61, 15, 66, 21, 68, 3, 10, 28, 35, 36, 82, 49, 67, 39, 2, 4, 6, 83, 26, 11, 29, 25, 48, 47, 0, 14, 23, 22, 64, 41, 17, 55, 9, 27]
private def price85 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget85 : PLift (gapBudget 85 price85 = 630) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons85 : PLift (couponTotal (gaps 85 price85) 1 14 = 960) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances85 : PLift (pop 14 (rowsMask (coords 85 perm85) 0) = 1642) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board85 : PriceWitness 85 := by
  apply certify (n := 85) perm85 price85 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget85.down,coupons85.down,distances85.down]
  decide

private def perm86 : List ℕ := [19, 14, 16, 64, 26, 9, 17, 35, 28, 34, 2, 56, 0, 30, 65, 4, 69, 39, 36, 3, 83, 23, 6, 29, 1, 24, 42, 10, 22, 53, 63, 7, 15, 21, 13, 44, 31, 57, 67, 27, 41, 38, 47, 81, 32, 11, 79, 20, 66, 77, 5, 18, 59, 51, 52, 72, 75, 82, 40, 76, 80, 74, 46, 61, 70, 62, 85, 43, 78, 45, 58, 33, 71, 50, 68, 25, 60, 84, 37, 8, 49, 48, 12, 73, 54, 55]
private def price86 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget86 : PLift (gapBudget 86 price86 = 666) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons86 : PLift (couponTotal (gaps 86 price86) 1 14 = 960) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances86 : PLift (pop 14 (rowsMask (coords 86 perm86) 0) = 1692) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board86 : PriceWitness 86 := by
  apply certify (n := 86) perm86 price86 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget86.down,coupons86.down,distances86.down]
  decide

private def perm87 : List ℕ := [77, 9, 39, 21, 27, 40, 66, 50, 51, 54, 78, 42, 34, 41, 56, 71, 70, 73, 72, 67, 55, 75, 64, 30, 13, 68, 58, 69, 83, 86, 82, 28, 29, 46, 60, 33, 36, 26, 23, 61, 17, 44, 80, 74, 37, 49, 65, 81, 52, 57, 22, 43, 14, 15, 19, 45, 38, 32, 63, 4, 24, 11, 2, 85, 76, 0, 47, 53, 16, 3, 12, 1, 79, 25, 62, 6, 8, 35, 48, 7, 5, 84, 10, 59, 31, 18, 20]
private def price87 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget87 : PLift (gapBudget 87 price87 = 666) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons87 : PLift (couponTotal (gaps 87 price87) 1 14 = 998) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances87 : PLift (pop 14 (rowsMask (coords 87 perm87) 0) = 1722) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board87 : PriceWitness 87 := by
  apply certify (n := 87) perm87 price87 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget87.down,coupons87.down,distances87.down]
  decide

private def perm88 : List ℕ := [65, 16, 4, 22, 55, 18, 32, 34, 26, 28, 68, 58, 19, 11, 33, 41, 5, 35, 1, 57, 29, 64, 7, 27, 24, 17, 81, 0, 85, 82, 70, 38, 13, 23, 6, 51, 46, 36, 39, 52, 21, 25, 61, 79, 12, 8, 43, 30, 45, 31, 44, 20, 10, 49, 9, 47, 72, 62, 40, 83, 66, 14, 74, 3, 75, 76, 67, 63, 60, 37, 71, 87, 56, 2, 42, 69, 86, 77, 80, 78, 84, 15, 73, 50, 54, 53, 59, 48]
private def price88 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget88 : PLift (gapBudget 88 price88 = 666) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons88 : PLift (couponTotal (gaps 88 price88) 1 14 = 1036) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances88 : PLift (pop 14 (rowsMask (coords 88 perm88) 0) = 1754) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board88 : PriceWitness 88 := by
  apply certify (n := 88) perm88 price88 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget88.down,coupons88.down,distances88.down]
  decide

private def perm89 : List ℕ := [13, 20, 0, 16, 23, 12, 25, 2, 1, 52, 54, 30, 17, 3, 6, 28, 58, 88, 29, 82, 69, 10, 83, 87, 27, 44, 86, 85, 67, 80, 71, 46, 21, 14, 37, 42, 9, 65, 77, 60, 55, 22, 34, 32, 43, 26, 78, 45, 41, 70, 38, 4, 8, 35, 76, 31, 81, 49, 53, 39, 11, 56, 50, 47, 75, 15, 51, 74, 48, 84, 59, 64, 62, 79, 66, 72, 7, 24, 40, 73, 68, 57, 61, 5, 63, 36, 19, 33, 18]
private def price89 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget89 : PLift (gapBudget 89 price89 = 703) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons89 : PLift (couponTotal (gaps 89 price89) 1 14 = 1036) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances89 : PLift (pop 14 (rowsMask (coords 89 perm89) 0) = 1798) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board89 : PriceWitness 89 := by
  apply certify (n := 89) perm89 price89 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget89.down,coupons89.down,distances89.down]
  decide

private def perm90 : List ℕ := [39, 69, 23, 33, 14, 72, 3, 59, 53, 31, 58, 1, 22, 9, 6, 12, 8, 27, 73, 40, 17, 7, 30, 76, 26, 21, 56, 18, 52, 28, 44, 5, 46, 42, 13, 47, 10, 11, 48, 45, 68, 41, 20, 29, 86, 78, 24, 43, 16, 82, 80, 57, 0, 36, 25, 2, 70, 74, 79, 37, 85, 61, 32, 77, 50, 55, 66, 87, 54, 60, 15, 19, 34, 88, 62, 81, 38, 49, 84, 63, 65, 51, 35, 71, 64, 75, 83, 67, 89, 4]
private def price90 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget90 : PLift (gapBudget 90 price90 = 703) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons90 : PLift (couponTotal (gaps 90 price90) 1 14 = 1075) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances90 : PLift (pop 14 (rowsMask (coords 90 perm90) 0) = 1833) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board90 : PriceWitness 90 := by
  apply certify (n := 90) perm90 price90 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget90.down,coupons90.down,distances90.down]
  decide

private def perm91 : List ℕ := [49, 68, 80, 79, 74, 76, 63, 3, 73, 69, 83, 58, 40, 39, 37, 10, 0, 42, 57, 59, 64, 82, 22, 70, 72, 53, 75, 60, 36, 31, 81, 66, 52, 87, 67, 38, 27, 29, 62, 1, 19, 86, 12, 77, 30, 5, 15, 84, 32, 43, 50, 35, 44, 41, 33, 2, 51, 11, 48, 45, 28, 20, 88, 18, 90, 4, 61, 16, 71, 55, 14, 34, 56, 13, 17, 65, 85, 7, 46, 78, 25, 23, 47, 6, 9, 24, 8, 54, 21, 26, 89]
private def price91 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget91 : PLift (gapBudget 91 price91 = 741) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons91 : PLift (couponTotal (gaps 91 price91) 1 14 = 1075) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances91 : PLift (pop 14 (rowsMask (coords 91 perm91) 0) = 1866) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board91 : PriceWitness 91 := by
  apply certify (n := 91) perm91 price91 1 14 rfl rfl (by decide) rfl (by decide)
  rw [budget91.down,coupons91.down,distances91.down]
  decide

private def perm92 : List ℕ := [3, 4, 20, 26, 35, 15, 5, 24, 8, 2, 18, 27, 31, 23, 32, 14, 1, 59, 86, 17, 11, 16, 61, 46, 39, 0, 58, 29, 9, 22, 47, 33, 36, 54, 60, 45, 52, 6, 72, 84, 68, 34, 25, 81, 79, 44, 13, 78, 91, 51, 42, 77, 57, 85, 88, 28, 63, 80, 49, 67, 21, 50, 71, 83, 55, 82, 90, 43, 38, 41, 89, 12, 37, 40, 73, 19, 69, 75, 66, 70, 87, 65, 62, 10, 7, 64, 53, 76, 30, 74, 48, 56]
private def price92 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget92 : PLift (gapBudget 92 price92 = 741) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons92 : PLift (couponTotal (gaps 92 price92) 1 15 = 1109) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances92 : PLift (pop 15 (rowsMask (coords 92 perm92) 0) = 1909) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board92 : PriceWitness 92 := by
  apply certify (n := 92) perm92 price92 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget92.down,coupons92.down,distances92.down]
  decide

private def perm93 : List ℕ := [58, 9, 27, 37, 36, 78, 50, 69, 29, 42, 74, 91, 59, 21, 70, 75, 73, 84, 87, 46, 28, 89, 71, 53, 49, 66, 48, 33, 24, 67, 92, 83, 82, 81, 22, 51, 62, 54, 61, 65, 35, 60, 56, 39, 72, 26, 40, 55, 10, 44, 64, 79, 13, 4, 47, 90, 52, 15, 31, 38, 86, 63, 12, 25, 88, 45, 23, 0, 80, 19, 34, 30, 18, 11, 17, 3, 16, 8, 68, 77, 6, 14, 20, 7, 5, 57, 85, 41, 2, 43, 32, 76, 1]
private def price93 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget93 : PLift (gapBudget 93 price93 = 780) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons93 : PLift (couponTotal (gaps 93 price93) 1 15 = 1109) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances93 : PLift (pop 15 (rowsMask (coords 93 perm93) 0) = 1943) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board93 : PriceWitness 93 := by
  apply certify (n := 93) perm93 price93 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget93.down,coupons93.down,distances93.down]
  decide

private def perm94 : List ℕ := [39, 31, 79, 26, 23, 19, 10, 40, 61, 37, 30, 27, 0, 5, 2, 42, 35, 46, 4, 7, 15, 11, 58, 67, 32, 55, 33, 25, 43, 59, 1, 8, 69, 20, 6, 45, 18, 54, 56, 16, 24, 9, 65, 63, 71, 92, 50, 48, 14, 53, 72, 52, 49, 36, 83, 78, 41, 21, 86, 91, 28, 44, 77, 76, 17, 51, 3, 22, 90, 73, 89, 84, 64, 66, 85, 80, 70, 87, 13, 82, 12, 68, 93, 75, 81, 57, 29, 62, 88, 34, 38, 60, 47, 74]
private def price94 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget94 : PLift (gapBudget 94 price94 = 780) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons94 : PLift (couponTotal (gaps 94 price94) 1 15 = 1148) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances94 : PLift (pop 15 (rowsMask (coords 94 perm94) 0) = 1991) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board94 : PriceWitness 94 := by
  apply certify (n := 94) perm94 price94 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget94.down,coupons94.down,distances94.down]
  decide

private def perm95 : List ℕ := [24, 15, 2, 4, 67, 86, 17, 25, 39, 30, 75, 10, 11, 29, 93, 0, 35, 50, 33, 22, 87, 23, 14, 63, 69, 70, 13, 51, 60, 18, 79, 3, 1, 6, 19, 27, 12, 49, 46, 45, 59, 71, 36, 28, 44, 64, 66, 16, 57, 5, 40, 80, 83, 32, 89, 38, 21, 47, 85, 77, 53, 31, 78, 82, 48, 58, 52, 55, 88, 54, 61, 26, 73, 42, 72, 94, 76, 65, 56, 9, 41, 8, 62, 84, 68, 92, 81, 43, 91, 74, 34, 7, 37, 20, 90]
private def price95 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget95 : PLift (gapBudget 95 price95 = 780) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons95 : PLift (couponTotal (gaps 95 price95) 1 15 = 1190) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances95 : PLift (pop 15 (rowsMask (coords 95 perm95) 0) = 2015) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board95 : PriceWitness 95 := by
  apply certify (n := 95) perm95 price95 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget95.down,coupons95.down,distances95.down]
  decide

private def perm96 : List ℕ := [0, 75, 13, 58, 81, 19, 92, 79, 64, 65, 22, 9, 66, 45, 91, 54, 86, 80, 68, 84, 62, 18, 85, 89, 72, 28, 95, 71, 4, 76, 82, 51, 40, 73, 8, 6, 34, 83, 70, 67, 27, 56, 46, 94, 88, 35, 52, 57, 50, 69, 93, 36, 55, 30, 38, 1, 90, 48, 21, 23, 25, 44, 78, 43, 53, 41, 26, 61, 32, 87, 39, 77, 47, 11, 29, 7, 63, 49, 10, 3, 20, 15, 59, 37, 5, 60, 31, 14, 12, 33, 17, 42, 24, 74, 2, 16]
private def price96 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget96 : PLift (gapBudget 96 price96 = 820) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons96 : PLift (couponTotal (gaps 96 price96) 1 15 = 1190) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances96 : PLift (pop 15 (rowsMask (coords 96 perm96) 0) = 2077) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board96 : PriceWitness 96 := by
  apply certify (n := 96) perm96 price96 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget96.down,coupons96.down,distances96.down]
  decide

private def perm97 : List ℕ := [4, 11, 77, 17, 26, 19, 38, 30, 8, 47, 34, 89, 86, 94, 15, 49, 9, 3, 28, 36, 27, 7, 50, 33, 20, 59, 0, 69, 12, 31, 82, 75, 46, 55, 80, 6, 48, 5, 95, 44, 45, 18, 10, 37, 22, 25, 60, 42, 57, 16, 24, 52, 43, 70, 51, 41, 92, 35, 88, 53, 65, 96, 79, 32, 66, 64, 74, 72, 91, 93, 39, 14, 2, 76, 78, 13, 23, 71, 56, 67, 87, 40, 84, 81, 73, 85, 90, 1, 29, 58, 68, 61, 83, 62, 54, 63, 21]
private def price97 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget97 : PLift (gapBudget 97 price97 = 820) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons97 : PLift (couponTotal (gaps 97 price97) 1 15 = 1233) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances97 : PLift (pop 15 (rowsMask (coords 97 perm97) 0) = 2117) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board97 : PriceWitness 97 := by
  apply certify (n := 97) perm97 price97 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget97.down,coupons97.down,distances97.down]
  decide

private def perm98 : List ℕ := [39, 22, 89, 56, 63, 86, 73, 96, 53, 69, 28, 94, 82, 12, 42, 93, 79, 77, 37, 40, 61, 58, 19, 26, 64, 62, 90, 38, 78, 74, 91, 92, 41, 33, 66, 48, 10, 76, 87, 67, 29, 45, 75, 8, 55, 60, 6, 49, 59, 65, 71, 11, 57, 88, 2, 54, 0, 80, 25, 70, 20, 68, 52, 46, 1, 47, 43, 35, 50, 21, 85, 16, 72, 15, 7, 84, 51, 23, 27, 32, 9, 13, 95, 18, 31, 44, 97, 14, 81, 36, 3, 5, 83, 24, 34, 30, 4, 17]
private def price98 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget98 : PLift (gapBudget 98 price98 = 861) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons98 : PLift (couponTotal (gaps 98 price98) 1 15 = 1233) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances98 : PLift (pop 15 (rowsMask (coords 98 perm98) 0) = 2133) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board98 : PriceWitness 98 := by
  apply certify (n := 98) perm98 price98 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget98.down,coupons98.down,distances98.down]
  decide

private def perm99 : List ℕ := [65, 47, 36, 77, 74, 58, 91, 69, 27, 78, 86, 46, 70, 67, 6, 96, 14, 98, 32, 76, 59, 64, 39, 87, 75, 73, 90, 52, 48, 84, 79, 62, 60, 30, 68, 55, 34, 95, 72, 85, 50, 63, 66, 54, 8, 22, 9, 43, 97, 92, 19, 12, 23, 17, 81, 1, 24, 51, 89, 41, 88, 82, 83, 16, 35, 94, 49, 53, 31, 38, 33, 29, 5, 45, 25, 20, 13, 42, 44, 4, 10, 61, 71, 26, 0, 40, 3, 56, 2, 18, 57, 21, 7, 11, 15, 37, 93, 28, 80]
private def price99 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget99 : PLift (gapBudget 99 price99 = 861) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons99 : PLift (couponTotal (gaps 99 price99) 1 15 = 1275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances99 : PLift (pop 15 (rowsMask (coords 99 perm99) 0) = 2200) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board99 : PriceWitness 99 := by
  apply certify (n := 99) perm99 price99 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget99.down,coupons99.down,distances99.down]
  decide

private def perm100 : List ℕ := [77, 75, 87, 76, 63, 52, 92, 58, 56, 26, 42, 90, 82, 57, 1, 74, 50, 91, 20, 94, 97, 68, 53, 25, 99, 95, 60, 79, 98, 32, 61, 64, 16, 81, 4, 93, 35, 22, 59, 73, 62, 23, 54, 78, 88, 65, 11, 69, 86, 5, 48, 36, 83, 84, 27, 66, 39, 7, 37, 0, 24, 85, 19, 3, 49, 31, 51, 72, 40, 67, 89, 9, 10, 80, 34, 15, 71, 21, 28, 6, 55, 12, 96, 18, 41, 8, 33, 30, 29, 45, 44, 43, 14, 2, 38, 46, 17, 47, 13, 70]
private def price100 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget100 : PLift (gapBudget 100 price100 = 903) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons100 : PLift (couponTotal (gaps 100 price100) 1 15 = 1275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances100 : PLift (pop 15 (rowsMask (coords 100 perm100) 0) = 2234) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board100 : PriceWitness 100 := by
  apply certify (n := 100) perm100 price100 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget100.down,coupons100.down,distances100.down]
  decide

private def perm101 : List ℕ := [20, 57, 72, 98, 43, 29, 37, 84, 10, 100, 82, 3, 24, 56, 12, 4, 60, 14, 7, 34, 9, 2, 6, 18, 0, 66, 27, 33, 1, 62, 32, 45, 55, 22, 25, 35, 30, 40, 5, 73, 46, 21, 11, 17, 63, 91, 58, 49, 71, 64, 68, 15, 69, 61, 19, 90, 39, 13, 74, 83, 52, 16, 42, 59, 80, 78, 26, 92, 50, 70, 67, 47, 23, 87, 93, 75, 54, 36, 79, 99, 95, 94, 41, 85, 81, 51, 96, 38, 89, 88, 48, 65, 76, 97, 44, 31, 28, 86, 8, 77, 53]
private def price101 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget101 : PLift (gapBudget 101 price101 = 903) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons101 : PLift (couponTotal (gaps 101 price101) 1 15 = 1319) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances101 : PLift (pop 15 (rowsMask (coords 101 perm101) 0) = 2272) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board101 : PriceWitness 101 := by
  apply certify (n := 101) perm101 price101 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget101.down,coupons101.down,distances101.down]
  decide

private def perm102 : List ℕ := [10, 15, 20, 3, 87, 39, 30, 4, 44, 11, 9, 65, 58, 24, 49, 40, 6, 33, 35, 12, 70, 5, 72, 51, 80, 13, 37, 66, 22, 42, 81, 46, 29, 83, 26, 60, 28, 41, 96, 99, 79, 75, 98, 92, 32, 25, 53, 50, 19, 21, 38, 7, 78, 77, 14, 27, 94, 17, 62, 93, 31, 45, 59, 43, 85, 61, 54, 48, 8, 73, 101, 64, 95, 82, 90, 71, 56, 91, 55, 97, 47, 36, 69, 88, 100, 89, 86, 76, 52, 84, 23, 63, 74, 16, 1, 57, 34, 67, 68, 2, 18, 0]
private def price102 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget102 : PLift (gapBudget 102 price102 = 903) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons102 : PLift (couponTotal (gaps 102 price102) 1 15 = 1360) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances102 : PLift (pop 15 (rowsMask (coords 102 perm102) 0) = 2315) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board102 : PriceWitness 102 := by
  apply certify (n := 102) perm102 price102 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget102.down,coupons102.down,distances102.down]
  decide

private def perm103 : List ℕ := [85, 90, 31, 68, 75, 27, 69, 13, 20, 81, 51, 12, 95, 77, 101, 73, 55, 80, 41, 0, 47, 86, 87, 88, 71, 100, 46, 83, 94, 16, 84, 61, 93, 63, 40, 72, 60, 98, 50, 32, 67, 56, 78, 92, 58, 28, 65, 42, 49, 25, 102, 4, 45, 53, 89, 64, 7, 74, 29, 35, 15, 79, 52, 76, 33, 91, 23, 38, 17, 3, 1, 66, 54, 34, 36, 5, 2, 62, 24, 26, 14, 48, 99, 57, 6, 70, 18, 96, 59, 8, 82, 22, 10, 39, 97, 30, 43, 21, 11, 9, 44, 19, 37]
private def price103 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget103 : PLift (gapBudget 103 price103 = 946) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons103 : PLift (couponTotal (gaps 103 price103) 1 15 = 1360) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances103 : PLift (pop 15 (rowsMask (coords 103 perm103) 0) = 2362) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board103 : PriceWitness 103 := by
  apply certify (n := 103) perm103 price103 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget103.down,coupons103.down,distances103.down]
  decide

private def perm104 : List ℕ := [37, 67, 74, 71, 55, 21, 80, 44, 84, 46, 90, 57, 91, 87, 0, 93, 98, 85, 76, 83, 70, 75, 82, 56, 95, 62, 39, 59, 66, 86, 103, 78, 47, 65, 9, 12, 22, 17, 32, 69, 79, 92, 30, 31, 20, 89, 77, 73, 43, 24, 61, 11, 99, 13, 38, 1, 68, 8, 64, 63, 60, 54, 40, 49, 10, 52, 72, 97, 23, 36, 28, 51, 5, 53, 50, 3, 58, 41, 6, 7, 34, 18, 26, 25, 42, 2, 81, 96, 101, 16, 94, 48, 33, 15, 88, 4, 29, 14, 45, 19, 100, 102, 27, 35]
private def price104 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget104 : PLift (gapBudget 104 price104 = 946) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons104 : PLift (couponTotal (gaps 104 price104) 1 15 = 1409) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances104 : PLift (pop 15 (rowsMask (coords 104 perm104) 0) = 2398) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board104 : PriceWitness 104 := by
  apply certify (n := 104) perm104 price104 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget104.down,coupons104.down,distances104.down]
  decide

private def perm105 : List ℕ := [82, 90, 88, 96, 49, 9, 63, 69, 73, 91, 80, 98, 84, 61, 16, 57, 100, 85, 77, 23, 54, 66, 76, 13, 103, 52, 74, 20, 72, 17, 70, 97, 89, 5, 50, 47, 93, 99, 0, 64, 14, 78, 15, 68, 67, 19, 51, 95, 59, 12, 58, 81, 1, 86, 41, 65, 48, 104, 102, 53, 18, 87, 83, 56, 62, 2, 11, 7, 43, 55, 24, 39, 26, 75, 71, 45, 8, 40, 25, 21, 60, 94, 44, 37, 28, 27, 101, 30, 79, 6, 3, 10, 29, 36, 4, 38, 31, 42, 22, 33, 32, 35, 92, 46, 34]
private def price105 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget105 : PLift (gapBudget 105 price105 = 990) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons105 : PLift (couponTotal (gaps 105 price105) 1 15 = 1409) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances105 : PLift (pop 15 (rowsMask (coords 105 perm105) 0) = 2449) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board105 : PriceWitness 105 := by
  apply certify (n := 105) perm105 price105 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget105.down,coupons105.down,distances105.down]
  decide

private def perm106 : List ℕ := [87, 77, 95, 89, 54, 69, 35, 65, 2, 50, 81, 42, 78, 44, 104, 71, 74, 62, 100, 83, 102, 61, 96, 48, 86, 105, 79, 36, 49, 52, 97, 75, 88, 101, 53, 43, 84, 46, 93, 21, 11, 68, 64, 37, 59, 29, 45, 47, 9, 72, 13, 60, 67, 63, 33, 55, 7, 57, 66, 73, 76, 26, 12, 91, 27, 15, 58, 85, 3, 90, 40, 20, 34, 25, 39, 82, 51, 0, 22, 14, 92, 56, 70, 41, 18, 24, 32, 19, 99, 17, 1, 16, 8, 6, 38, 31, 80, 30, 5, 4, 98, 94, 10, 28, 23, 103]
private def price106 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget106 : PLift (gapBudget 106 price106 = 990) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons106 : PLift (couponTotal (gaps 106 price106) 1 15 = 1451) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances106 : PLift (pop 15 (rowsMask (coords 106 perm106) 0) = 2496) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board106 : PriceWitness 106 := by
  apply certify (n := 106) perm106 price106 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget106.down,coupons106.down,distances106.down]
  decide

private def perm107 : List ℕ := [21, 41, 22, 9, 0, 11, 106, 4, 8, 6, 45, 65, 15, 19, 61, 64, 60, 16, 47, 44, 85, 2, 72, 46, 48, 34, 50, 29, 1, 25, 42, 24, 79, 13, 26, 73, 35, 53, 97, 5, 32, 92, 38, 40, 20, 89, 82, 39, 100, 31, 12, 27, 52, 94, 59, 17, 103, 96, 30, 81, 58, 69, 105, 90, 78, 75, 86, 37, 23, 67, 70, 54, 102, 99, 74, 104, 63, 62, 98, 77, 101, 66, 84, 51, 10, 56, 88, 71, 55, 87, 76, 95, 28, 80, 36, 91, 68, 57, 49, 7, 18, 93, 83, 3, 43, 14, 33]
private def price107 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget107 : PLift (gapBudget 107 price107 = 990) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons107 : PLift (couponTotal (gaps 107 price107) 1 15 = 1492) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances107 : PLift (pop 15 (rowsMask (coords 107 perm107) 0) = 2541) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board107 : PriceWitness 107 := by
  apply certify (n := 107) perm107 price107 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget107.down,coupons107.down,distances107.down]
  decide

private def perm108 : List ℕ := [36, 65, 28, 97, 106, 34, 98, 2, 41, 63, 4, 40, 96, 105, 90, 107, 70, 50, 83, 99, 14, 66, 104, 61, 48, 103, 85, 55, 84, 88, 102, 33, 82, 101, 49, 87, 92, 69, 100, 12, 27, 95, 81, 72, 45, 77, 80, 86, 71, 37, 25, 11, 62, 39, 75, 38, 60, 6, 76, 64, 20, 58, 10, 52, 89, 56, 59, 44, 17, 47, 5, 1, 0, 73, 26, 21, 32, 57, 15, 53, 3, 13, 9, 51, 7, 24, 91, 93, 67, 68, 42, 79, 29, 46, 78, 94, 19, 30, 22, 23, 18, 8, 16, 35, 54, 74, 43, 31]
private def price108 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget108 : PLift (gapBudget 108 price108 = 1035) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons108 : PLift (couponTotal (gaps 108 price108) 1 15 = 1492) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances108 : PLift (pop 15 (rowsMask (coords 108 perm108) 0) = 2583) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board108 : PriceWitness 108 := by
  apply certify (n := 108) perm108 price108 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget108.down,coupons108.down,distances108.down]
  decide

private def perm109 : List ℕ := [92, 67, 73, 75, 82, 28, 80, 85, 66, 91, 58, 60, 79, 9, 83, 71, 84, 18, 3, 98, 88, 57, 63, 49, 101, 64, 53, 23, 105, 97, 74, 26, 36, 65, 78, 40, 20, 54, 102, 14, 93, 96, 99, 56, 72, 68, 31, 90, 108, 47, 55, 94, 104, 87, 89, 107, 19, 34, 46, 51, 106, 5, 35, 86, 37, 69, 13, 77, 8, 41, 103, 48, 61, 76, 50, 0, 15, 52, 100, 42, 70, 10, 95, 44, 32, 25, 29, 1, 39, 16, 2, 62, 21, 59, 45, 27, 38, 11, 12, 24, 17, 33, 6, 81, 43, 7, 4, 30, 22]
private def price109 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget109 : PLift (gapBudget 109 price109 = 1035) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons109 : PLift (couponTotal (gaps 109 price109) 1 15 = 1537) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances109 : PLift (pop 15 (rowsMask (coords 109 perm109) 0) = 2626) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board109 : PriceWitness 109 := by
  apply certify (n := 109) perm109 price109 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget109.down,coupons109.down,distances109.down]
  decide

private def perm110 : List ℕ := [53, 86, 19, 21, 26, 39, 30, 15, 43, 50, 10, 0, 77, 1, 75, 41, 51, 22, 28, 16, 9, 66, 37, 85, 34, 98, 96, 25, 69, 8, 63, 68, 14, 17, 54, 7, 61, 74, 55, 38, 36, 42, 33, 40, 13, 65, 12, 82, 35, 29, 5, 2, 67, 60, 73, 83, 23, 47, 11, 80, 57, 3, 78, 20, 45, 4, 52, 56, 107, 32, 59, 108, 102, 62, 64, 76, 103, 101, 6, 95, 46, 104, 106, 18, 105, 44, 27, 91, 70, 109, 84, 93, 58, 99, 100, 92, 94, 88, 31, 49, 79, 48, 87, 81, 97, 90, 89, 24, 71, 72]
private def price110 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget110 : PLift (gapBudget 110 price110 = 1081) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons110 : PLift (couponTotal (gaps 110 price110) 1 15 = 1537) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances110 : PLift (pop 15 (rowsMask (coords 110 perm110) 0) = 2666) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board110 : PriceWitness 110 := by
  apply certify (n := 110) perm110 price110 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget110.down,coupons110.down,distances110.down]
  decide

private def perm111 : List ℕ := [31, 88, 12, 10, 60, 87, 48, 110, 63, 45, 59, 51, 30, 102, 22, 19, 58, 13, 35, 77, 97, 24, 41, 78, 80, 6, 53, 32, 5, 4, 34, 16, 98, 40, 18, 9, 26, 21, 49, 44, 50, 95, 47, 61, 28, 75, 14, 103, 99, 101, 29, 108, 39, 33, 55, 81, 70, 76, 64, 56, 46, 68, 83, 27, 0, 65, 11, 52, 54, 79, 67, 42, 106, 72, 96, 2, 17, 20, 62, 69, 38, 107, 84, 71, 3, 93, 100, 7, 109, 36, 15, 37, 104, 85, 8, 23, 57, 86, 25, 43, 92, 91, 73, 66, 74, 105, 90, 1, 89, 82, 94]
private def price111 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget111 : PLift (gapBudget 111 price111 = 1081) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons111 : PLift (couponTotal (gaps 111 price111) 1 15 = 1581) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances111 : PLift (pop 15 (rowsMask (coords 111 perm111) 0) = 2704) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board111 : PriceWitness 111 := by
  apply certify (n := 111) perm111 price111 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget111.down,coupons111.down,distances111.down]
  decide

private def perm112 : List ℕ := [58, 85, 108, 65, 1, 103, 110, 73, 70, 91, 106, 104, 35, 90, 84, 57, 19, 45, 109, 99, 76, 105, 62, 60, 89, 51, 59, 93, 50, 92, 98, 81, 94, 7, 95, 4, 8, 86, 83, 111, 97, 34, 46, 107, 72, 75, 12, 96, 68, 80, 29, 28, 5, 0, 3, 63, 48, 74, 87, 47, 10, 38, 40, 25, 100, 44, 13, 23, 33, 69, 67, 82, 101, 39, 77, 14, 37, 79, 2, 26, 6, 55, 54, 53, 17, 27, 102, 43, 24, 21, 78, 41, 9, 49, 71, 15, 32, 11, 30, 88, 52, 20, 61, 66, 16, 18, 42, 64, 36, 56, 31, 22]
private def price112 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget112 : PLift (gapBudget 112 price112 = 1128) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons112 : PLift (couponTotal (gaps 112 price112) 1 15 = 1581) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances112 : PLift (pop 15 (rowsMask (coords 112 perm112) 0) = 2782) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board112 : PriceWitness 112 := by
  apply certify (n := 112) perm112 price112 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget112.down,coupons112.down,distances112.down]
  decide

private def perm113 : List ℕ := [66, 15, 94, 61, 97, 105, 74, 99, 92, 112, 77, 85, 106, 82, 6, 100, 96, 95, 63, 93, 2, 38, 102, 81, 24, 101, 62, 75, 79, 27, 44, 107, 69, 53, 109, 90, 76, 26, 3, 83, 73, 49, 104, 59, 84, 37, 58, 25, 111, 89, 71, 78, 50, 91, 86, 110, 35, 7, 33, 70, 108, 55, 12, 51, 43, 103, 98, 5, 67, 88, 13, 65, 1, 0, 10, 31, 80, 4, 87, 18, 39, 41, 72, 30, 57, 19, 36, 28, 68, 45, 9, 20, 48, 17, 23, 64, 16, 47, 60, 52, 54, 11, 56, 21, 32, 22, 29, 14, 40, 46, 34, 8, 42]
private def price113 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget113 : PLift (gapBudget 113 price113 = 1128) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons113 : PLift (couponTotal (gaps 113 price113) 1 15 = 1632) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances113 : PLift (pop 15 (rowsMask (coords 113 perm113) 0) = 2814) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board113 : PriceWitness 113 := by
  apply certify (n := 113) perm113 price113 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget113.down,coupons113.down,distances113.down]
  decide

private def perm114 : List ℕ := [66, 79, 39, 19, 102, 113, 98, 89, 78, 85, 83, 63, 88, 82, 0, 90, 99, 75, 107, 70, 96, 25, 74, 59, 43, 64, 105, 17, 97, 100, 111, 73, 2, 65, 86, 60, 42, 68, 103, 93, 36, 31, 101, 40, 87, 77, 22, 62, 92, 52, 54, 5, 84, 23, 12, 33, 37, 95, 57, 41, 106, 110, 104, 38, 94, 50, 67, 44, 6, 7, 3, 76, 58, 21, 72, 14, 45, 35, 13, 47, 91, 26, 81, 11, 112, 56, 15, 1, 51, 29, 32, 49, 10, 71, 9, 27, 109, 28, 61, 48, 4, 8, 108, 18, 34, 55, 16, 30, 53, 46, 20, 80, 24, 69]
private def price114 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget114 : PLift (gapBudget 114 price114 = 1128) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons114 : PLift (couponTotal (gaps 114 price114) 1 15 = 1681) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances114 : PLift (pop 15 (rowsMask (coords 114 perm114) 0) = 2865) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board114 : PriceWitness 114 := by
  apply certify (n := 114) perm114 price114 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget114.down,coupons114.down,distances114.down]
  decide

private def perm115 : List ℕ := [76, 99, 106, 85, 84, 100, 97, 114, 78, 5, 26, 93, 37, 87, 70, 110, 69, 109, 62, 44, 63, 64, 86, 88, 111, 98, 6, 96, 101, 27, 112, 43, 68, 82, 60, 77, 35, 33, 1, 75, 67, 107, 21, 59, 52, 29, 66, 36, 81, 108, 38, 57, 74, 72, 28, 17, 102, 79, 14, 80, 47, 10, 42, 89, 83, 46, 22, 8, 56, 71, 51, 30, 73, 90, 19, 45, 9, 91, 50, 23, 13, 58, 3, 4, 20, 39, 16, 48, 32, 40, 24, 2, 0, 95, 113, 53, 49, 12, 54, 18, 34, 7, 55, 65, 31, 103, 15, 25, 11, 41, 61, 94, 105, 104, 92]
private def price115 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget115 : PLift (gapBudget 115 price115 = 1176) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons115 : PLift (couponTotal (gaps 115 price115) 1 15 = 1681) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances115 : PLift (pop 15 (rowsMask (coords 115 perm115) 0) = 2901) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board115 : PriceWitness 115 := by
  apply certify (n := 115) perm115 price115 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget115.down,coupons115.down,distances115.down]
  decide

private def perm116 : List ℕ := [81, 25, 37, 64, 58, 22, 108, 47, 6, 31, 69, 12, 20, 53, 36, 55, 13, 46, 1, 52, 115, 96, 27, 16, 48, 43, 77, 54, 19, 24, 18, 89, 62, 90, 83, 3, 23, 86, 40, 9, 34, 11, 60, 8, 107, 28, 7, 2, 68, 97, 32, 45, 59, 70, 72, 109, 15, 50, 57, 67, 65, 35, 80, 14, 5, 42, 49, 26, 39, 30, 92, 21, 98, 113, 73, 84, 56, 29, 76, 33, 74, 0, 51, 38, 106, 94, 79, 4, 85, 105, 10, 44, 63, 114, 100, 112, 87, 91, 78, 99, 61, 66, 88, 71, 75, 102, 41, 95, 103, 110, 104, 82, 93, 17, 101, 111]
private def price116 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget116 : PLift (gapBudget 116 price116 = 1176) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons116 : PLift (couponTotal (gaps 116 price116) 1 15 = 1726) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances116 : PLift (pop 15 (rowsMask (coords 116 perm116) 0) = 2948) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board116 : PriceWitness 116 := by
  apply certify (n := 116) perm116 price116 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget116.down,coupons116.down,distances116.down]
  decide

private def perm117 : List ℕ := [102, 90, 99, 107, 5, 75, 45, 103, 79, 116, 0, 69, 67, 105, 93, 82, 70, 31, 108, 9, 95, 111, 89, 74, 100, 15, 47, 52, 113, 101, 76, 96, 71, 19, 40, 106, 63, 77, 24, 81, 64, 38, 59, 13, 68, 55, 65, 72, 87, 104, 42, 94, 17, 85, 49, 62, 11, 112, 109, 88, 114, 51, 35, 78, 83, 60, 80, 98, 58, 3, 29, 6, 97, 86, 41, 32, 2, 44, 61, 34, 22, 110, 10, 4, 43, 50, 26, 20, 37, 92, 18, 84, 33, 7, 53, 14, 66, 8, 23, 27, 28, 1, 48, 91, 54, 115, 21, 12, 56, 30, 46, 36, 39, 73, 25, 16, 57]
private def price117 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget117 : PLift (gapBudget 117 price117 = 1225) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons117 : PLift (couponTotal (gaps 117 price117) 1 15 = 1726) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances117 : PLift (pop 15 (rowsMask (coords 117 perm117) 0) = 2994) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board117 : PriceWitness 117 := by
  apply certify (n := 117) perm117 price117 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget117.down,coupons117.down,distances117.down]
  decide

private def perm118 : List ℕ := [76, 83, 86, 112, 100, 103, 94, 82, 87, 73, 50, 108, 92, 65, 70, 81, 85, 116, 63, 93, 88, 66, 105, 64, 52, 54, 89, 14, 56, 36, 75, 41, 107, 98, 60, 106, 33, 97, 62, 45, 31, 16, 69, 17, 101, 59, 109, 4, 71, 68, 47, 102, 58, 72, 55, 22, 15, 18, 90, 67, 91, 28, 80, 95, 46, 2, 74, 42, 38, 77, 37, 96, 43, 6, 48, 40, 32, 13, 49, 9, 8, 30, 78, 1, 34, 23, 20, 26, 19, 84, 0, 3, 25, 24, 113, 104, 35, 44, 53, 7, 99, 111, 27, 61, 39, 10, 114, 29, 5, 11, 115, 117, 12, 21, 57, 79, 51, 110]
private def price118 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget118 : PLift (gapBudget 118 price118 = 1225) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons118 : PLift (couponTotal (gaps 118 price118) 1 15 = 1773) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances118 : PLift (pop 15 (rowsMask (coords 118 perm118) 0) = 3050) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board118 : PriceWitness 118 := by
  apply certify (n := 118) perm118 price118 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget118.down,coupons118.down,distances118.down]
  decide

private def perm119 : List ℕ := [78, 65, 77, 28, 10, 96, 48, 52, 40, 66, 18, 57, 45, 30, 76, 44, 39, 1, 33, 72, 71, 55, 82, 31, 73, 22, 13, 8, 27, 29, 38, 87, 21, 2, 26, 17, 32, 19, 54, 20, 51, 88, 110, 41, 0, 23, 53, 74, 68, 15, 3, 16, 24, 36, 6, 7, 11, 70, 35, 112, 49, 85, 101, 61, 14, 84, 46, 60, 118, 79, 86, 43, 80, 4, 99, 98, 25, 58, 56, 83, 102, 69, 34, 97, 12, 105, 59, 106, 81, 37, 116, 62, 47, 107, 64, 91, 92, 90, 50, 95, 75, 104, 109, 111, 100, 67, 113, 94, 108, 115, 117, 93, 89, 5, 42, 9, 63, 103, 114]
private def price119 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget119 : PLift (gapBudget 119 price119 = 1275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons119 : PLift (couponTotal (gaps 119 price119) 1 15 = 1773) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances119 : PLift (pop 15 (rowsMask (coords 119 perm119) 0) = 3097) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board119 : PriceWitness 119 := by
  apply certify (n := 119) perm119 price119 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget119.down,coupons119.down,distances119.down]
  decide

private def perm120 : List ℕ := [108, 75, 71, 79, 96, 69, 47, 93, 28, 82, 102, 57, 119, 70, 86, 73, 54, 36, 100, 97, 8, 85, 45, 114, 64, 99, 110, 103, 87, 112, 111, 98, 74, 104, 66, 84, 92, 17, 95, 9, 12, 90, 63, 6, 58, 116, 55, 26, 40, 89, 113, 1, 62, 59, 46, 118, 7, 61, 33, 65, 11, 16, 80, 15, 5, 31, 48, 81, 91, 37, 60, 78, 21, 107, 38, 52, 53, 24, 13, 41, 35, 101, 77, 68, 44, 0, 88, 49, 22, 29, 76, 3, 56, 34, 2, 42, 39, 115, 105, 19, 72, 10, 51, 109, 43, 67, 27, 18, 25, 30, 20, 50, 14, 4, 23, 106, 32, 94, 117, 83]
private def price120 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget120 : PLift (gapBudget 120 price120 = 1275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons120 : PLift (couponTotal (gaps 120 price120) 1 15 = 1822) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances120 : PLift (pop 15 (rowsMask (coords 120 perm120) 0) = 3134) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board120 : PriceWitness 120 := by
  apply certify (n := 120) perm120 price120 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget120.down,coupons120.down,distances120.down]
  decide

private def perm121 : List ℕ := [40, 43, 55, 59, 27, 39, 48, 13, 20, 51, 82, 99, 12, 2, 4, 44, 32, 31, 11, 106, 9, 38, 57, 34, 62, 41, 107, 64, 5, 36, 6, 19, 54, 88, 8, 74, 15, 18, 29, 81, 22, 33, 23, 42, 80, 58, 109, 52, 14, 37, 68, 101, 65, 47, 118, 94, 117, 21, 35, 115, 53, 86, 60, 24, 100, 63, 84, 56, 112, 76, 0, 26, 16, 46, 50, 116, 72, 120, 1, 105, 61, 49, 30, 97, 69, 67, 108, 87, 110, 17, 3, 91, 83, 71, 98, 25, 73, 95, 90, 66, 89, 77, 103, 79, 45, 119, 7, 92, 113, 93, 10, 70, 104, 96, 114, 102, 78, 85, 111, 75, 28]
private def price121 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget121 : PLift (gapBudget 121 price121 = 1275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons121 : PLift (couponTotal (gaps 121 price121) 1 15 = 1878) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances121 : PLift (pop 15 (rowsMask (coords 121 perm121) 0) = 3191) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board121 : PriceWitness 121 := by
  apply certify (n := 121) perm121 price121 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget121.down,coupons121.down,distances121.down]
  decide

private def perm122 : List ℕ := [17, 18, 61, 83, 37, 65, 19, 60, 27, 49, 53, 64, 30, 39, 10, 22, 86, 98, 34, 15, 5, 31, 41, 11, 111, 21, 106, 3, 117, 9, 35, 58, 33, 50, 8, 89, 99, 16, 6, 14, 51, 24, 42, 97, 119, 84, 2, 67, 29, 28, 52, 103, 69, 90, 47, 95, 13, 26, 104, 23, 113, 44, 57, 45, 62, 38, 7, 107, 43, 71, 74, 100, 36, 75, 40, 112, 91, 77, 1, 4, 63, 70, 110, 101, 121, 55, 68, 48, 54, 56, 78, 59, 32, 76, 72, 73, 96, 108, 92, 94, 79, 20, 87, 88, 46, 0, 85, 116, 120, 118, 114, 12, 66, 102, 105, 80, 115, 25, 82, 109, 93, 81]
private def price122 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget122 : PLift (gapBudget 122 price122 = 1326) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons122 : PLift (couponTotal (gaps 122 price122) 1 15 = 1878) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances122 : PLift (pop 15 (rowsMask (coords 122 perm122) 0) = 3240) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board122 : PriceWitness 122 := by
  apply certify (n := 122) perm122 price122 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget122.down,coupons122.down,distances122.down]
  decide

private def perm123 : List ℕ := [100, 114, 82, 34, 63, 115, 18, 104, 86, 69, 81, 101, 105, 88, 37, 111, 60, 95, 107, 58, 43, 79, 80, 116, 120, 75, 73, 89, 35, 47, 109, 117, 108, 23, 96, 15, 102, 45, 9, 20, 61, 64, 83, 106, 98, 46, 112, 26, 19, 57, 36, 94, 52, 97, 44, 91, 54, 67, 113, 55, 99, 72, 7, 62, 84, 5, 51, 31, 4, 119, 103, 11, 48, 93, 12, 13, 6, 76, 30, 53, 78, 59, 40, 85, 42, 38, 71, 70, 33, 66, 22, 41, 90, 10, 65, 87, 3, 68, 49, 1, 24, 39, 14, 21, 77, 8, 2, 17, 121, 0, 122, 50, 28, 29, 74, 27, 118, 56, 16, 110, 32, 25, 92]
private def price123 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget123 : PLift (gapBudget 123 price123 = 1326) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons123 : PLift (couponTotal (gaps 123 price123) 1 15 = 1924) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances123 : PLift (pop 15 (rowsMask (coords 123 perm123) 0) = 3302) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board123 : PriceWitness 123 := by
  apply certify (n := 123) perm123 price123 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget123.down,coupons123.down,distances123.down]
  decide

private def perm124 : List ℕ := [105, 87, 103, 62, 101, 108, 85, 109, 116, 29, 52, 38, 120, 99, 84, 122, 63, 82, 76, 113, 6, 46, 64, 65, 79, 94, 66, 81, 119, 117, 21, 104, 112, 96, 3, 90, 36, 98, 61, 110, 1, 106, 115, 11, 67, 118, 23, 102, 35, 95, 74, 34, 33, 97, 56, 83, 49, 121, 114, 13, 53, 78, 111, 55, 73, 77, 89, 92, 80, 100, 123, 71, 0, 47, 42, 19, 86, 60, 4, 32, 39, 107, 27, 59, 93, 43, 72, 58, 88, 14, 69, 54, 91, 70, 7, 2, 51, 20, 17, 30, 75, 22, 45, 5, 8, 25, 57, 68, 40, 10, 37, 12, 9, 16, 24, 15, 41, 31, 28, 26, 44, 48, 50, 18]
private def price124 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget124 : PLift (gapBudget 124 price124 = 1378) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons124 : PLift (couponTotal (gaps 124 price124) 1 15 = 1924) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances124 : PLift (pop 15 (rowsMask (coords 124 perm124) 0) = 3354) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board124 : PriceWitness 124 := by
  apply certify (n := 124) perm124 price124 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget124.down,coupons124.down,distances124.down]
  decide

private def perm125 : List ℕ := [114, 47, 110, 83, 9, 62, 8, 61, 17, 0, 29, 1, 36, 26, 84, 23, 58, 63, 88, 60, 30, 108, 71, 10, 64, 2, 5, 19, 124, 20, 34, 22, 55, 11, 14, 31, 16, 65, 7, 93, 6, 18, 37, 115, 56, 44, 46, 66, 103, 74, 50, 51, 32, 52, 24, 3, 28, 81, 49, 92, 40, 48, 33, 97, 70, 38, 41, 12, 68, 67, 25, 21, 72, 13, 105, 99, 96, 121, 90, 118, 78, 120, 79, 27, 123, 53, 94, 73, 82, 98, 59, 107, 39, 69, 113, 101, 111, 117, 54, 42, 85, 104, 102, 100, 15, 122, 116, 57, 77, 109, 4, 45, 112, 106, 95, 87, 80, 91, 76, 119, 86, 89, 35, 75, 43]
private def price125 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget125 : PLift (gapBudget 125 price125 = 1378) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons125 : PLift (couponTotal (gaps 125 price125) 1 15 = 1978) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances125 : PLift (pop 15 (rowsMask (coords 125 perm125) 0) = 3395) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board125 : PriceWitness 125 := by
  apply certify (n := 125) perm125 price125 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget125.down,coupons125.down,distances125.down]
  decide

private def perm126 : List ℕ := [29, 120, 67, 40, 36, 84, 112, 44, 14, 19, 78, 12, 62, 32, 57, 16, 123, 82, 104, 21, 15, 48, 108, 25, 30, 86, 17, 34, 0, 115, 26, 58, 7, 6, 91, 106, 10, 52, 20, 33, 85, 13, 8, 3, 5, 122, 1, 111, 47, 43, 18, 59, 92, 37, 103, 53, 41, 4, 64, 49, 31, 50, 27, 51, 75, 110, 72, 69, 89, 28, 38, 35, 46, 54, 79, 94, 68, 63, 55, 24, 125, 39, 56, 71, 9, 23, 107, 61, 22, 95, 114, 101, 90, 83, 98, 76, 87, 93, 11, 121, 42, 116, 81, 2, 117, 74, 45, 66, 118, 102, 109, 88, 113, 73, 97, 119, 105, 99, 100, 124, 96, 60, 80, 77, 65, 70]
private def price126 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget126 : PLift (gapBudget 126 price126 = 1378) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons126 : PLift (couponTotal (gaps 126 price126) 1 15 = 2027) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances126 : PLift (pop 15 (rowsMask (coords 126 perm126) 0) = 3452) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board126 : PriceWitness 126 := by
  apply certify (n := 126) perm126 price126 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget126.down,coupons126.down,distances126.down]
  decide

private def perm127 : List ℕ := [12, 109, 76, 99, 98, 2, 90, 4, 7, 9, 80, 1, 83, 47, 101, 118, 100, 86, 124, 70, 110, 33, 79, 84, 102, 120, 36, 0, 107, 123, 115, 114, 106, 3, 69, 56, 121, 71, 53, 122, 14, 74, 58, 57, 92, 126, 85, 125, 91, 88, 119, 77, 72, 78, 19, 105, 44, 41, 116, 59, 113, 54, 117, 68, 73, 93, 16, 66, 65, 103, 11, 112, 18, 27, 89, 42, 31, 87, 15, 46, 75, 43, 95, 50, 63, 23, 94, 45, 29, 25, 97, 26, 60, 55, 34, 61, 62, 35, 40, 39, 5, 20, 37, 82, 24, 96, 22, 51, 30, 111, 104, 52, 13, 21, 6, 49, 38, 48, 67, 32, 28, 17, 64, 108, 81, 10, 8]
private def price127 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget127 : PLift (gapBudget 127 price127 = 1431) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons127 : PLift (couponTotal (gaps 127 price127) 1 15 = 2027) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances127 : PLift (pop 15 (rowsMask (coords 127 perm127) 0) = 3510) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board127 : PriceWitness 127 := by
  apply certify (n := 127) perm127 price127 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget127.down,coupons127.down,distances127.down]
  decide

private def perm128 : List ℕ := [103, 59, 116, 22, 23, 5, 100, 68, 38, 85, 71, 3, 13, 2, 27, 19, 50, 14, 7, 25, 12, 105, 127, 6, 52, 32, 37, 35, 41, 51, 20, 61, 49, 9, 24, 31, 75, 1, 15, 74, 126, 106, 28, 18, 94, 44, 4, 42, 0, 62, 11, 29, 39, 114, 122, 84, 46, 81, 73, 78, 10, 64, 107, 70, 40, 36, 88, 17, 8, 93, 99, 89, 101, 124, 108, 54, 123, 56, 67, 80, 110, 86, 98, 43, 102, 104, 16, 109, 82, 96, 63, 118, 45, 53, 21, 47, 95, 111, 77, 112, 69, 125, 58, 119, 83, 26, 117, 90, 33, 76, 120, 60, 55, 30, 72, 57, 115, 97, 91, 65, 34, 92, 79, 121, 48, 113, 87, 66]
private def price128 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget128 : PLift (gapBudget 128 price128 = 1225) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons128 : PLift (couponTotal (gaps 128 price128) 1 15 = 2298) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances128 : PLift (pop 15 (rowsMask (coords 128 perm128) 0) = 3556) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board128 : PriceWitness 128 := by
  apply certify (n := 128) perm128 price128 1 15 rfl rfl (by decide) rfl (by decide)
  rw [budget128.down,coupons128.down,distances128.down]
  decide

private def perm129 : List ℕ := [11, 16, 27, 10, 37, 31, 59, 9, 12, 5, 3, 8, 93, 28, 106, 23, 36, 34, 48, 0, 17, 95, 126, 33, 98, 1, 64, 38, 30, 116, 26, 90, 108, 88, 29, 47, 46, 53, 44, 75, 115, 25, 101, 35, 32, 52, 56, 4, 41, 61, 18, 51, 24, 21, 57, 69, 20, 68, 15, 103, 19, 45, 122, 62, 112, 110, 109, 54, 42, 76, 60, 85, 65, 63, 50, 99, 118, 102, 6, 89, 66, 73, 120, 119, 121, 128, 105, 40, 55, 14, 124, 94, 125, 113, 114, 86, 100, 91, 49, 78, 107, 2, 71, 117, 77, 104, 58, 79, 74, 87, 111, 39, 67, 81, 13, 80, 97, 127, 123, 7, 92, 43, 96, 83, 84, 22, 72, 70, 82]
private def price129 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget129 : PLift (gapBudget 129 price129 = 1225) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons129 : PLift (couponTotal (gaps 129 price129) 1 16 = 2349) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances129 : PLift (pop 16 (rowsMask (coords 129 perm129) 0) = 3602) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board129 : PriceWitness 129 := by
  apply certify (n := 129) perm129 price129 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget129.down,coupons129.down,distances129.down]
  decide

private def perm130 : List ℕ := [94, 51, 4, 95, 121, 74, 47, 21, 20, 22, 53, 14, 35, 6, 5, 2, 0, 105, 1, 8, 23, 36, 17, 62, 3, 116, 15, 44, 24, 37, 50, 108, 31, 11, 63, 10, 52, 54, 46, 13, 18, 66, 28, 102, 83, 25, 114, 16, 127, 33, 99, 61, 29, 40, 113, 38, 55, 91, 70, 65, 124, 110, 81, 79, 68, 59, 32, 125, 7, 109, 101, 30, 93, 58, 43, 78, 12, 19, 82, 39, 34, 126, 45, 97, 77, 107, 118, 100, 57, 92, 87, 41, 64, 103, 111, 86, 60, 96, 73, 56, 72, 75, 128, 120, 123, 98, 106, 112, 80, 67, 115, 119, 42, 76, 84, 90, 27, 71, 26, 129, 117, 85, 88, 49, 69, 9, 104, 48, 89, 122]
private def price130 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget130 : PLift (gapBudget 130 price130 = 1275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons130 : PLift (couponTotal (gaps 130 price130) 1 16 = 2349) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances130 : PLift (pop 16 (rowsMask (coords 130 perm130) 0) = 3660) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board130 : PriceWitness 130 := by
  apply certify (n := 130) perm130 price130 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget130.down,coupons130.down,distances130.down]
  decide

private def perm131 : List ℕ := [59, 39, 38, 55, 5, 52, 66, 35, 104, 88, 34, 14, 24, 32, 126, 89, 30, 18, 29, 116, 27, 98, 8, 6, 10, 3, 36, 42, 114, 108, 19, 113, 47, 53, 17, 25, 1, 31, 64, 43, 51, 23, 46, 13, 49, 124, 0, 12, 109, 67, 15, 16, 48, 70, 44, 62, 72, 50, 11, 101, 37, 63, 105, 45, 69, 122, 92, 85, 41, 79, 81, 9, 90, 60, 115, 75, 95, 112, 22, 91, 58, 61, 87, 26, 103, 100, 28, 33, 57, 120, 20, 107, 4, 123, 7, 130, 93, 125, 21, 99, 86, 73, 2, 54, 111, 40, 102, 76, 96, 78, 71, 119, 80, 77, 94, 84, 106, 127, 118, 121, 117, 128, 110, 97, 82, 129, 74, 56, 83, 68, 65]
private def price131 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget131 : PLift (gapBudget 131 price131 = 1275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons131 : PLift (couponTotal (gaps 131 price131) 1 16 = 2413) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances131 : PLift (pop 16 (rowsMask (coords 131 perm131) 0) = 3725) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board131 : PriceWitness 131 := by
  apply certify (n := 131) perm131 price131 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget131.down,coupons131.down,distances131.down]
  decide

private def perm132 : List ℕ := [92, 37, 69, 48, 52, 1, 62, 121, 95, 122, 57, 113, 28, 65, 21, 56, 98, 81, 123, 99, 127, 115, 22, 88, 90, 72, 126, 109, 103, 77, 114, 86, 89, 68, 116, 125, 107, 16, 106, 94, 79, 63, 34, 110, 100, 128, 131, 45, 118, 102, 80, 42, 74, 124, 83, 75, 91, 104, 46, 24, 85, 64, 60, 76, 18, 129, 108, 32, 59, 33, 51, 31, 26, 44, 29, 27, 53, 11, 120, 119, 5, 82, 12, 36, 61, 71, 50, 112, 9, 23, 10, 58, 93, 87, 97, 39, 38, 47, 111, 15, 54, 73, 2, 78, 19, 70, 4, 105, 55, 3, 101, 14, 7, 84, 49, 43, 96, 17, 130, 40, 13, 30, 0, 8, 6, 41, 66, 67, 35, 117, 20, 25]
private def price132 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget132 : PLift (gapBudget 132 price132 = 1326) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons132 : PLift (couponTotal (gaps 132 price132) 1 16 = 2413) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances132 : PLift (pop 16 (rowsMask (coords 132 perm132) 0) = 3774) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board132 : PriceWitness 132 := by
  apply certify (n := 132) perm132 price132 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget132.down,coupons132.down,distances132.down]
  decide

private def perm133 : List ℕ := [108, 59, 107, 87, 100, 3, 130, 72, 63, 127, 56, 97, 124, 23, 118, 117, 7, 116, 85, 95, 113, 62, 106, 79, 55, 122, 132, 64, 114, 91, 70, 89, 30, 98, 125, 128, 65, 126, 102, 1, 29, 129, 90, 78, 18, 93, 115, 11, 104, 16, 86, 41, 61, 123, 82, 81, 46, 45, 109, 53, 76, 2, 83, 69, 101, 54, 51, 43, 31, 119, 92, 103, 14, 96, 120, 66, 22, 32, 110, 88, 67, 38, 9, 112, 27, 40, 0, 44, 71, 8, 84, 57, 131, 21, 5, 17, 49, 58, 15, 4, 36, 6, 28, 34, 77, 42, 25, 13, 80, 47, 35, 37, 73, 111, 74, 121, 33, 105, 52, 48, 12, 68, 24, 39, 99, 94, 10, 75, 50, 20, 60, 26, 19]
private def price133 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget133 : PLift (gapBudget 133 price133 = 1326) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons133 : PLift (couponTotal (gaps 133 price133) 1 16 = 2470) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances133 : PLift (pop 16 (rowsMask (coords 133 perm133) 0) = 3819) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board133 : PriceWitness 133 := by
  apply certify (n := 133) perm133 price133 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget133.down,coupons133.down,distances133.down]
  decide

private def perm134 : List ℕ := [117, 101, 84, 110, 121, 25, 33, 102, 128, 127, 11, 103, 131, 90, 120, 91, 8, 122, 9, 0, 104, 89, 107, 78, 58, 34, 48, 132, 125, 130, 79, 112, 109, 56, 94, 71, 57, 123, 13, 100, 129, 32, 22, 60, 99, 124, 51, 40, 44, 118, 47, 119, 72, 88, 10, 81, 45, 92, 31, 96, 114, 126, 77, 42, 80, 115, 133, 95, 59, 83, 87, 113, 63, 86, 46, 74, 85, 2, 75, 26, 53, 82, 67, 27, 50, 18, 108, 76, 70, 37, 23, 97, 39, 35, 4, 5, 17, 93, 41, 29, 14, 98, 64, 12, 1, 28, 61, 43, 24, 15, 69, 30, 7, 38, 73, 105, 52, 6, 111, 16, 3, 21, 65, 106, 55, 68, 36, 116, 20, 54, 62, 49, 19, 66]
private def price134 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget134 : PLift (gapBudget 134 price134 = 1326) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons134 : PLift (couponTotal (gaps 134 price134) 1 16 = 2525) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances134 : PLift (pop 16 (rowsMask (coords 134 perm134) 0) = 3872) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board134 : PriceWitness 134 := by
  apply certify (n := 134) perm134 price134 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget134.down,coupons134.down,distances134.down]
  decide

private def perm135 : List ℕ := [14, 10, 112, 93, 125, 36, 118, 40, 15, 68, 123, 133, 28, 22, 117, 9, 24, 115, 38, 66, 23, 120, 35, 78, 51, 21, 4, 31, 25, 19, 3, 26, 16, 76, 52, 122, 6, 18, 128, 67, 29, 80, 11, 86, 49, 17, 108, 82, 1, 42, 13, 5, 71, 104, 43, 33, 79, 7, 63, 84, 32, 95, 70, 109, 134, 37, 34, 39, 113, 74, 59, 50, 48, 87, 47, 30, 126, 121, 105, 2, 94, 75, 83, 110, 88, 72, 98, 61, 8, 58, 55, 100, 92, 60, 90, 81, 107, 114, 130, 77, 85, 27, 91, 127, 0, 131, 41, 102, 56, 53, 111, 116, 119, 46, 12, 20, 129, 64, 54, 97, 73, 124, 44, 101, 132, 106, 45, 69, 99, 103, 89, 62, 65, 96, 57]
private def price135 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget135 : PLift (gapBudget 135 price135 = 1378) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons135 : PLift (couponTotal (gaps 135 price135) 1 16 = 2525) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances135 : PLift (pop 16 (rowsMask (coords 135 perm135) 0) = 3917) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board135 : PriceWitness 135 := by
  apply certify (n := 135) perm135 price135 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget135.down,coupons135.down,distances135.down]
  decide

private def perm136 : List ℕ := [84, 7, 127, 118, 86, 40, 117, 133, 74, 89, 111, 92, 110, 1, 62, 45, 61, 105, 135, 106, 132, 108, 95, 87, 78, 73, 100, 57, 16, 98, 126, 107, 131, 130, 71, 13, 27, 115, 124, 83, 8, 80, 63, 2, 37, 69, 96, 5, 122, 91, 134, 90, 64, 97, 3, 104, 79, 67, 119, 68, 102, 123, 56, 6, 11, 81, 66, 129, 113, 72, 88, 14, 103, 51, 33, 82, 76, 101, 116, 114, 94, 41, 120, 15, 28, 0, 121, 9, 50, 109, 31, 58, 21, 99, 48, 10, 26, 65, 44, 55, 112, 59, 43, 54, 60, 128, 34, 22, 125, 30, 77, 20, 85, 38, 35, 17, 29, 36, 23, 24, 46, 53, 93, 12, 47, 75, 4, 42, 32, 70, 52, 39, 18, 25, 49, 19]
private def price136 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget136 : PLift (gapBudget 136 price136 = 1378) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons136 : PLift (couponTotal (gaps 136 price136) 1 16 = 2579) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances136 : PLift (pop 16 (rowsMask (coords 136 perm136) 0) = 3983) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board136 : PriceWitness 136 := by
  apply certify (n := 136) perm136 price136 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget136.down,coupons136.down,distances136.down]
  decide

private def perm137 : List ℕ := [79, 58, 128, 48, 98, 112, 123, 25, 68, 106, 33, 99, 64, 76, 120, 60, 117, 90, 0, 50, 104, 44, 57, 109, 132, 67, 87, 5, 107, 119, 103, 59, 129, 61, 102, 101, 66, 82, 125, 135, 62, 63, 105, 114, 89, 115, 124, 122, 85, 24, 91, 56, 51, 74, 95, 75, 19, 134, 38, 70, 130, 71, 131, 80, 116, 126, 113, 136, 73, 46, 34, 52, 72, 1, 26, 97, 121, 110, 93, 118, 81, 127, 22, 13, 84, 43, 83, 96, 78, 36, 18, 2, 14, 30, 47, 17, 40, 88, 49, 42, 6, 108, 35, 94, 20, 86, 55, 77, 12, 4, 133, 54, 3, 23, 28, 69, 65, 8, 41, 27, 21, 16, 9, 29, 31, 7, 11, 37, 45, 53, 111, 10, 92, 39, 32, 15, 100]
private def price137 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget137 : PLift (gapBudget 137 price137 = 1431) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons137 : PLift (couponTotal (gaps 137 price137) 1 16 = 2579) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances137 : PLift (pop 16 (rowsMask (coords 137 perm137) 0) = 4051) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board137 : PriceWitness 137 := by
  apply certify (n := 137) perm137 price137 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget137.down,coupons137.down,distances137.down]
  decide

private def perm138 : List ℕ := [132, 81, 107, 72, 75, 71, 115, 112, 80, 100, 127, 134, 0, 120, 106, 101, 119, 137, 135, 125, 128, 93, 15, 60, 56, 44, 47, 111, 102, 110, 103, 130, 88, 79, 114, 121, 38, 31, 122, 91, 77, 41, 116, 124, 64, 84, 27, 23, 108, 74, 45, 69, 22, 33, 39, 59, 17, 126, 35, 21, 95, 48, 55, 87, 9, 65, 61, 113, 105, 46, 18, 7, 6, 117, 86, 25, 58, 90, 54, 129, 57, 92, 66, 36, 99, 2, 82, 37, 96, 73, 123, 62, 133, 16, 104, 29, 10, 83, 4, 26, 8, 1, 63, 97, 70, 40, 3, 19, 76, 5, 85, 12, 67, 52, 94, 50, 42, 53, 24, 11, 43, 89, 13, 49, 28, 109, 78, 14, 20, 118, 98, 32, 68, 51, 30, 34, 131, 136]
private def price138 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget138 : PLift (gapBudget 138 price138 = 1431) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons138 : PLift (couponTotal (gaps 138 price138) 1 16 = 2641) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances138 : PLift (pop 16 (rowsMask (coords 138 perm138) 0) = 4095) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board138 : PriceWitness 138 := by
  apply certify (n := 138) perm138 price138 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget138.down,coupons138.down,distances138.down]
  decide

private def perm139 : List ℕ := [76, 122, 123, 91, 114, 126, 52, 92, 98, 109, 115, 102, 85, 111, 20, 117, 108, 53, 82, 120, 59, 72, 57, 6, 28, 24, 87, 93, 137, 124, 66, 88, 2, 54, 80, 104, 83, 125, 107, 106, 77, 105, 47, 132, 101, 49, 89, 86, 41, 94, 119, 135, 81, 25, 63, 70, 39, 138, 127, 95, 129, 99, 133, 103, 61, 43, 121, 62, 19, 58, 116, 71, 40, 73, 12, 30, 131, 110, 56, 65, 50, 38, 96, 42, 11, 10, 118, 31, 29, 130, 134, 32, 128, 74, 45, 60, 21, 68, 36, 55, 9, 17, 16, 79, 112, 97, 51, 64, 100, 33, 1, 48, 8, 22, 15, 18, 75, 4, 84, 90, 23, 13, 46, 0, 136, 44, 78, 26, 113, 37, 5, 35, 67, 69, 34, 14, 27, 3, 7]
private def price139 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget139 : PLift (gapBudget 139 price139 = 1431) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons139 : PLift (couponTotal (gaps 139 price139) 1 16 = 2704) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances139 : PLift (pop 16 (rowsMask (coords 139 perm139) 0) = 4147) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board139 : PriceWitness 139 := by
  apply certify (n := 139) perm139 price139 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget139.down,coupons139.down,distances139.down]
  decide

private def perm140 : List ℕ := [33, 85, 65, 120, 36, 104, 89, 123, 61, 71, 14, 27, 110, 114, 113, 136, 121, 42, 130, 54, 47, 125, 99, 126, 86, 92, 137, 134, 118, 109, 59, 102, 132, 124, 119, 139, 116, 35, 57, 73, 100, 138, 66, 96, 64, 53, 122, 29, 103, 106, 127, 30, 111, 79, 133, 107, 1, 74, 108, 98, 128, 60, 75, 43, 129, 88, 80, 91, 2, 63, 12, 48, 67, 24, 101, 83, 51, 105, 25, 56, 78, 112, 131, 28, 93, 18, 0, 94, 39, 117, 26, 21, 58, 15, 37, 23, 4, 8, 82, 87, 40, 52, 38, 50, 84, 17, 55, 34, 62, 9, 16, 95, 81, 32, 77, 11, 44, 49, 69, 10, 6, 135, 19, 20, 97, 46, 13, 7, 45, 90, 31, 3, 41, 5, 72, 115, 76, 70, 68, 22]
private def price140 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget140 : PLift (gapBudget 140 price140 = 1485) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons140 : PLift (couponTotal (gaps 140 price140) 1 16 = 2704) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances140 : PLift (pop 16 (rowsMask (coords 140 perm140) 0) = 4210) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board140 : PriceWitness 140 := by
  apply certify (n := 140) perm140 price140 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget140.down,coupons140.down,distances140.down]
  decide

private def perm141 : List ℕ := [103, 118, 107, 138, 137, 101, 9, 120, 94, 129, 119, 124, 122, 117, 135, 108, 55, 26, 109, 85, 62, 113, 104, 6, 49, 123, 116, 114, 28, 13, 102, 99, 100, 90, 133, 60, 131, 33, 61, 125, 89, 121, 95, 115, 96, 84, 127, 1, 51, 110, 105, 24, 111, 132, 78, 16, 10, 71, 130, 98, 54, 57, 83, 50, 73, 77, 47, 30, 40, 106, 88, 126, 93, 97, 69, 11, 92, 42, 48, 19, 0, 75, 8, 81, 46, 76, 65, 35, 136, 72, 134, 17, 56, 66, 140, 12, 37, 64, 3, 79, 39, 70, 32, 86, 58, 68, 43, 67, 139, 74, 4, 5, 18, 45, 87, 36, 14, 20, 2, 41, 25, 82, 7, 38, 128, 44, 22, 27, 29, 15, 53, 21, 59, 52, 91, 23, 31, 34, 80, 112, 63]
private def price141 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget141 : PLift (gapBudget 141 price141 = 1485) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons141 : PLift (couponTotal (gaps 141 price141) 1 16 = 2764) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances141 : PLift (pop 16 (rowsMask (coords 141 perm141) 0) = 4261) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board141 : PriceWitness 141 := by
  apply certify (n := 141) perm141 price141 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget141.down,coupons141.down,distances141.down]
  decide

private def perm142 : List ℕ := [112, 86, 109, 135, 130, 125, 91, 141, 129, 30, 8, 23, 113, 106, 128, 111, 124, 126, 104, 123, 98, 51, 34, 42, 103, 19, 75, 138, 108, 105, 97, 94, 40, 88, 9, 96, 137, 47, 12, 121, 87, 48, 114, 139, 117, 28, 110, 79, 136, 132, 99, 64, 83, 131, 24, 17, 77, 36, 73, 140, 120, 63, 134, 35, 20, 127, 41, 69, 50, 101, 70, 72, 118, 37, 133, 81, 26, 93, 95, 71, 18, 4, 74, 78, 55, 116, 107, 57, 3, 2, 16, 5, 90, 49, 1, 76, 14, 68, 10, 92, 82, 61, 80, 119, 32, 85, 45, 54, 53, 31, 21, 38, 115, 39, 13, 84, 58, 25, 15, 66, 46, 59, 44, 52, 29, 33, 27, 100, 60, 56, 0, 6, 7, 11, 62, 89, 102, 122, 43, 22, 67, 65]
private def price142 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget142 : PLift (gapBudget 142 price142 = 1540) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons142 : PLift (couponTotal (gaps 142 price142) 1 16 = 2764) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances142 : PLift (pop 16 (rowsMask (coords 142 perm142) 0) = 4312) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board142 : PriceWitness 142 := by
  apply certify (n := 142) perm142 price142 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget142.down,coupons142.down,distances142.down]
  decide

private def perm143 : List ℕ := [140, 97, 80, 116, 35, 106, 104, 111, 102, 120, 115, 93, 86, 107, 88, 123, 46, 99, 118, 103, 100, 95, 59, 61, 45, 70, 128, 126, 105, 113, 138, 139, 52, 68, 101, 92, 83, 25, 125, 136, 3, 134, 137, 79, 42, 73, 121, 72, 51, 27, 109, 94, 66, 98, 65, 11, 21, 127, 133, 110, 89, 82, 50, 43, 141, 30, 47, 54, 77, 58, 81, 91, 8, 20, 75, 124, 38, 2, 13, 34, 122, 0, 56, 17, 26, 62, 119, 96, 55, 132, 74, 18, 24, 64, 76, 44, 71, 117, 7, 19, 37, 112, 28, 69, 6, 84, 67, 31, 90, 9, 40, 60, 33, 32, 114, 142, 5, 63, 1, 108, 36, 10, 53, 14, 131, 39, 78, 129, 22, 4, 49, 12, 23, 130, 29, 16, 48, 41, 87, 135, 15, 85, 57]
private def price143 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget143 : PLift (gapBudget 143 price143 = 1540) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons143 : PLift (couponTotal (gaps 143 price143) 1 16 = 2825) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances143 : PLift (pop 16 (rowsMask (coords 143 perm143) 0) = 4379) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board143 : PriceWitness 143 := by
  apply certify (n := 143) perm143 price143 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget143.down,coupons143.down,distances143.down]
  decide

private def perm144 : List ℕ := [59, 25, 7, 101, 90, 51, 71, 110, 26, 136, 35, 13, 73, 128, 102, 134, 85, 29, 24, 106, 119, 98, 120, 27, 39, 141, 122, 133, 72, 140, 124, 111, 99, 16, 137, 76, 56, 129, 109, 80, 94, 30, 138, 117, 115, 127, 22, 46, 69, 105, 10, 132, 77, 112, 43, 41, 57, 125, 97, 86, 81, 131, 89, 79, 121, 66, 44, 88, 58, 100, 104, 123, 63, 95, 75, 103, 116, 64, 65, 92, 91, 53, 130, 135, 48, 108, 93, 143, 49, 8, 114, 50, 113, 84, 6, 126, 87, 36, 11, 67, 21, 74, 83, 142, 37, 52, 54, 42, 34, 38, 33, 0, 15, 28, 60, 32, 47, 68, 19, 3, 1, 20, 139, 78, 5, 82, 96, 62, 70, 4, 61, 118, 40, 23, 17, 55, 14, 18, 9, 45, 107, 2, 12, 31]
private def price144 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget144 : PLift (gapBudget 144 price144 = 1540) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons144 : PLift (couponTotal (gaps 144 price144) 1 16 = 2884) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances144 : PLift (pop 16 (rowsMask (coords 144 perm144) 0) = 4426) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board144 : PriceWitness 144 := by
  apply certify (n := 144) perm144 price144 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget144.down,coupons144.down,distances144.down]
  decide

private def perm145 : List ℕ := [118, 129, 125, 55, 14, 108, 84, 134, 97, 89, 85, 25, 66, 38, 80, 113, 99, 104, 24, 46, 141, 65, 139, 110, 44, 117, 63, 87, 42, 78, 112, 142, 122, 101, 111, 121, 137, 73, 75, 102, 68, 33, 91, 45, 32, 116, 39, 72, 61, 126, 128, 90, 103, 131, 60, 58, 107, 138, 70, 76, 98, 127, 62, 77, 106, 115, 123, 109, 47, 105, 88, 69, 15, 56, 51, 41, 95, 120, 83, 82, 17, 130, 93, 29, 96, 43, 26, 140, 37, 27, 2, 67, 79, 20, 59, 35, 100, 133, 136, 21, 132, 19, 64, 49, 52, 143, 3, 81, 71, 5, 23, 13, 124, 86, 57, 54, 1, 94, 92, 7, 114, 74, 30, 16, 22, 18, 119, 34, 9, 12, 0, 6, 50, 10, 144, 40, 48, 135, 28, 4, 11, 36, 31, 8, 53]
private def price145 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget145 : PLift (gapBudget 145 price145 = 1596) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons145 : PLift (couponTotal (gaps 145 price145) 1 16 = 2884) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances145 : PLift (pop 16 (rowsMask (coords 145 perm145) 0) = 4499) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board145 : PriceWitness 145 := by
  apply certify (n := 145) perm145 price145 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget145.down,coupons145.down,distances145.down]
  decide

private def perm146 : List ℕ := [63, 38, 26, 33, 75, 56, 143, 46, 67, 76, 64, 18, 15, 100, 34, 43, 128, 5, 114, 115, 144, 21, 73, 47, 79, 59, 6, 62, 32, 107, 16, 69, 7, 25, 51, 1, 8, 82, 30, 68, 45, 23, 35, 41, 3, 39, 86, 4, 17, 139, 106, 12, 29, 36, 58, 94, 2, 19, 24, 72, 108, 109, 42, 112, 31, 0, 120, 116, 83, 14, 84, 61, 22, 104, 131, 105, 119, 9, 57, 50, 92, 10, 81, 52, 55, 137, 60, 121, 88, 90, 66, 85, 53, 98, 136, 44, 87, 54, 103, 102, 113, 11, 111, 89, 96, 99, 37, 71, 132, 78, 127, 135, 126, 117, 125, 65, 129, 97, 140, 134, 145, 49, 138, 124, 118, 27, 133, 28, 95, 123, 77, 20, 142, 110, 70, 74, 130, 141, 91, 122, 93, 48, 40, 101, 13, 80]
private def price146 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget146 : PLift (gapBudget 146 price146 = 1596) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons146 : PLift (couponTotal (gaps 146 price146) 1 16 = 2940) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances146 : PLift (pop 16 (rowsMask (coords 146 perm146) 0) = 4539) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board146 : PriceWitness 146 := by
  apply certify (n := 146) perm146 price146 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget146.down,coupons146.down,distances146.down]
  decide

private def perm147 : List ℕ := [15, 35, 146, 1, 24, 54, 118, 49, 46, 16, 61, 65, 13, 12, 29, 100, 83, 131, 40, 67, 103, 7, 11, 119, 90, 23, 8, 133, 101, 10, 48, 33, 4, 5, 3, 19, 97, 32, 51, 70, 28, 63, 26, 106, 76, 38, 88, 31, 71, 52, 43, 94, 132, 44, 80, 9, 91, 41, 84, 73, 109, 69, 145, 2, 102, 122, 39, 56, 58, 22, 78, 125, 17, 138, 114, 110, 57, 66, 47, 30, 64, 111, 124, 37, 105, 21, 62, 98, 137, 18, 89, 142, 93, 75, 34, 59, 128, 117, 121, 68, 113, 134, 72, 45, 42, 86, 82, 143, 107, 96, 126, 25, 81, 55, 27, 127, 141, 139, 123, 50, 130, 112, 95, 116, 99, 36, 136, 120, 60, 79, 144, 135, 85, 0, 87, 74, 115, 104, 20, 6, 92, 14, 129, 140, 53, 108, 77]
private def price147 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget147 : PLift (gapBudget 147 price147 = 3647) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons147 : PLift (couponTotal (gaps 147 price147) 2 16 = 5501) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances147 : PLift (pop 16 (rowsMask (coords 147 perm147) 0) = 4586) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board147 : PriceWitness 147 := by
  apply certify (n := 147) perm147 price147 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget147.down,coupons147.down,distances147.down]
  decide

private def perm148 : List ℕ := [117, 7, 23, 96, 100, 32, 13, 59, 53, 93, 2, 76, 74, 30, 58, 27, 44, 24, 6, 41, 122, 130, 112, 1, 14, 5, 22, 28, 29, 11, 0, 37, 8, 31, 34, 42, 12, 4, 67, 94, 123, 64, 107, 146, 135, 43, 62, 38, 50, 140, 19, 60, 102, 66, 48, 137, 118, 97, 84, 15, 18, 49, 9, 45, 128, 16, 63, 56, 40, 110, 75, 80, 21, 61, 25, 17, 77, 83, 134, 121, 51, 108, 20, 78, 139, 73, 113, 105, 127, 98, 116, 52, 90, 145, 142, 39, 126, 71, 55, 70, 65, 91, 132, 89, 26, 82, 72, 92, 147, 47, 124, 143, 57, 119, 131, 141, 85, 115, 136, 144, 86, 33, 138, 88, 129, 95, 133, 120, 125, 54, 101, 46, 106, 104, 87, 99, 103, 10, 3, 35, 111, 36, 68, 114, 79, 109, 81, 69]
private def price148 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget148 : PLift (gapBudget 148 price148 = 1653) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons148 : PLift (couponTotal (gaps 148 price148) 1 16 = 3009) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances148 : PLift (pop 16 (rowsMask (coords 148 perm148) 0) = 4672) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board148 : PriceWitness 148 := by
  apply certify (n := 148) perm148 price148 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget148.down,coupons148.down,distances148.down]
  decide

private def perm149 : List ℕ := [132, 31, 118, 119, 97, 88, 25, 114, 98, 15, 105, 148, 116, 32, 121, 43, 117, 101, 136, 85, 1, 102, 107, 93, 95, 53, 75, 94, 141, 124, 99, 20, 140, 130, 46, 12, 110, 82, 58, 144, 96, 142, 113, 133, 48, 143, 106, 134, 122, 115, 24, 129, 103, 62, 81, 126, 80, 139, 84, 71, 104, 47, 138, 87, 79, 76, 66, 68, 27, 112, 100, 57, 111, 127, 11, 36, 44, 74, 26, 128, 54, 120, 86, 137, 23, 89, 5, 123, 4, 77, 45, 91, 18, 34, 38, 51, 59, 73, 67, 70, 35, 7, 2, 49, 83, 10, 131, 78, 9, 42, 147, 108, 61, 63, 3, 64, 109, 50, 33, 6, 56, 29, 41, 145, 28, 13, 0, 17, 21, 52, 146, 8, 125, 40, 72, 30, 37, 60, 65, 19, 55, 14, 39, 69, 16, 90, 22, 92, 135]
private def price149 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget149 : PLift (gapBudget 149 price149 = 1653) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons149 : PLift (couponTotal (gaps 149 price149) 1 16 = 3072) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances149 : PLift (pop 16 (rowsMask (coords 149 perm149) 0) = 4736) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board149 : PriceWitness 149 := by
  apply certify (n := 149) perm149 price149 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget149.down,coupons149.down,distances149.down]
  decide

private def perm150 : List ℕ := [35, 104, 106, 34, 114, 131, 87, 111, 143, 45, 18, 120, 9, 44, 101, 93, 138, 132, 128, 96, 73, 42, 107, 97, 117, 105, 94, 64, 28, 109, 90, 71, 53, 108, 86, 140, 10, 130, 125, 57, 123, 136, 135, 146, 81, 113, 137, 122, 147, 37, 145, 77, 92, 148, 79, 141, 98, 100, 99, 116, 56, 6, 1, 62, 69, 149, 118, 11, 110, 88, 129, 119, 103, 142, 0, 15, 75, 112, 127, 48, 133, 70, 68, 76, 54, 124, 67, 80, 41, 51, 7, 61, 13, 66, 121, 21, 33, 72, 82, 144, 134, 74, 17, 55, 95, 36, 83, 58, 85, 59, 46, 23, 63, 20, 91, 12, 89, 43, 115, 19, 52, 14, 24, 60, 38, 32, 8, 22, 78, 29, 5, 27, 65, 31, 2, 126, 49, 139, 25, 16, 4, 40, 3, 26, 30, 50, 39, 84, 102, 47]
private def price150 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget150 : PLift (gapBudget 150 price150 = 1711) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons150 : PLift (couponTotal (gaps 150 price150) 1 16 = 3072) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances150 : PLift (pop 16 (rowsMask (coords 150 perm150) 0) = 4792) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board150 : PriceWitness 150 := by
  apply certify (n := 150) perm150 price150 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget150.down,coupons150.down,distances150.down]
  decide

private def perm151 : List ℕ := [146, 30, 65, 4, 32, 101, 123, 59, 64, 60, 70, 35, 8, 105, 29, 73, 31, 18, 39, 9, 23, 66, 19, 14, 51, 28, 27, 106, 10, 16, 47, 34, 12, 24, 111, 75, 56, 79, 77, 52, 58, 2, 150, 50, 25, 11, 93, 69, 121, 1, 91, 96, 74, 40, 80, 87, 107, 131, 89, 55, 57, 68, 86, 103, 6, 116, 26, 72, 5, 139, 44, 37, 97, 126, 100, 7, 21, 33, 17, 15, 83, 94, 102, 92, 36, 85, 61, 0, 142, 148, 22, 128, 88, 130, 133, 137, 135, 49, 145, 71, 3, 119, 125, 20, 46, 118, 109, 82, 63, 43, 67, 95, 99, 104, 149, 132, 108, 38, 144, 143, 45, 54, 78, 136, 90, 81, 13, 114, 115, 147, 112, 84, 120, 124, 113, 129, 140, 41, 98, 141, 127, 48, 138, 110, 76, 62, 122, 42, 53, 134, 117]
private def price151 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget151 : PLift (gapBudget 151 price151 = 3840) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons151 : PLift (couponTotal (gaps 151 price151) 2 16 = 5802) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances151 : PLift (pop 16 (rowsMask (coords 151 perm151) 0) = 4836) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board151 : PriceWitness 151 := by
  apply certify (n := 151) perm151 price151 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget151.down,coupons151.down,distances151.down]
  decide

private def perm152 : List ℕ := [99, 69, 97, 21, 125, 60, 86, 115, 130, 105, 46, 74, 128, 96, 54, 116, 93, 55, 12, 106, 0, 141, 133, 88, 126, 139, 138, 151, 150, 146, 44, 107, 145, 85, 52, 92, 129, 7, 118, 13, 143, 134, 58, 135, 100, 35, 16, 108, 75, 90, 101, 87, 18, 149, 136, 131, 95, 140, 67, 112, 5, 83, 37, 123, 114, 117, 104, 61, 137, 72, 66, 89, 14, 111, 77, 71, 144, 29, 42, 68, 82, 47, 122, 1, 113, 51, 110, 78, 2, 38, 142, 119, 9, 41, 79, 121, 10, 132, 56, 94, 40, 70, 120, 57, 59, 45, 76, 53, 148, 91, 33, 65, 80, 19, 26, 62, 98, 32, 84, 147, 64, 11, 50, 6, 24, 30, 103, 34, 36, 22, 27, 23, 17, 63, 102, 127, 48, 15, 39, 3, 109, 8, 31, 81, 28, 4, 25, 73, 49, 20, 43, 124]
private def price152 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget152 : PLift (gapBudget 152 price152 = 1711) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons152 : PLift (couponTotal (gaps 152 price152) 1 16 = 3201) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances152 : PLift (pop 16 (rowsMask (coords 152 perm152) 0) = 4927) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board152 : PriceWitness 152 := by
  apply certify (n := 152) perm152 price152 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget152.down,coupons152.down,distances152.down]
  decide

private def perm153 : List ℕ := [84, 148, 51, 72, 139, 127, 140, 136, 101, 117, 120, 69, 118, 121, 88, 145, 112, 50, 12, 132, 137, 108, 124, 134, 113, 79, 109, 53, 146, 40, 150, 58, 111, 116, 141, 0, 144, 87, 82, 125, 107, 115, 104, 27, 130, 56, 96, 36, 89, 133, 19, 128, 10, 70, 129, 99, 110, 45, 3, 90, 68, 75, 131, 52, 142, 59, 147, 63, 74, 114, 100, 143, 67, 138, 1, 102, 151, 44, 149, 80, 122, 32, 97, 20, 62, 37, 48, 22, 33, 66, 4, 43, 5, 93, 135, 98, 26, 152, 6, 29, 86, 9, 103, 60, 39, 64, 54, 7, 11, 34, 38, 55, 49, 21, 71, 83, 85, 95, 57, 46, 73, 105, 91, 47, 126, 13, 14, 78, 123, 35, 41, 106, 28, 15, 42, 94, 2, 119, 65, 77, 8, 23, 25, 92, 17, 76, 81, 24, 18, 31, 16, 30, 61]
private def price153 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget153 : PLift (gapBudget 153 price153 = 3916) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons153 : PLift (couponTotal (gaps 153 price153) 2 16 = 5974) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances153 : PLift (pop 16 (rowsMask (coords 153 perm153) 0) = 4963) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board153 : PriceWitness 153 := by
  apply certify (n := 153) perm153 price153 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget153.down,coupons153.down,distances153.down]
  decide

private def perm154 : List ℕ := [90, 49, 119, 7, 3, 125, 73, 107, 29, 63, 81, 95, 4, 105, 18, 57, 122, 109, 113, 128, 22, 120, 86, 145, 80, 48, 50, 124, 141, 144, 28, 152, 99, 69, 149, 142, 77, 104, 74, 151, 127, 118, 114, 111, 38, 135, 117, 67, 123, 75, 130, 132, 136, 143, 129, 93, 148, 96, 97, 37, 92, 15, 76, 20, 150, 59, 153, 61, 44, 147, 27, 30, 101, 55, 26, 88, 138, 146, 116, 79, 64, 51, 23, 139, 89, 84, 106, 140, 21, 115, 66, 121, 68, 47, 100, 43, 60, 98, 10, 137, 82, 1, 85, 94, 39, 102, 87, 5, 62, 33, 110, 133, 42, 103, 134, 46, 91, 72, 53, 71, 56, 0, 12, 34, 32, 11, 9, 35, 14, 65, 54, 8, 24, 45, 83, 6, 70, 78, 25, 13, 41, 126, 58, 31, 112, 36, 16, 131, 108, 52, 19, 17, 40, 2]
private def price154 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget154 : PLift (gapBudget 154 price154 = 3961) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons154 : PLift (couponTotal (gaps 154 price154) 2 16 = 6052) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances154 : PLift (pop 16 (rowsMask (coords 154 perm154) 0) = 5031) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board154 : PriceWitness 154 := by
  apply certify (n := 154) perm154 price154 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget154.down,coupons154.down,distances154.down]
  decide

private def perm155 : List ℕ := [90, 45, 48, 76, 68, 18, 1, 54, 60, 108, 53, 35, 137, 58, 65, 7, 85, 27, 43, 20, 15, 16, 147, 36, 78, 26, 38, 152, 59, 5, 0, 23, 94, 62, 73, 44, 6, 92, 39, 109, 103, 40, 57, 79, 25, 81, 71, 74, 126, 98, 47, 49, 112, 46, 93, 67, 13, 82, 80, 10, 104, 125, 115, 96, 29, 24, 9, 117, 33, 132, 97, 87, 70, 37, 84, 52, 17, 89, 28, 66, 69, 61, 63, 64, 128, 110, 141, 50, 154, 116, 41, 31, 130, 114, 122, 55, 30, 2, 95, 56, 139, 123, 144, 149, 91, 100, 127, 8, 120, 42, 119, 75, 12, 138, 51, 136, 106, 118, 19, 131, 151, 111, 107, 113, 150, 121, 21, 133, 83, 88, 153, 72, 135, 148, 11, 99, 143, 105, 145, 124, 34, 3, 101, 142, 14, 140, 102, 134, 129, 22, 32, 86, 146, 77, 4]
private def price155 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget155 : PLift (gapBudget 155 price155 = 1830) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons155 : PLift (couponTotal (gaps 155 price155) 1 16 = 3266) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances155 : PLift (pop 16 (rowsMask (coords 155 perm155) 0) = 5097) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board155 : PriceWitness 155 := by
  apply certify (n := 155) perm155 price155 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget155.down,coupons155.down,distances155.down]
  decide

private def perm156 : List ℕ := [115, 47, 99, 51, 147, 41, 121, 34, 48, 46, 88, 42, 27, 44, 45, 37, 35, 89, 59, 110, 80, 118, 11, 10, 12, 135, 90, 25, 38, 57, 6, 134, 76, 54, 81, 23, 146, 68, 66, 17, 98, 7, 132, 26, 16, 28, 108, 36, 53, 33, 102, 5, 92, 60, 32, 65, 40, 70, 39, 67, 86, 15, 107, 30, 101, 29, 55, 136, 74, 95, 49, 1, 87, 73, 127, 103, 56, 93, 91, 154, 83, 52, 50, 117, 62, 145, 139, 61, 77, 104, 97, 22, 43, 96, 143, 13, 112, 116, 123, 79, 19, 105, 120, 111, 64, 75, 82, 8, 152, 141, 31, 3, 142, 126, 94, 106, 124, 130, 113, 72, 18, 125, 84, 128, 14, 24, 78, 58, 153, 2, 122, 144, 131, 100, 133, 20, 21, 155, 138, 85, 151, 109, 140, 148, 69, 71, 0, 149, 137, 119, 150, 129, 4, 63, 114, 9]
private def price156 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget156 : PLift (gapBudget 156 price156 = 4038) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons156 : PLift (couponTotal (gaps 156 price156) 2 16 = 6239) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances156 : PLift (pop 16 (rowsMask (coords 156 perm156) 0) = 5157) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board156 : PriceWitness 156 := by
  apply certify (n := 156) perm156 price156 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget156.down,coupons156.down,distances156.down]
  decide

private def perm157 : List ℕ := [116, 24, 138, 70, 136, 37, 89, 58, 97, 7, 22, 132, 121, 3, 145, 114, 0, 42, 156, 118, 81, 137, 53, 96, 125, 91, 67, 51, 126, 99, 151, 113, 90, 61, 84, 146, 45, 34, 119, 98, 129, 142, 57, 131, 140, 133, 115, 38, 101, 154, 143, 150, 85, 122, 74, 60, 64, 13, 93, 127, 153, 44, 109, 152, 110, 130, 43, 155, 141, 11, 105, 25, 41, 59, 108, 52, 123, 144, 92, 117, 139, 104, 94, 106, 50, 128, 72, 112, 48, 102, 49, 76, 88, 77, 55, 87, 46, 95, 79, 35, 56, 40, 120, 30, 1, 75, 71, 148, 5, 27, 15, 107, 135, 111, 73, 4, 21, 31, 63, 12, 33, 68, 2, 28, 8, 20, 103, 32, 69, 86, 23, 66, 65, 82, 47, 26, 17, 147, 80, 124, 54, 18, 134, 62, 149, 14, 6, 10, 83, 78, 100, 39, 36, 19, 16, 29, 9]
private def price157 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget157 : PLift (gapBudget 157 price157 = 4116) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons157 : PLift (couponTotal (gaps 157 price157) 2 16 = 6291) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances157 : PLift (pop 16 (rowsMask (coords 157 perm157) 0) = 5225) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board157 : PriceWitness 157 := by
  apply certify (n := 157) perm157 price157 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget157.down,coupons157.down,distances157.down]
  decide

private def perm158 : List ℕ := [93, 131, 133, 74, 128, 137, 70, 123, 113, 134, 132, 96, 60, 144, 82, 145, 41, 63, 69, 136, 126, 83, 75, 148, 140, 101, 108, 139, 142, 110, 80, 147, 141, 54, 53, 86, 88, 43, 104, 18, 111, 152, 27, 40, 122, 56, 112, 15, 9, 95, 76, 45, 138, 119, 125, 97, 129, 59, 23, 72, 121, 116, 107, 64, 105, 71, 48, 65, 58, 135, 153, 73, 51, 78, 114, 39, 28, 100, 130, 19, 98, 0, 79, 62, 20, 91, 146, 156, 10, 92, 38, 89, 47, 31, 103, 52, 37, 99, 11, 67, 2, 55, 36, 81, 42, 21, 12, 109, 68, 87, 29, 106, 50, 94, 120, 61, 66, 35, 14, 3, 32, 30, 154, 6, 84, 90, 115, 5, 13, 1, 46, 34, 24, 155, 26, 143, 22, 124, 151, 102, 44, 118, 25, 16, 33, 7, 85, 149, 157, 4, 8, 77, 117, 150, 49, 17, 57, 127]
private def price158 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget158 : PLift (gapBudget 158 price158 = 4162) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons158 : PLift (couponTotal (gaps 158 price158) 2 16 = 6367) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances158 : PLift (pop 16 (rowsMask (coords 158 perm158) 0) = 5296) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board158 : PriceWitness 158 := by
  apply certify (n := 158) perm158 price158 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget158.down,coupons158.down,distances158.down]
  decide

private def perm159 : List ℕ := [119, 90, 45, 22, 9, 23, 79, 141, 87, 40, 157, 32, 114, 44, 17, 37, 38, 57, 113, 46, 35, 30, 42, 7, 8, 2, 111, 74, 5, 103, 142, 80, 39, 11, 118, 28, 81, 20, 16, 55, 88, 121, 53, 64, 27, 60, 69, 112, 49, 41, 26, 127, 67, 34, 85, 75, 109, 21, 4, 50, 129, 144, 82, 3, 104, 56, 131, 47, 86, 14, 110, 138, 12, 158, 43, 73, 71, 48, 1, 101, 65, 54, 51, 31, 36, 0, 25, 61, 63, 117, 29, 58, 6, 147, 77, 72, 91, 100, 106, 97, 18, 120, 92, 132, 19, 96, 83, 66, 123, 24, 99, 116, 70, 89, 150, 13, 151, 95, 52, 102, 134, 137, 115, 68, 148, 78, 133, 140, 130, 143, 153, 98, 122, 125, 154, 105, 15, 156, 124, 84, 139, 108, 33, 136, 59, 76, 93, 62, 149, 94, 135, 152, 155, 146, 10, 107, 126, 145, 128]
private def price159 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget159 : PLift (gapBudget 159 price159 = 4241) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons159 : PLift (couponTotal (gaps 159 price159) 2 16 = 6421) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances159 : PLift (pop 16 (rowsMask (coords 159 perm159) 0) = 5342) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board159 : PriceWitness 159 := by
  apply certify (n := 159) perm159 price159 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget159.down,coupons159.down,distances159.down]
  decide

private def perm160 : List ℕ := [73, 113, 3, 21, 103, 102, 35, 57, 90, 67, 56, 66, 39, 87, 36, 26, 55, 23, 11, 14, 15, 78, 43, 9, 4, 30, 33, 97, 86, 53, 88, 24, 62, 32, 74, 108, 22, 27, 0, 71, 135, 60, 16, 31, 101, 76, 28, 58, 40, 69, 38, 41, 72, 68, 45, 6, 42, 25, 59, 121, 99, 125, 47, 110, 126, 20, 117, 46, 52, 112, 61, 120, 48, 8, 85, 139, 122, 51, 17, 105, 84, 115, 157, 128, 12, 152, 89, 155, 1, 130, 65, 54, 80, 19, 18, 2, 142, 34, 93, 159, 104, 44, 148, 109, 91, 134, 151, 129, 37, 100, 70, 77, 83, 146, 140, 147, 79, 49, 150, 64, 94, 13, 136, 123, 50, 149, 107, 10, 114, 131, 144, 81, 106, 92, 75, 132, 145, 116, 154, 133, 127, 153, 138, 82, 95, 156, 118, 141, 98, 111, 119, 158, 63, 137, 96, 29, 143, 7, 5, 124]
private def price160 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget160 : PLift (gapBudget 160 price160 = 4241) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons160 : PLift (couponTotal (gaps 160 price160) 2 16 = 6554) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances160 : PLift (pop 16 (rowsMask (coords 160 perm160) 0) = 5418) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board160 : PriceWitness 160 := by
  apply certify (n := 160) perm160 price160 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget160.down,coupons160.down,distances160.down]
  decide

private def perm161 : List ℕ := [103, 119, 95, 131, 134, 158, 123, 53, 104, 9, 152, 141, 73, 115, 57, 37, 106, 87, 148, 105, 117, 84, 150, 154, 107, 128, 138, 48, 130, 101, 157, 94, 122, 142, 100, 133, 31, 151, 118, 67, 8, 127, 137, 125, 4, 102, 120, 71, 46, 135, 98, 144, 140, 132, 156, 113, 80, 159, 29, 7, 149, 34, 59, 38, 10, 91, 145, 83, 92, 97, 99, 124, 78, 111, 65, 155, 147, 69, 36, 143, 112, 121, 55, 49, 110, 109, 88, 108, 23, 39, 85, 66, 60, 3, 160, 153, 82, 15, 116, 58, 19, 54, 41, 126, 44, 45, 50, 25, 11, 56, 13, 18, 33, 40, 90, 75, 22, 74, 146, 16, 17, 24, 12, 139, 72, 64, 63, 43, 28, 89, 26, 77, 62, 96, 52, 79, 14, 86, 30, 1, 20, 27, 114, 51, 93, 35, 2, 70, 81, 21, 42, 68, 5, 136, 6, 76, 129, 0, 47, 32, 61]
private def price161 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget161 : PLift (gapBudget 161 price161 = 6684) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons161 : PLift (couponTotal (gaps 161 price161) 3 16 = 9655) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances161 : PLift (pop 16 (rowsMask (coords 161 perm161) 0) = 5460) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board161 : PriceWitness 161 := by
  apply certify (n := 161) perm161 price161 3 16 rfl rfl (by decide) rfl (by decide)
  rw [budget161.down,coupons161.down,distances161.down]
  decide

private def perm162 : List ℕ := [102, 124, 98, 123, 106, 5, 87, 63, 129, 3, 61, 20, 156, 120, 35, 122, 109, 144, 127, 150, 114, 97, 104, 118, 107, 32, 128, 146, 138, 64, 145, 140, 103, 86, 159, 18, 105, 100, 130, 112, 125, 135, 49, 66, 148, 89, 158, 78, 77, 83, 99, 157, 110, 76, 82, 38, 33, 133, 161, 88, 149, 113, 43, 74, 56, 53, 137, 116, 151, 34, 1, 119, 93, 115, 55, 160, 14, 141, 154, 8, 23, 153, 131, 111, 26, 155, 121, 10, 136, 152, 80, 142, 73, 67, 46, 4, 81, 139, 75, 25, 36, 96, 2, 143, 51, 79, 30, 58, 45, 132, 57, 101, 52, 50, 6, 68, 108, 117, 65, 47, 95, 60, 22, 62, 134, 28, 21, 84, 59, 94, 70, 17, 71, 147, 0, 12, 24, 92, 13, 11, 85, 91, 40, 39, 31, 48, 42, 15, 90, 16, 9, 37, 7, 27, 19, 126, 54, 72, 69, 29, 41, 44]
private def price162 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget162 : PLift (gapBudget 162 price162 = 4368) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons162 : PLift (couponTotal (gaps 162 price162) 2 16 = 6683) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances162 : PLift (pop 16 (rowsMask (coords 162 perm162) 0) = 5526) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board162 : PriceWitness 162 := by
  apply certify (n := 162) perm162 price162 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget162.down,coupons162.down,distances162.down]
  decide

private def perm163 : List ℕ := [62, 20, 76, 121, 38, 90, 147, 131, 139, 151, 100, 157, 156, 110, 116, 144, 59, 124, 133, 141, 55, 104, 150, 103, 120, 92, 43, 129, 109, 17, 34, 140, 119, 160, 113, 152, 158, 71, 127, 142, 117, 145, 39, 73, 91, 96, 15, 143, 149, 112, 106, 8, 32, 97, 105, 118, 75, 66, 136, 148, 79, 60, 98, 123, 52, 128, 101, 159, 137, 102, 88, 86, 57, 125, 95, 78, 114, 65, 115, 4, 132, 154, 10, 70, 162, 81, 47, 155, 80, 0, 5, 135, 12, 108, 68, 2, 111, 107, 9, 72, 27, 50, 30, 89, 29, 82, 74, 83, 77, 69, 26, 84, 11, 48, 63, 94, 44, 138, 42, 46, 37, 41, 53, 18, 85, 1, 87, 33, 64, 21, 7, 126, 35, 24, 36, 61, 22, 93, 6, 51, 31, 3, 130, 23, 19, 49, 28, 14, 122, 13, 99, 56, 67, 40, 54, 161, 16, 153, 134, 58, 146, 25, 45]
private def price163 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget163 : PLift (gapBudget 163 price163 = 6878) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons163 : PLift (couponTotal (gaps 163 price163) 3 16 = 9854) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances163 : PLift (pop 16 (rowsMask (coords 163 perm163) 0) = 5590) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board163 : PriceWitness 163 := by
  apply certify (n := 163) perm163 price163 3 16 rfl rfl (by decide) rfl (by decide)
  rw [budget163.down,coupons163.down,distances163.down]
  decide

private def perm164 : List ℕ := [25, 125, 52, 58, 22, 51, 47, 62, 137, 124, 57, 133, 45, 23, 18, 49, 162, 7, 28, 21, 35, 6, 68, 43, 55, 9, 90, 31, 29, 12, 103, 37, 1, 65, 77, 54, 27, 14, 50, 123, 36, 59, 33, 4, 64, 82, 5, 63, 2, 89, 60, 128, 107, 70, 87, 66, 41, 131, 67, 85, 155, 10, 38, 94, 56, 130, 44, 79, 97, 71, 91, 101, 26, 157, 116, 139, 30, 92, 8, 42, 138, 120, 13, 111, 0, 73, 147, 48, 152, 104, 17, 108, 53, 159, 74, 100, 93, 24, 144, 114, 105, 15, 32, 20, 106, 161, 61, 76, 118, 75, 141, 83, 117, 160, 39, 129, 136, 134, 80, 158, 153, 40, 98, 11, 99, 143, 154, 110, 121, 132, 156, 146, 16, 88, 78, 72, 115, 113, 46, 150, 69, 122, 145, 86, 84, 149, 127, 119, 126, 81, 3, 112, 102, 163, 148, 140, 96, 109, 19, 34, 95, 142, 151, 135]
private def price164 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget164 : PLift (gapBudget 164 price164 = 4497) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons164 : PLift (couponTotal (gaps 164 price164) 2 16 = 6818) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances164 : PLift (pop 16 (rowsMask (coords 164 perm164) 0) = 5666) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board164 : PriceWitness 164 := by
  apply certify (n := 164) perm164 price164 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget164.down,coupons164.down,distances164.down]
  decide

private def perm165 : List ℕ := [39, 37, 9, 84, 7, 62, 113, 52, 82, 38, 8, 0, 33, 12, 17, 162, 60, 5, 31, 22, 65, 20, 67, 74, 19, 24, 53, 136, 133, 14, 25, 78, 66, 10, 127, 35, 110, 32, 49, 6, 21, 89, 147, 15, 3, 43, 28, 42, 34, 91, 88, 149, 151, 148, 86, 102, 71, 27, 81, 93, 26, 96, 46, 112, 135, 45, 98, 44, 153, 131, 48, 108, 124, 11, 80, 50, 101, 59, 29, 129, 40, 47, 51, 164, 18, 106, 58, 157, 107, 23, 126, 61, 95, 111, 69, 87, 116, 100, 143, 104, 103, 92, 163, 138, 4, 77, 109, 158, 16, 54, 2, 146, 72, 56, 139, 30, 161, 145, 128, 122, 123, 70, 156, 76, 75, 130, 90, 73, 137, 120, 159, 134, 132, 160, 155, 97, 121, 140, 114, 142, 150, 1, 125, 117, 55, 154, 152, 105, 36, 13, 99, 141, 118, 68, 79, 41, 85, 94, 115, 63, 144, 64, 119, 57, 83]
private def price165 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget165 : PLift (gapBudget 165 price165 = 6967) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons165 : PLift (couponTotal (gaps 165 price165) 3 16 = 10174) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances165 : PLift (pop 16 (rowsMask (coords 165 perm165) 0) = 5724) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board165 : PriceWitness 165 := by
  apply certify (n := 165) perm165 price165 3 16 rfl rfl (by decide) rfl (by decide)
  rw [budget165.down,coupons165.down,distances165.down]
  decide

private def perm166 : List ℕ := [56, 17, 28, 10, 9, 16, 19, 20, 85, 123, 27, 42, 131, 61, 4, 12, 38, 40, 31, 45, 58, 55, 2, 15, 60, 34, 57, 37, 48, 118, 35, 127, 70, 51, 6, 46, 89, 114, 0, 43, 1, 13, 155, 121, 145, 75, 39, 66, 81, 23, 102, 107, 26, 86, 18, 32, 59, 36, 151, 52, 100, 161, 71, 24, 129, 134, 122, 21, 112, 72, 65, 69, 96, 130, 8, 83, 5, 3, 33, 77, 22, 153, 91, 73, 150, 95, 49, 154, 68, 106, 133, 146, 80, 63, 41, 108, 136, 87, 109, 11, 7, 141, 164, 64, 92, 143, 149, 94, 29, 78, 156, 113, 165, 152, 90, 74, 116, 159, 147, 132, 124, 25, 160, 137, 44, 79, 30, 67, 139, 138, 98, 117, 119, 54, 82, 103, 157, 101, 142, 14, 148, 140, 88, 162, 158, 105, 128, 144, 99, 50, 76, 111, 163, 120, 135, 93, 110, 47, 125, 126, 84, 115, 53, 62, 97, 104]
private def price166 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget166 : PLift (gapBudget 166 price166 = 4579) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons166 : PLift (couponTotal (gaps 166 price166) 2 16 = 7002) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances166 : PLift (pop 16 (rowsMask (coords 166 perm166) 0) = 5803) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board166 : PriceWitness 166 := by
  apply certify (n := 166) perm166 price166 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget166.down,coupons166.down,distances166.down]
  decide

private def perm167 : List ℕ := [160, 97, 118, 103, 141, 123, 37, 84, 127, 101, 129, 26, 147, 135, 136, 133, 72, 102, 115, 162, 157, 0, 142, 60, 165, 137, 117, 150, 94, 63, 114, 146, 154, 138, 104, 89, 65, 49, 68, 93, 99, 153, 155, 110, 116, 80, 130, 149, 112, 107, 30, 86, 126, 140, 10, 75, 108, 38, 119, 98, 144, 52, 95, 120, 151, 13, 152, 42, 148, 33, 145, 69, 64, 139, 14, 109, 76, 143, 71, 131, 125, 53, 4, 83, 29, 31, 36, 166, 12, 56, 54, 3, 156, 21, 43, 90, 124, 113, 17, 34, 77, 35, 58, 39, 19, 92, 7, 46, 105, 85, 82, 40, 111, 121, 44, 132, 164, 161, 50, 20, 87, 16, 73, 158, 59, 91, 78, 48, 22, 32, 55, 24, 67, 2, 5, 18, 122, 66, 57, 15, 70, 1, 128, 8, 28, 51, 81, 106, 6, 88, 61, 79, 134, 23, 62, 9, 163, 27, 74, 159, 41, 96, 47, 25, 11, 100, 45]
private def price167 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget167 : PLift (gapBudget 167 price167 = 4662) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons167 : PLift (couponTotal (gaps 167 price167) 2 16 = 7053) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances167 : PLift (pop 16 (rowsMask (coords 167 perm167) 0) = 5864) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board167 : PriceWitness 167 := by
  apply certify (n := 167) perm167 price167 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget167.down,coupons167.down,distances167.down]
  decide

private def perm168 : List ℕ := [5, 110, 118, 14, 137, 70, 111, 72, 136, 158, 105, 125, 48, 65, 124, 31, 141, 155, 129, 43, 36, 68, 106, 132, 144, 134, 94, 133, 159, 107, 77, 109, 154, 135, 121, 138, 40, 102, 108, 83, 99, 45, 122, 160, 87, 38, 100, 163, 116, 117, 97, 126, 153, 86, 84, 28, 167, 66, 161, 74, 152, 89, 128, 166, 61, 57, 79, 156, 130, 142, 16, 56, 123, 73, 4, 55, 52, 30, 143, 88, 95, 147, 148, 164, 76, 63, 49, 71, 9, 50, 85, 131, 114, 103, 46, 41, 90, 59, 120, 20, 69, 127, 19, 21, 37, 119, 67, 146, 80, 113, 139, 29, 10, 33, 157, 64, 81, 101, 93, 25, 75, 22, 27, 23, 53, 11, 82, 2, 32, 17, 115, 60, 7, 47, 112, 8, 58, 15, 162, 151, 78, 0, 44, 150, 140, 1, 91, 98, 42, 39, 18, 13, 104, 54, 145, 3, 34, 96, 26, 35, 149, 62, 6, 92, 24, 12, 51, 165]
private def price168 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget168 : PLift (gapBudget 168 price168 = 7321) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons168 : PLift (couponTotal (gaps 168 price168) 3 16 = 10417) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances168 : PLift (pop 16 (rowsMask (coords 168 perm168) 0) = 5927) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board168 : PriceWitness 168 := by
  apply certify (n := 168) perm168 price168 3 16 rfl rfl (by decide) rfl (by decide)
  rw [budget168.down,coupons168.down,distances168.down]
  decide

private def perm169 : List ℕ := [1, 93, 36, 19, 139, 138, 133, 55, 23, 22, 73, 161, 58, 104, 147, 144, 145, 99, 159, 143, 151, 155, 168, 154, 109, 5, 103, 132, 162, 7, 108, 120, 107, 125, 117, 157, 128, 167, 153, 140, 113, 81, 97, 160, 110, 70, 163, 119, 59, 137, 84, 135, 74, 131, 46, 29, 148, 91, 96, 134, 111, 141, 33, 8, 79, 142, 47, 136, 146, 152, 118, 112, 20, 164, 130, 15, 105, 150, 158, 101, 6, 165, 94, 92, 4, 123, 64, 166, 87, 78, 11, 57, 69, 95, 68, 30, 106, 114, 66, 18, 86, 67, 88, 82, 54, 16, 56, 85, 26, 13, 129, 45, 89, 149, 60, 127, 63, 52, 10, 14, 72, 126, 122, 9, 100, 116, 32, 3, 76, 38, 39, 51, 27, 43, 75, 24, 0, 98, 12, 71, 40, 77, 121, 37, 83, 62, 21, 156, 102, 115, 41, 35, 53, 61, 28, 124, 65, 90, 48, 80, 42, 31, 2, 17, 25, 44, 49, 34, 50]
private def price169 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget169 : PLift (gapBudget 169 price169 = 7321) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons169 : PLift (couponTotal (gaps 169 price169) 3 16 = 10621) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances169 : PLift (pop 16 (rowsMask (coords 169 perm169) 0) = 5985) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board169 : PriceWitness 169 := by
  apply certify (n := 169) perm169 price169 3 16 rfl rfl (by decide) rfl (by decide)
  rw [budget169.down,coupons169.down,distances169.down]
  decide

private def perm170 : List ℕ := [22, 47, 9, 26, 51, 18, 110, 48, 70, 31, 3, 169, 50, 30, 21, 116, 4, 161, 2, 13, 89, 6, 65, 40, 46, 5, 1, 41, 24, 98, 112, 15, 14, 17, 12, 82, 20, 88, 36, 72, 96, 28, 67, 58, 71, 54, 159, 8, 168, 49, 167, 144, 34, 44, 38, 63, 84, 23, 69, 119, 25, 148, 74, 77, 107, 94, 163, 131, 145, 104, 86, 134, 118, 66, 33, 111, 79, 97, 76, 143, 19, 73, 55, 35, 141, 101, 93, 29, 52, 87, 151, 102, 166, 16, 156, 146, 155, 103, 133, 91, 42, 61, 140, 164, 62, 125, 158, 147, 85, 123, 37, 95, 78, 45, 57, 127, 132, 165, 154, 0, 80, 150, 106, 75, 128, 83, 137, 149, 129, 108, 138, 11, 157, 142, 122, 153, 27, 105, 32, 10, 90, 117, 120, 136, 64, 92, 56, 43, 113, 139, 135, 39, 114, 162, 99, 60, 121, 109, 53, 160, 7, 81, 115, 124, 59, 68, 152, 130, 126, 100]
private def price170 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget170 : PLift (gapBudget 170 price170 = 7413) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons170 : PLift (couponTotal (gaps 170 price170) 3 16 = 10736) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances170 : PLift (pop 16 (rowsMask (coords 170 perm170) 0) = 6068) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board170 : PriceWitness 170 := by
  apply certify (n := 170) perm170 price170 3 16 rfl rfl (by decide) rfl (by decide)
  rw [budget170.down,coupons170.down,distances170.down]
  decide

private def perm171 : List ℕ := [138, 43, 143, 130, 88, 114, 142, 123, 166, 46, 144, 108, 148, 146, 89, 149, 155, 136, 118, 132, 164, 41, 107, 11, 117, 104, 102, 145, 61, 120, 124, 84, 95, 162, 127, 74, 170, 76, 126, 139, 159, 97, 96, 163, 165, 40, 141, 80, 16, 168, 70, 131, 125, 156, 10, 87, 158, 100, 111, 121, 137, 47, 24, 93, 91, 1, 51, 66, 86, 140, 119, 73, 32, 8, 79, 169, 122, 60, 78, 90, 14, 33, 72, 161, 152, 109, 35, 45, 62, 85, 65, 101, 52, 151, 3, 153, 129, 56, 26, 19, 39, 31, 92, 99, 53, 9, 58, 103, 150, 34, 23, 63, 18, 0, 75, 98, 105, 157, 67, 25, 27, 59, 115, 82, 12, 135, 106, 94, 83, 29, 54, 48, 147, 20, 30, 21, 4, 69, 6, 13, 81, 22, 42, 57, 167, 38, 128, 37, 116, 154, 133, 5, 112, 28, 113, 36, 64, 71, 55, 68, 15, 50, 7, 134, 2, 160, 110, 77, 49, 44, 17]
private def price171 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget171 : PLift (gapBudget 171 price171 = 7524) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons171 : PLift (couponTotal (gaps 171 price171) 3 16 = 10835) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances171 : PLift (pop 16 (rowsMask (coords 171 perm171) 0) = 6131) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board171 : PriceWitness 171 := by
  apply certify (n := 171) perm171 price171 3 16 rfl rfl (by decide) rfl (by decide)
  rw [budget171.down,coupons171.down,distances171.down]
  decide

private def perm172 : List ℕ := [115, 52, 126, 36, 61, 59, 51, 40, 32, 112, 38, 13, 99, 21, 76, 91, 82, 8, 147, 106, 48, 11, 5, 49, 41, 14, 1, 12, 81, 97, 35, 111, 50, 62, 7, 28, 17, 136, 96, 4, 10, 53, 60, 37, 70, 170, 65, 18, 47, 57, 110, 74, 25, 94, 80, 34, 55, 166, 71, 121, 68, 133, 26, 98, 123, 77, 149, 39, 27, 16, 58, 56, 165, 107, 45, 142, 88, 90, 67, 69, 119, 44, 116, 3, 117, 156, 122, 114, 103, 108, 33, 163, 92, 31, 93, 72, 89, 63, 43, 104, 124, 23, 66, 9, 24, 145, 171, 154, 109, 2, 42, 0, 167, 54, 78, 140, 85, 73, 29, 83, 86, 113, 148, 100, 168, 150, 30, 159, 160, 22, 127, 15, 75, 135, 143, 152, 19, 120, 137, 6, 151, 79, 102, 146, 105, 164, 129, 101, 130, 118, 134, 131, 155, 128, 132, 84, 162, 157, 64, 138, 139, 95, 46, 87, 153, 161, 144, 158, 125, 141, 169, 20]
private def price172 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget172 : PLift (gapBudget 172 price172 = 7617) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons172 : PLift (couponTotal (gaps 172 price172) 3 16 = 10958) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances172 : PLift (pop 16 (rowsMask (coords 172 perm172) 0) = 6194) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board172 : PriceWitness 172 := by
  apply certify (n := 172) perm172 price172 3 16 rfl rfl (by decide) rfl (by decide)
  rw [budget172.down,coupons172.down,distances172.down]
  decide

private def perm173 : List ℕ := [17, 22, 46, 8, 2, 12, 23, 25, 26, 78, 21, 13, 57, 20, 10, 71, 102, 29, 150, 14, 115, 111, 5, 7, 55, 49, 38, 158, 62, 39, 69, 3, 35, 18, 53, 42, 166, 113, 36, 135, 76, 34, 75, 33, 9, 91, 80, 30, 28, 40, 153, 72, 48, 110, 85, 59, 155, 162, 170, 148, 129, 65, 138, 37, 60, 124, 77, 104, 88, 118, 96, 136, 43, 73, 89, 6, 31, 94, 86, 147, 56, 66, 122, 101, 145, 79, 64, 52, 140, 108, 105, 97, 58, 47, 61, 67, 154, 51, 144, 142, 84, 50, 172, 132, 168, 109, 98, 119, 114, 87, 125, 157, 106, 16, 165, 95, 164, 167, 45, 4, 139, 163, 169, 116, 68, 160, 141, 117, 134, 107, 100, 131, 156, 159, 123, 27, 0, 151, 121, 126, 133, 82, 171, 137, 112, 70, 120, 54, 128, 146, 63, 143, 81, 90, 83, 92, 15, 161, 99, 19, 130, 103, 44, 24, 93, 127, 41, 32, 74, 11, 1, 149, 152]
private def price173 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget173 : PLift (gapBudget 173 price173 = 2278) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons173 : PLift (couponTotal (gaps 173 price173) 1 16 = 4026) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances173 : PLift (pop 16 (rowsMask (coords 173 perm173) 0) = 6327) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board173 : PriceWitness 173 := by
  apply certify (n := 173) perm173 price173 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget173.down,coupons173.down,distances173.down]
  decide

private def perm174 : List ℕ := [63, 13, 59, 85, 4, 26, 93, 39, 49, 124, 96, 44, 38, 36, 9, 58, 67, 14, 139, 30, 53, 101, 149, 27, 35, 144, 71, 47, 34, 37, 46, 106, 77, 81, 52, 28, 90, 73, 54, 45, 23, 16, 19, 152, 122, 89, 15, 24, 173, 0, 3, 20, 74, 61, 69, 12, 116, 127, 31, 98, 40, 5, 7, 82, 33, 109, 165, 43, 140, 25, 65, 147, 160, 66, 112, 104, 51, 2, 105, 95, 79, 41, 130, 6, 157, 162, 123, 29, 114, 8, 62, 10, 155, 55, 87, 11, 148, 91, 143, 172, 156, 18, 86, 78, 97, 100, 107, 75, 133, 83, 129, 167, 150, 113, 56, 42, 153, 125, 80, 50, 134, 88, 151, 72, 76, 115, 70, 120, 21, 118, 170, 108, 22, 68, 119, 135, 163, 168, 1, 146, 166, 154, 126, 138, 141, 169, 99, 32, 84, 142, 121, 103, 111, 110, 132, 128, 137, 161, 117, 159, 94, 158, 57, 17, 145, 131, 171, 136, 60, 164, 64, 102, 92, 48]
private def price174 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget174 : PLift (gapBudget 174 price174 = 2278) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons174 : PLift (couponTotal (gaps 174 price174) 1 16 = 4098) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances174 : PLift (pop 16 (rowsMask (coords 174 perm174) 0) = 6401) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board174 : PriceWitness 174 := by
  apply certify (n := 174) perm174 price174 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget174.down,coupons174.down,distances174.down]
  decide

private def perm175 : List ℕ := [73, 119, 122, 50, 140, 150, 89, 92, 145, 125, 51, 84, 137, 81, 154, 164, 170, 108, 105, 111, 129, 141, 157, 126, 165, 134, 123, 153, 173, 166, 156, 72, 97, 115, 142, 159, 139, 57, 13, 94, 38, 161, 64, 88, 162, 148, 110, 158, 99, 87, 114, 35, 103, 85, 152, 83, 133, 143, 41, 23, 149, 112, 121, 36, 131, 91, 22, 146, 151, 106, 136, 66, 79, 120, 147, 174, 96, 58, 16, 10, 101, 75, 102, 118, 43, 107, 124, 11, 46, 104, 3, 135, 21, 26, 113, 62, 78, 39, 65, 69, 163, 42, 144, 56, 59, 8, 109, 14, 71, 86, 55, 48, 60, 93, 130, 127, 45, 9, 61, 7, 1, 5, 116, 168, 15, 77, 138, 74, 6, 171, 40, 132, 155, 12, 20, 70, 2, 31, 4, 68, 76, 100, 24, 52, 32, 53, 67, 17, 0, 160, 95, 82, 19, 27, 172, 28, 49, 90, 47, 54, 33, 18, 25, 98, 30, 80, 128, 34, 169, 29, 117, 63, 44, 37, 167]
private def price175 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget175 : PLift (gapBudget 175 price175 = 2278) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons175 : PLift (couponTotal (gaps 175 price175) 1 16 = 4166) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances175 : PLift (pop 16 (rowsMask (coords 175 perm175) 0) = 6458) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board175 : PriceWitness 175 := by
  apply certify (n := 175) perm175 price175 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget175.down,coupons175.down,distances175.down]
  decide

private def perm176 : List ℕ := [70, 125, 17, 79, 119, 64, 65, 68, 26, 113, 24, 102, 108, 100, 164, 134, 50, 44, 61, 59, 35, 45, 69, 7, 15, 51, 150, 57, 10, 19, 25, 30, 103, 31, 18, 37, 93, 16, 48, 139, 58, 171, 95, 40, 12, 169, 60, 52, 172, 124, 55, 9, 14, 85, 174, 4, 81, 138, 36, 41, 107, 84, 72, 1, 21, 0, 20, 43, 109, 144, 166, 2, 54, 3, 5, 28, 67, 145, 82, 38, 146, 34, 27, 91, 104, 132, 11, 97, 118, 167, 32, 6, 96, 75, 90, 156, 22, 42, 13, 47, 114, 128, 115, 83, 129, 23, 133, 141, 142, 33, 105, 163, 116, 63, 66, 136, 88, 53, 112, 77, 46, 106, 62, 137, 80, 29, 8, 147, 78, 120, 117, 89, 76, 143, 121, 39, 56, 87, 98, 170, 165, 71, 157, 158, 154, 161, 49, 126, 99, 135, 152, 168, 101, 175, 92, 155, 74, 149, 153, 110, 148, 94, 131, 130, 111, 160, 159, 127, 162, 86, 140, 151, 122, 173, 73, 123]
private def price176 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget176 : PLift (gapBudget 176 price176 = 2346) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons176 : PLift (couponTotal (gaps 176 price176) 1 16 = 4166) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances176 : PLift (pop 16 (rowsMask (coords 176 perm176) 0) = 6546) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board176 : PriceWitness 176 := by
  apply certify (n := 176) perm176 price176 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget176.down,coupons176.down,distances176.down]
  decide

private def perm177 : List ℕ := [47, 50, 0, 46, 67, 124, 28, 3, 66, 9, 12, 41, 48, 60, 64, 17, 4, 43, 158, 42, 26, 5, 22, 30, 40, 69, 35, 77, 23, 32, 51, 129, 11, 53, 2, 38, 87, 99, 21, 100, 39, 14, 119, 81, 19, 84, 105, 6, 16, 65, 7, 118, 128, 63, 1, 59, 52, 95, 148, 86, 104, 123, 72, 20, 61, 136, 171, 150, 102, 174, 55, 115, 96, 68, 24, 116, 135, 155, 112, 91, 89, 33, 144, 56, 146, 15, 161, 74, 31, 80, 44, 142, 94, 152, 141, 76, 36, 162, 71, 58, 85, 166, 172, 113, 79, 108, 8, 57, 159, 49, 25, 122, 109, 154, 10, 131, 132, 138, 13, 126, 97, 92, 130, 167, 18, 103, 163, 164, 156, 165, 170, 151, 175, 173, 127, 101, 73, 114, 75, 176, 120, 160, 157, 107, 106, 27, 125, 54, 34, 70, 121, 139, 137, 78, 98, 45, 149, 168, 62, 133, 90, 29, 147, 37, 111, 110, 140, 153, 169, 143, 117, 145, 134, 82, 88, 93, 83]
private def price177 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget177 : PLift (gapBudget 177 price177 = 2346) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons177 : PLift (couponTotal (gaps 177 price177) 1 16 = 4244) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances177 : PLift (pop 16 (rowsMask (coords 177 perm177) 0) = 6601) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board177 : PriceWitness 177 := by
  apply certify (n := 177) perm177 price177 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget177.down,coupons177.down,distances177.down]
  decide

private def perm178 : List ℕ := [24, 20, 55, 26, 33, 106, 92, 47, 15, 126, 11, 76, 67, 72, 58, 83, 74, 137, 73, 175, 14, 166, 19, 102, 96, 40, 41, 12, 0, 43, 51, 65, 156, 50, 44, 69, 124, 122, 32, 59, 53, 10, 8, 37, 13, 88, 30, 45, 138, 176, 56, 1, 39, 99, 48, 89, 27, 18, 63, 151, 139, 42, 25, 17, 9, 3, 81, 148, 130, 70, 149, 16, 61, 97, 152, 150, 110, 91, 163, 21, 75, 62, 77, 94, 4, 46, 54, 49, 2, 22, 82, 85, 6, 144, 34, 100, 157, 119, 123, 116, 162, 80, 168, 28, 68, 5, 93, 29, 66, 113, 64, 60, 142, 84, 108, 57, 114, 71, 86, 35, 155, 167, 118, 165, 135, 31, 177, 101, 143, 87, 90, 172, 111, 103, 78, 154, 38, 174, 79, 105, 7, 160, 134, 109, 107, 127, 104, 146, 136, 159, 112, 140, 128, 131, 132, 170, 171, 173, 52, 117, 120, 98, 121, 164, 125, 115, 145, 158, 133, 95, 147, 153, 36, 161, 129, 141, 23, 169]
private def price178 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget178 : PLift (gapBudget 178 price178 = 2346) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons178 : PLift (couponTotal (gaps 178 price178) 1 16 = 4317) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances178 : PLift (pop 16 (rowsMask (coords 178 perm178) 0) = 6678) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board178 : PriceWitness 178 := by
  apply certify (n := 178) perm178 price178 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget178.down,coupons178.down,distances178.down]
  decide

private def perm179 : List ℕ := [4, 139, 157, 175, 154, 136, 99, 107, 129, 111, 141, 131, 160, 57, 167, 126, 25, 169, 145, 173, 148, 134, 97, 29, 158, 54, 86, 137, 67, 161, 59, 60, 116, 120, 49, 172, 100, 155, 90, 159, 151, 16, 170, 109, 83, 149, 70, 132, 174, 178, 93, 47, 152, 156, 101, 76, 85, 144, 128, 171, 146, 91, 18, 168, 143, 164, 115, 31, 28, 138, 123, 79, 80, 102, 166, 176, 147, 130, 122, 63, 17, 6, 92, 153, 177, 119, 162, 150, 68, 118, 165, 112, 48, 19, 89, 20, 11, 1, 140, 114, 84, 104, 94, 117, 10, 105, 13, 22, 88, 45, 135, 127, 64, 78, 24, 96, 40, 36, 108, 34, 12, 5, 3, 81, 163, 37, 110, 73, 38, 75, 98, 77, 74, 61, 0, 95, 50, 103, 23, 33, 52, 58, 113, 121, 39, 46, 7, 56, 106, 44, 15, 21, 9, 125, 65, 87, 72, 71, 14, 53, 55, 27, 66, 62, 35, 124, 2, 133, 41, 142, 30, 26, 51, 8, 43, 32, 42, 69, 82]
private def price179 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget179 : PLift (gapBudget 179 price179 = 2415) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons179 : PLift (couponTotal (gaps 179 price179) 1 16 = 4317) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances179 : PLift (pop 16 (rowsMask (coords 179 perm179) 0) = 6769) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board179 : PriceWitness 179 := by
  apply certify (n := 179) perm179 price179 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget179.down,coupons179.down,distances179.down]
  decide

private def perm180 : List ℕ := [151, 145, 146, 152, 96, 119, 102, 105, 127, 135, 156, 70, 154, 153, 85, 155, 162, 160, 118, 107, 132, 159, 98, 131, 164, 141, 179, 75, 168, 126, 50, 92, 38, 1, 65, 177, 25, 142, 124, 178, 136, 106, 176, 110, 51, 134, 171, 99, 115, 165, 172, 109, 59, 114, 113, 12, 60, 175, 94, 78, 73, 54, 100, 173, 90, 0, 97, 95, 158, 48, 139, 122, 67, 167, 143, 74, 121, 161, 84, 86, 104, 55, 148, 9, 117, 137, 72, 28, 125, 93, 88, 129, 8, 138, 20, 112, 11, 43, 45, 14, 157, 149, 120, 147, 62, 31, 163, 15, 29, 71, 91, 5, 116, 63, 39, 144, 82, 169, 19, 87, 64, 58, 7, 81, 30, 140, 10, 42, 35, 61, 56, 49, 18, 22, 128, 3, 68, 47, 89, 41, 83, 33, 40, 4, 79, 52, 111, 16, 57, 37, 23, 13, 150, 69, 46, 2, 36, 133, 80, 66, 130, 6, 103, 44, 53, 166, 108, 27, 26, 17, 21, 34, 123, 76, 170, 101, 24, 174, 77, 32]
private def price180 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget180 : PLift (gapBudget 180 price180 = 5383) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons180 : PLift (couponTotal (gaps 180 price180) 2 16 = 8170) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances180 : PLift (pop 16 (rowsMask (coords 180 perm180) 0) = 6811) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board180 : PriceWitness 180 := by
  apply certify (n := 180) perm180 price180 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget180.down,coupons180.down,distances180.down]
  decide

private def perm181 : List ℕ := [78, 136, 134, 131, 122, 159, 152, 149, 147, 116, 165, 112, 129, 87, 177, 180, 166, 169, 126, 124, 9, 58, 107, 111, 138, 140, 143, 130, 161, 38, 103, 108, 173, 164, 74, 162, 98, 45, 171, 132, 160, 167, 168, 83, 144, 176, 178, 163, 49, 28, 30, 135, 146, 17, 21, 3, 82, 128, 109, 31, 85, 179, 158, 100, 142, 106, 51, 154, 157, 133, 93, 155, 119, 151, 52, 115, 59, 92, 63, 68, 4, 60, 127, 104, 42, 1, 39, 11, 156, 121, 44, 114, 2, 174, 0, 36, 137, 139, 48, 35, 77, 125, 84, 88, 120, 26, 110, 75, 53, 25, 70, 34, 62, 33, 96, 113, 170, 46, 20, 47, 118, 41, 81, 99, 69, 91, 50, 16, 117, 56, 102, 175, 55, 95, 7, 32, 76, 145, 90, 54, 73, 79, 6, 141, 13, 24, 22, 153, 5, 15, 172, 14, 66, 8, 37, 123, 18, 71, 10, 101, 57, 64, 80, 94, 61, 23, 97, 43, 67, 19, 27, 29, 12, 105, 89, 148, 86, 150, 40, 65, 72]
private def price181 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget181 : PLift (gapBudget 181 price181 = 2485) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons181 : PLift (couponTotal (gaps 181 price181) 1 16 = 4399) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances181 : PLift (pop 16 (rowsMask (coords 181 perm181) 0) = 6885) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board181 : PriceWitness 181 := by
  apply certify (n := 181) perm181 price181 1 16 rfl rfl (by decide) rfl (by decide)
  rw [budget181.down,coupons181.down,distances181.down]
  decide

private def perm182 : List ℕ := [164, 80, 41, 148, 40, 21, 39, 17, 68, 33, 30, 10, 57, 103, 62, 61, 48, 168, 31, 42, 47, 29, 44, 73, 54, 27, 140, 76, 0, 171, 1, 18, 3, 37, 53, 86, 126, 38, 8, 93, 20, 59, 6, 60, 98, 125, 97, 107, 46, 74, 50, 35, 22, 65, 28, 15, 78, 49, 79, 100, 120, 131, 5, 99, 91, 134, 14, 24, 23, 95, 77, 89, 88, 45, 159, 7, 133, 64, 51, 124, 92, 69, 56, 26, 13, 173, 143, 52, 102, 167, 138, 180, 84, 129, 34, 179, 90, 83, 109, 115, 70, 25, 157, 154, 122, 178, 19, 153, 72, 75, 161, 12, 135, 85, 127, 36, 2, 158, 170, 152, 174, 141, 4, 11, 9, 110, 181, 160, 58, 177, 123, 105, 145, 101, 156, 81, 32, 111, 66, 55, 96, 175, 119, 117, 146, 136, 162, 150, 169, 16, 176, 113, 43, 139, 166, 94, 87, 149, 82, 67, 172, 71, 104, 147, 155, 121, 144, 163, 114, 112, 63, 128, 142, 137, 106, 108, 130, 116, 165, 151, 118, 132]
private def price182 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget182 : PLift (gapBudget 182 price182 = 5526) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons182 : PLift (couponTotal (gaps 182 price182) 2 16 = 8316) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances182 : PLift (pop 16 (rowsMask (coords 182 perm182) 0) = 6955) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board182 : PriceWitness 182 := by
  apply certify (n := 182) perm182 price182 2 16 rfl rfl (by decide) rfl (by decide)
  rw [budget182.down,coupons182.down,distances182.down]
  decide

private def perm183 : List ℕ := [9, 77, 32, 42, 41, 58, 38, 34, 91, 84, 21, 48, 26, 16, 8, 45, 20, 44, 10, 28, 148, 22, 60, 62, 29, 46, 68, 65, 37, 13, 11, 51, 43, 12, 74, 138, 56, 182, 160, 101, 0, 83, 69, 75, 54, 5, 49, 178, 80, 133, 93, 50, 141, 103, 132, 96, 118, 35, 97, 47, 81, 164, 3, 82, 105, 72, 120, 136, 30, 39, 151, 87, 52, 17, 116, 107, 149, 78, 129, 53, 76, 27, 14, 67, 70, 102, 63, 4, 144, 36, 137, 125, 181, 123, 114, 162, 2, 25, 159, 40, 94, 92, 15, 135, 127, 24, 66, 177, 153, 121, 55, 170, 79, 86, 115, 73, 124, 176, 171, 111, 112, 142, 126, 19, 180, 18, 158, 106, 173, 109, 113, 95, 85, 161, 166, 145, 143, 157, 128, 167, 172, 165, 104, 98, 131, 139, 89, 7, 88, 31, 147, 71, 90, 119, 122, 110, 6, 175, 169, 156, 152, 163, 33, 146, 155, 179, 99, 61, 134, 174, 130, 168, 154, 64, 140, 1, 117, 23, 150, 57, 59, 100, 108]
private def price183 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget183 : PLift (gapBudget 183 price183 = 5617) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons183 : PLift (couponTotal (gaps 183 price183) 2 17 = 8373) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances183 : PLift (pop 17 (rowsMask (coords 183 perm183) 0) = 7018) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board183 : PriceWitness 183 := by
  apply certify (n := 183) perm183 price183 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget183.down,coupons183.down,distances183.down]
  decide

private def perm184 : List ℕ := [13, 141, 34, 40, 67, 45, 24, 95, 136, 103, 5, 83, 52, 54, 72, 90, 150, 10, 39, 37, 69, 60, 133, 14, 51, 4, 41, 31, 89, 32, 15, 104, 23, 138, 97, 12, 120, 79, 17, 80, 59, 82, 38, 65, 33, 48, 42, 109, 77, 70, 64, 46, 179, 147, 3, 125, 56, 130, 111, 173, 94, 22, 20, 87, 96, 26, 35, 0, 66, 25, 11, 76, 157, 30, 167, 121, 127, 78, 86, 68, 71, 44, 50, 176, 53, 18, 57, 28, 102, 43, 1, 140, 47, 85, 2, 73, 144, 98, 118, 8, 137, 112, 108, 6, 19, 29, 62, 105, 159, 126, 92, 148, 81, 116, 180, 182, 36, 7, 145, 74, 101, 100, 142, 117, 160, 178, 61, 172, 124, 146, 21, 135, 170, 134, 49, 106, 154, 171, 113, 91, 9, 84, 110, 128, 123, 16, 55, 63, 129, 175, 165, 166, 161, 88, 177, 143, 181, 156, 163, 149, 122, 155, 93, 169, 168, 162, 158, 58, 164, 152, 99, 139, 151, 114, 115, 107, 27, 131, 153, 119, 132, 174, 75, 183]
private def price184 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget184 : PLift (gapBudget 184 price184 = 5786) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons184 : PLift (couponTotal (gaps 184 price184) 2 17 = 8379) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances184 : PLift (pop 17 (rowsMask (coords 184 perm184) 0) = 7093) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board184 : PriceWitness 184 := by
  apply certify (n := 184) perm184 price184 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget184.down,coupons184.down,distances184.down]
  decide

private def perm185 : List ℕ := [137, 157, 124, 76, 177, 141, 89, 140, 38, 50, 82, 149, 128, 80, 168, 171, 106, 102, 143, 105, 107, 119, 138, 130, 78, 136, 165, 174, 173, 133, 37, 129, 62, 35, 53, 33, 182, 181, 162, 179, 92, 150, 164, 178, 135, 176, 166, 79, 170, 109, 151, 161, 69, 145, 9, 87, 163, 108, 167, 120, 100, 86, 63, 142, 26, 184, 84, 160, 42, 139, 146, 156, 23, 148, 73, 127, 97, 159, 56, 132, 96, 32, 8, 121, 125, 169, 88, 41, 29, 153, 114, 111, 72, 172, 0, 144, 91, 64, 46, 112, 113, 98, 83, 49, 61, 57, 122, 31, 101, 54, 68, 147, 71, 103, 180, 110, 131, 51, 52, 117, 25, 20, 175, 4, 154, 126, 95, 16, 21, 6, 15, 134, 123, 99, 70, 30, 40, 12, 36, 17, 27, 13, 90, 47, 81, 94, 55, 152, 59, 43, 5, 58, 183, 14, 39, 48, 1, 60, 2, 115, 44, 28, 7, 19, 116, 74, 93, 34, 24, 66, 45, 85, 77, 118, 18, 10, 155, 67, 158, 3, 11, 75, 65, 104, 22]
private def price185 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget185 : PLift (gapBudget 185 price185 = 5763) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons185 : PLift (couponTotal (gaps 185 price185) 2 17 = 8527) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances185 : PLift (pop 17 (rowsMask (coords 185 perm185) 0) = 7181) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board185 : PriceWitness 185 := by
  apply certify (n := 185) perm185 price185 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget185.down,coupons185.down,distances185.down]
  decide

private def perm186 : List ℕ := [29, 18, 9, 49, 31, 24, 158, 73, 63, 22, 37, 46, 41, 142, 104, 10, 25, 8, 79, 64, 3, 28, 102, 177, 100, 74, 33, 52, 90, 130, 4, 120, 103, 68, 129, 111, 53, 66, 20, 134, 27, 39, 23, 88, 32, 16, 21, 146, 38, 87, 36, 48, 75, 83, 17, 56, 94, 96, 44, 50, 81, 91, 65, 58, 47, 2, 155, 109, 125, 5, 161, 13, 51, 89, 108, 34, 180, 106, 67, 62, 133, 55, 26, 181, 42, 35, 122, 80, 171, 123, 157, 154, 7, 136, 168, 112, 160, 30, 184, 128, 93, 6, 183, 78, 95, 69, 175, 45, 92, 70, 14, 60, 0, 176, 86, 127, 182, 59, 85, 98, 118, 97, 114, 126, 101, 110, 77, 119, 138, 11, 40, 162, 61, 148, 173, 72, 115, 174, 169, 54, 140, 84, 19, 82, 167, 170, 152, 124, 15, 99, 141, 131, 139, 166, 145, 43, 172, 179, 164, 185, 147, 135, 163, 149, 165, 71, 107, 144, 117, 113, 105, 116, 137, 151, 153, 121, 156, 1, 132, 143, 150, 178, 57, 12, 76, 159]
private def price186 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget186 : PLift (gapBudget 186 price186 = 2628) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons186 : PLift (couponTotal (gaps 186 price186) 1 17 = 4627) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances186 : PLift (pop 17 (rowsMask (coords 186 perm186) 0) = 7260) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board186 : PriceWitness 186 := by
  apply certify (n := 186) perm186 price186 1 17 rfl rfl (by decide) rfl (by decide)
  rw [budget186.down,coupons186.down,distances186.down]
  decide

private def perm187 : List ℕ := [81, 25, 169, 156, 57, 45, 136, 29, 37, 27, 67, 132, 63, 183, 12, 98, 185, 9, 74, 119, 21, 82, 28, 96, 16, 165, 86, 32, 125, 38, 41, 40, 42, 72, 87, 4, 20, 10, 54, 69, 103, 30, 14, 62, 61, 35, 79, 122, 60, 46, 172, 85, 5, 88, 48, 8, 90, 76, 7, 1, 91, 53, 3, 24, 65, 13, 71, 64, 75, 150, 56, 144, 146, 26, 147, 44, 84, 59, 141, 137, 19, 36, 22, 112, 51, 66, 23, 17, 155, 101, 18, 52, 102, 49, 11, 93, 170, 126, 128, 149, 43, 164, 109, 130, 95, 34, 58, 176, 105, 6, 171, 108, 166, 92, 78, 157, 154, 99, 168, 111, 70, 174, 15, 145, 117, 127, 139, 106, 73, 113, 83, 50, 39, 100, 177, 104, 153, 151, 31, 110, 97, 80, 163, 2, 115, 140, 182, 160, 179, 107, 143, 94, 124, 180, 159, 116, 138, 55, 89, 120, 167, 47, 134, 68, 186, 181, 178, 121, 118, 184, 175, 77, 173, 162, 135, 148, 158, 131, 161, 152, 114, 123, 133, 33, 142, 129, 0]
private def price187 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget187 : PLift (gapBudget 187 price187 = 6133) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons187 : PLift (couponTotal (gaps 187 price187) 2 17 = 8481) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances187 : PLift (pop 17 (rowsMask (coords 187 perm187) 0) = 7319) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board187 : PriceWitness 187 := by
  apply certify (n := 187) perm187 price187 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget187.down,coupons187.down,distances187.down]
  decide

private def perm188 : List ℕ := [43, 99, 34, 28, 15, 165, 88, 82, 48, 38, 63, 54, 36, 10, 123, 52, 67, 55, 58, 1, 85, 56, 27, 4, 35, 59, 81, 30, 16, 26, 14, 11, 45, 65, 0, 116, 148, 151, 19, 13, 128, 44, 47, 3, 75, 101, 87, 5, 18, 40, 31, 6, 176, 41, 130, 70, 90, 24, 64, 95, 9, 104, 163, 33, 169, 46, 89, 97, 131, 7, 173, 111, 152, 122, 120, 62, 134, 8, 17, 69, 22, 83, 32, 141, 132, 71, 51, 78, 60, 12, 91, 29, 171, 136, 37, 135, 142, 182, 139, 175, 121, 86, 66, 186, 145, 144, 61, 80, 109, 74, 113, 143, 20, 94, 153, 49, 93, 73, 147, 108, 84, 110, 105, 155, 127, 160, 138, 118, 172, 57, 170, 185, 184, 50, 107, 156, 25, 42, 92, 180, 76, 150, 117, 159, 79, 126, 187, 103, 149, 164, 2, 133, 106, 178, 114, 181, 177, 23, 53, 98, 183, 179, 162, 174, 140, 168, 115, 119, 167, 39, 124, 77, 158, 146, 154, 68, 166, 157, 96, 72, 129, 125, 100, 21, 102, 112, 161, 137]
private def price188 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget188 : PLift (gapBudget 188 price188 = 6084) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons188 : PLift (couponTotal (gaps 188 price188) 2 17 = 8688) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances188 : PLift (pop 17 (rowsMask (coords 188 perm188) 0) = 7409) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board188 : PriceWitness 188 := by
  apply certify (n := 188) perm188 price188 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget188.down,coupons188.down,distances188.down]
  decide

private def perm189 : List ℕ := [130, 123, 150, 128, 167, 112, 140, 60, 133, 143, 126, 84, 106, 76, 180, 95, 173, 149, 114, 153, 138, 147, 86, 101, 188, 127, 124, 85, 94, 98, 160, 70, 74, 181, 40, 170, 156, 11, 129, 136, 137, 69, 116, 186, 157, 109, 102, 155, 141, 39, 161, 1, 135, 89, 175, 38, 151, 12, 13, 162, 47, 187, 120, 117, 139, 134, 103, 145, 132, 77, 119, 63, 53, 154, 104, 164, 163, 48, 131, 159, 185, 26, 142, 49, 158, 183, 24, 35, 110, 50, 125, 59, 62, 171, 168, 58, 172, 166, 121, 146, 144, 111, 19, 122, 169, 28, 45, 118, 51, 0, 72, 81, 27, 67, 97, 91, 61, 18, 64, 56, 75, 79, 6, 100, 88, 7, 54, 82, 10, 71, 33, 107, 57, 152, 41, 113, 44, 115, 25, 108, 43, 17, 4, 16, 65, 99, 29, 87, 90, 5, 78, 14, 22, 66, 52, 93, 31, 165, 182, 32, 176, 68, 73, 177, 92, 3, 15, 30, 42, 179, 148, 36, 9, 80, 23, 83, 8, 2, 46, 20, 96, 34, 174, 37, 21, 184, 178, 55, 105]
private def price189 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget189 : PLift (gapBudget 189 price189 = 6182) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons189 : PLift (couponTotal (gaps 189 price189) 2 17 = 8722) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances189 : PLift (pop 17 (rowsMask (coords 189 perm189) 0) = 7478) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board189 : PriceWitness 189 := by
  apply certify (n := 189) perm189 price189 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget189.down,coupons189.down,distances189.down]
  decide

private def perm190 : List ℕ := [156, 28, 167, 126, 168, 75, 164, 159, 38, 188, 147, 154, 163, 89, 124, 157, 120, 101, 80, 181, 137, 64, 96, 170, 171, 177, 140, 34, 179, 131, 31, 185, 182, 178, 189, 175, 125, 116, 143, 160, 132, 26, 150, 148, 53, 142, 135, 69, 5, 44, 144, 172, 176, 139, 161, 99, 158, 151, 83, 122, 149, 11, 109, 169, 121, 62, 127, 129, 118, 61, 152, 155, 14, 183, 86, 180, 145, 9, 136, 23, 54, 22, 134, 138, 108, 102, 63, 70, 104, 128, 162, 141, 111, 130, 3, 87, 76, 113, 52, 90, 123, 107, 92, 133, 40, 79, 13, 103, 42, 146, 0, 165, 78, 35, 15, 93, 10, 45, 8, 68, 48, 95, 71, 7, 166, 174, 56, 81, 117, 88, 91, 36, 187, 37, 74, 29, 30, 19, 33, 115, 50, 186, 12, 47, 2, 43, 16, 20, 32, 72, 66, 4, 73, 114, 18, 153, 100, 112, 17, 1, 106, 6, 58, 82, 173, 39, 21, 67, 65, 97, 110, 25, 184, 27, 84, 57, 55, 85, 77, 94, 46, 98, 49, 24, 59, 41, 51, 105, 60, 119]
private def price190 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
set_option maxRecDepth 100000 in
private def budget190 : PLift (gapBudget 190 price190 = 2701) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons190 : PLift (couponTotal (gaps 190 price190) 1 17 = 4860) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances190 : PLift (pop 17 (rowsMask (coords 190 perm190) 0) = 7566) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board190 : PriceWitness 190 := by
  apply certify (n := 190) perm190 price190 1 17 rfl rfl (by decide) rfl (by decide)
  rw [budget190.down,coupons190.down,distances190.down]
  decide

private def perm191 : List ℕ := [130, 101, 83, 172, 189, 142, 176, 143, 166, 167, 4, 168, 126, 161, 185, 171, 162, 149, 91, 103, 65, 181, 9, 39, 115, 132, 102, 93, 131, 105, 170, 26, 114, 186, 160, 124, 184, 175, 75, 150, 190, 127, 174, 74, 158, 64, 109, 113, 156, 178, 165, 50, 169, 177, 1, 95, 76, 106, 163, 139, 29, 128, 120, 99, 180, 69, 104, 0, 88, 111, 72, 148, 18, 146, 70, 145, 30, 27, 92, 183, 110, 118, 58, 112, 108, 89, 16, 141, 138, 159, 137, 134, 45, 17, 60, 125, 152, 12, 136, 98, 80, 56, 57, 23, 140, 121, 188, 13, 7, 84, 51, 151, 87, 53, 173, 19, 119, 22, 187, 116, 46, 8, 67, 94, 155, 73, 37, 133, 122, 82, 31, 154, 117, 129, 24, 97, 63, 85, 90, 21, 36, 38, 147, 135, 15, 61, 11, 10, 164, 32, 81, 79, 20, 100, 47, 5, 6, 33, 48, 49, 43, 123, 107, 28, 96, 42, 179, 40, 78, 66, 14, 35, 182, 55, 86, 62, 3, 25, 44, 34, 52, 41, 54, 2, 71, 157, 68, 77, 144, 59, 153]
private def price191 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget191 : PLift (gapBudget 191 price191 = 6388) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons191 : PLift (couponTotal (gaps 191 price191) 2 17 = 8818) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances191 : PLift (pop 17 (rowsMask (coords 191 perm191) 0) = 7635) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board191 : PriceWitness 191 := by
  apply certify (n := 191) perm191 price191 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget191.down,coupons191.down,distances191.down]
  decide

private def perm192 : List ℕ := [135, 12, 164, 97, 110, 116, 152, 112, 170, 178, 167, 171, 151, 121, 25, 142, 146, 144, 129, 147, 157, 34, 184, 161, 72, 52, 175, 148, 37, 95, 140, 139, 186, 14, 183, 71, 145, 131, 162, 134, 130, 119, 177, 160, 182, 78, 105, 128, 179, 51, 189, 191, 136, 84, 83, 158, 149, 133, 124, 99, 36, 172, 18, 54, 118, 98, 173, 174, 108, 103, 141, 190, 127, 38, 155, 102, 181, 92, 42, 126, 163, 17, 35, 86, 76, 96, 68, 45, 57, 188, 81, 107, 60, 165, 28, 77, 154, 168, 63, 106, 9, 70, 176, 93, 153, 41, 120, 29, 122, 114, 26, 166, 65, 20, 180, 100, 143, 33, 58, 185, 59, 111, 80, 50, 156, 19, 73, 115, 137, 4, 69, 94, 21, 16, 61, 125, 132, 8, 24, 66, 91, 6, 159, 88, 87, 109, 48, 117, 46, 39, 44, 150, 75, 79, 23, 49, 15, 3, 67, 7, 123, 2, 85, 10, 89, 1, 31, 90, 169, 11, 101, 5, 13, 104, 74, 53, 32, 40, 187, 47, 64, 138, 62, 30, 0, 113, 27, 56, 82, 43, 55, 22]
private def price192 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget192 : PLift (gapBudget 192 price192 = 6156) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons192 : PLift (couponTotal (gaps 192 price192) 2 17 = 9219) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances192 : PLift (pop 17 (rowsMask (coords 192 perm192) 0) = 7691) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board192 : PriceWitness 192 := by
  apply certify (n := 192) perm192 price192 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget192.down,coupons192.down,distances192.down]
  decide

private def perm193 : List ℕ := [61, 167, 59, 5, 8, 48, 31, 95, 82, 37, 78, 44, 15, 57, 69, 19, 36, 94, 168, 71, 1, 11, 41, 103, 39, 35, 123, 45, 87, 20, 17, 42, 60, 22, 75, 46, 51, 54, 7, 29, 146, 6, 25, 79, 55, 52, 101, 28, 18, 72, 56, 58, 30, 43, 137, 158, 147, 125, 145, 70, 155, 14, 114, 102, 32, 53, 66, 183, 152, 65, 150, 122, 100, 86, 34, 16, 0, 76, 27, 80, 113, 116, 129, 164, 104, 83, 9, 148, 144, 139, 142, 77, 180, 47, 118, 26, 24, 23, 159, 138, 2, 132, 81, 96, 117, 67, 156, 192, 99, 50, 135, 140, 68, 112, 141, 109, 187, 160, 91, 172, 120, 177, 12, 190, 133, 97, 84, 93, 88, 136, 175, 85, 90, 128, 33, 184, 151, 62, 154, 191, 174, 153, 38, 119, 188, 169, 40, 107, 185, 182, 124, 165, 49, 115, 186, 179, 74, 176, 121, 157, 178, 105, 126, 111, 181, 92, 106, 3, 170, 63, 166, 163, 143, 108, 161, 171, 134, 73, 89, 98, 189, 110, 21, 64, 13, 10, 4, 127, 173, 162, 149, 130, 131]
private def price193 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget193 : PLift (gapBudget 193 price193 = 6584) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons193 : PLift (couponTotal (gaps 193 price193) 2 17 = 8942) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances193 : PLift (pop 17 (rowsMask (coords 193 perm193) 0) = 7765) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board193 : PriceWitness 193 := by
  apply certify (n := 193) perm193 price193 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget193.down,coupons193.down,distances193.down]
  decide

private def perm194 : List ℕ := [104, 59, 16, 41, 72, 12, 103, 32, 113, 88, 6, 62, 171, 48, 182, 17, 68, 139, 153, 53, 76, 24, 60, 52, 54, 63, 78, 1, 33, 124, 100, 91, 18, 146, 96, 30, 3, 26, 8, 147, 144, 4, 82, 38, 0, 34, 55, 35, 174, 66, 161, 15, 126, 20, 56, 73, 87, 115, 45, 83, 148, 95, 186, 108, 23, 44, 111, 65, 5, 51, 110, 27, 42, 70, 61, 28, 183, 40, 10, 159, 143, 13, 94, 25, 152, 31, 19, 39, 47, 123, 157, 7, 164, 97, 50, 36, 85, 64, 180, 140, 9, 122, 67, 116, 21, 79, 191, 92, 105, 156, 99, 120, 118, 119, 107, 190, 77, 102, 84, 109, 187, 71, 57, 14, 137, 155, 128, 150, 90, 46, 112, 179, 178, 131, 98, 117, 81, 89, 49, 172, 188, 151, 129, 193, 175, 162, 165, 169, 80, 184, 75, 181, 168, 121, 167, 93, 189, 69, 141, 11, 163, 192, 22, 132, 134, 158, 37, 173, 136, 130, 127, 106, 185, 138, 114, 176, 58, 142, 29, 166, 177, 145, 125, 86, 149, 133, 160, 101, 2, 154, 170, 43, 74, 135]
private def price194 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget194 : PLift (gapBudget 194 price194 = 6640) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons194 : PLift (couponTotal (gaps 194 price194) 2 17 = 9037) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances194 : PLift (pop 17 (rowsMask (coords 194 perm194) 0) = 7853) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board194 : PriceWitness 194 := by
  apply certify (n := 194) perm194 price194 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget194.down,coupons194.down,distances194.down]
  decide

private def perm195 : List ℕ := [119, 162, 135, 176, 181, 158, 177, 90, 59, 157, 145, 163, 168, 138, 150, 140, 33, 133, 127, 165, 151, 182, 171, 192, 184, 125, 111, 108, 13, 117, 161, 87, 185, 187, 167, 120, 156, 83, 97, 191, 38, 188, 124, 81, 110, 170, 109, 64, 113, 106, 173, 34, 25, 186, 98, 12, 174, 44, 190, 144, 160, 121, 123, 178, 122, 164, 172, 115, 85, 79, 194, 39, 193, 104, 147, 99, 137, 63, 189, 128, 126, 180, 175, 141, 153, 136, 146, 52, 84, 129, 67, 91, 76, 46, 56, 51, 9, 42, 134, 48, 154, 53, 36, 169, 20, 139, 45, 1, 55, 179, 28, 62, 95, 3, 89, 4, 149, 32, 11, 65, 86, 159, 26, 29, 152, 66, 14, 183, 166, 80, 10, 50, 118, 77, 0, 96, 93, 31, 41, 61, 8, 24, 92, 107, 40, 102, 69, 57, 7, 78, 37, 130, 148, 18, 17, 21, 100, 142, 19, 72, 101, 15, 16, 43, 35, 88, 73, 6, 23, 114, 2, 70, 82, 112, 58, 131, 94, 132, 74, 143, 5, 75, 49, 47, 71, 116, 105, 30, 54, 22, 103, 155, 27, 60, 68]
private def price195 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget195 : PLift (gapBudget 195 price195 = 10189) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons195 : PLift (couponTotal (gaps 195 price195) 3 17 = 13498) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances195 : PLift (pop 17 (rowsMask (coords 195 perm195) 0) = 7914) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board195 : PriceWitness 195 := by
  apply certify (n := 195) perm195 price195 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget195.down,coupons195.down,distances195.down]
  decide

private def perm196 : List ℕ := [138, 23, 83, 11, 135, 143, 134, 186, 121, 88, 157, 192, 12, 99, 175, 193, 73, 115, 178, 147, 142, 185, 129, 170, 174, 113, 166, 149, 167, 176, 173, 145, 181, 90, 180, 92, 153, 117, 81, 126, 60, 189, 182, 96, 155, 150, 136, 87, 51, 160, 168, 152, 79, 184, 140, 132, 101, 156, 26, 123, 133, 84, 9, 169, 187, 40, 59, 109, 130, 52, 118, 94, 27, 46, 159, 194, 191, 50, 48, 116, 172, 95, 35, 137, 33, 127, 139, 13, 61, 144, 70, 162, 93, 71, 163, 128, 78, 74, 91, 34, 110, 120, 177, 77, 67, 141, 111, 1, 68, 183, 55, 164, 131, 97, 57, 82, 17, 125, 122, 42, 158, 54, 108, 41, 119, 151, 195, 72, 3, 98, 15, 43, 45, 56, 154, 14, 7, 63, 102, 114, 146, 76, 8, 80, 37, 39, 19, 58, 112, 36, 148, 49, 31, 29, 5, 171, 30, 65, 69, 6, 64, 32, 25, 2, 22, 161, 107, 10, 28, 16, 0, 21, 165, 103, 188, 4, 53, 190, 85, 86, 24, 179, 38, 44, 20, 89, 100, 75, 106, 47, 104, 18, 105, 62, 66, 124]
private def price196 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget196 : PLift (gapBudget 196 price196 = 6592) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons196 : PLift (couponTotal (gaps 196 price196) 2 17 = 9404) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances196 : PLift (pop 17 (rowsMask (coords 196 perm196) 0) = 8014) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board196 : PriceWitness 196 := by
  apply certify (n := 196) perm196 price196 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget196.down,coupons196.down,distances196.down]
  decide

private def perm197 : List ℕ := [38, 10, 9, 19, 157, 11, 51, 24, 16, 122, 123, 20, 32, 14, 36, 21, 29, 76, 13, 40, 49, 42, 45, 55, 15, 26, 3, 47, 4, 74, 35, 50, 89, 5, 48, 56, 53, 67, 1, 159, 31, 127, 63, 180, 65, 52, 7, 101, 110, 119, 189, 6, 25, 134, 93, 33, 66, 98, 18, 23, 187, 100, 148, 43, 95, 34, 62, 92, 135, 104, 151, 37, 193, 82, 185, 129, 155, 176, 114, 0, 77, 161, 103, 166, 167, 97, 60, 146, 184, 195, 85, 64, 113, 96, 87, 46, 130, 12, 154, 147, 121, 68, 181, 88, 61, 115, 191, 138, 149, 192, 44, 109, 27, 84, 144, 196, 39, 124, 179, 182, 30, 116, 125, 102, 145, 164, 132, 139, 190, 81, 71, 75, 133, 28, 106, 118, 131, 160, 136, 174, 57, 117, 78, 172, 80, 158, 183, 186, 153, 156, 111, 175, 128, 2, 150, 173, 73, 79, 58, 168, 90, 178, 105, 22, 142, 120, 152, 170, 70, 91, 137, 162, 112, 169, 99, 94, 188, 140, 54, 41, 143, 108, 177, 83, 163, 165, 194, 171, 72, 8, 86, 107, 59, 126, 141, 17, 69]
private def price197 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget197 : PLift (gapBudget 197 price197 = 10411) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons197 : PLift (couponTotal (gaps 197 price197) 3 17 = 13756) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances197 : PLift (pop 17 (rowsMask (coords 197 perm197) 0) = 8071) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board197 : PriceWitness 197 := by
  apply certify (n := 197) perm197 price197 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget197.down,coupons197.down,distances197.down]
  decide

private def perm198 : List ℕ := [147, 141, 11, 129, 58, 160, 150, 137, 161, 152, 184, 135, 186, 188, 114, 187, 190, 183, 61, 195, 136, 104, 192, 177, 53, 196, 145, 143, 155, 87, 74, 173, 102, 101, 37, 39, 153, 128, 142, 5, 126, 47, 133, 121, 106, 95, 191, 9, 19, 119, 182, 65, 164, 197, 77, 100, 165, 97, 75, 189, 154, 181, 139, 172, 93, 116, 112, 157, 66, 83, 108, 125, 175, 169, 179, 71, 144, 45, 166, 124, 180, 130, 158, 20, 67, 115, 170, 127, 32, 159, 171, 185, 79, 113, 151, 140, 120, 72, 149, 1, 138, 98, 29, 134, 117, 2, 22, 193, 92, 52, 56, 80, 21, 14, 167, 8, 81, 162, 18, 88, 176, 107, 31, 28, 94, 6, 27, 163, 63, 123, 156, 57, 70, 40, 54, 146, 96, 174, 84, 132, 17, 36, 46, 33, 0, 4, 86, 69, 82, 7, 60, 34, 78, 3, 122, 111, 59, 48, 13, 76, 118, 26, 110, 43, 25, 23, 55, 99, 103, 91, 131, 50, 42, 38, 10, 85, 64, 49, 68, 90, 148, 12, 24, 62, 178, 44, 41, 15, 73, 105, 194, 89, 35, 30, 51, 109, 168, 16]
private def price198 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget198 : PLift (gapBudget 198 price198 = 6740) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons198 : PLift (couponTotal (gaps 198 price198) 2 17 = 9577) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances198 : PLift (pop 17 (rowsMask (coords 198 perm198) 0) = 8165) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board198 : PriceWitness 198 := by
  apply certify (n := 198) perm198 price198 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget198.down,coupons198.down,distances198.down]
  decide

private def perm199 : List ℕ := [112, 161, 121, 166, 129, 96, 158, 170, 165, 62, 51, 197, 138, 153, 152, 21, 137, 81, 148, 155, 47, 179, 193, 7, 144, 132, 143, 87, 168, 171, 174, 159, 181, 10, 194, 92, 154, 141, 150, 146, 107, 195, 99, 175, 178, 127, 30, 180, 135, 167, 164, 185, 145, 108, 103, 68, 190, 140, 42, 157, 74, 162, 95, 88, 75, 93, 177, 9, 186, 149, 184, 139, 70, 89, 15, 77, 192, 59, 12, 136, 78, 40, 119, 198, 80, 33, 41, 173, 76, 176, 110, 61, 105, 82, 53, 134, 130, 191, 189, 39, 115, 163, 126, 133, 58, 169, 187, 57, 22, 116, 160, 63, 19, 188, 172, 38, 100, 120, 183, 23, 151, 1, 34, 32, 90, 97, 182, 79, 83, 25, 46, 147, 131, 2, 43, 3, 98, 13, 114, 50, 16, 65, 56, 14, 86, 67, 64, 117, 109, 106, 128, 6, 102, 94, 142, 122, 31, 123, 113, 5, 73, 28, 72, 60, 44, 111, 20, 17, 29, 125, 91, 85, 4, 69, 52, 0, 55, 8, 71, 18, 84, 36, 48, 49, 66, 24, 11, 27, 124, 118, 196, 45, 156, 35, 104, 37, 101, 26, 54]
private def price199 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget199 : PLift (gapBudget 199 price199 = 10852) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons199 : PLift (couponTotal (gaps 199 price199) 3 17 = 13786) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances199 : PLift (pop 17 (rowsMask (coords 199 perm199) 0) = 8233) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board199 : PriceWitness 199 := by
  apply certify (n := 199) perm199 price199 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget199.down,coupons199.down,distances199.down]
  decide

private def perm200 : List ℕ := [136, 15, 141, 89, 119, 47, 14, 6, 16, 160, 166, 96, 147, 192, 2, 152, 130, 1, 190, 27, 163, 169, 125, 144, 128, 121, 158, 167, 181, 197, 0, 161, 132, 105, 36, 165, 180, 53, 82, 124, 40, 123, 61, 126, 146, 20, 122, 177, 104, 155, 171, 35, 182, 186, 191, 109, 188, 87, 97, 156, 102, 164, 63, 133, 153, 199, 101, 74, 175, 174, 172, 178, 114, 185, 49, 149, 176, 39, 48, 137, 66, 44, 78, 154, 194, 92, 135, 196, 106, 183, 170, 139, 94, 22, 110, 67, 95, 43, 23, 113, 140, 81, 7, 77, 189, 11, 108, 111, 68, 99, 143, 142, 85, 100, 159, 179, 84, 173, 150, 138, 129, 91, 51, 98, 187, 195, 193, 37, 80, 73, 60, 116, 79, 71, 21, 42, 168, 72, 198, 131, 57, 107, 120, 151, 58, 148, 117, 115, 134, 30, 29, 157, 76, 56, 65, 24, 32, 83, 52, 46, 28, 127, 62, 93, 70, 13, 26, 86, 88, 103, 18, 112, 184, 75, 9, 31, 3, 59, 17, 12, 90, 33, 5, 8, 50, 54, 19, 64, 4, 41, 69, 38, 25, 10, 162, 118, 45, 34, 55, 145]
private def price200 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget200 : PLift (gapBudget 200 price200 = 10818) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons200 : PLift (couponTotal (gaps 200 price200) 3 17 = 14060) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances200 : PLift (pop 17 (rowsMask (coords 200 perm200) 0) = 8320) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board200 : PriceWitness 200 := by
  apply certify (n := 200) perm200 price200 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget200.down,coupons200.down,distances200.down]
  decide

private def perm201 : List ℕ := [4, 147, 25, 68, 43, 94, 72, 15, 48, 19, 39, 175, 10, 7, 198, 84, 23, 140, 3, 200, 155, 30, 16, 37, 81, 158, 63, 36, 35, 67, 46, 51, 45, 47, 99, 31, 26, 98, 17, 2, 97, 79, 28, 78, 163, 101, 52, 115, 93, 108, 6, 152, 0, 33, 123, 105, 95, 13, 121, 156, 49, 57, 21, 74, 114, 86, 42, 8, 90, 96, 71, 187, 65, 91, 50, 56, 184, 5, 32, 40, 24, 134, 64, 76, 9, 61, 1, 85, 27, 87, 165, 11, 69, 12, 130, 38, 55, 34, 53, 142, 157, 180, 111, 116, 107, 112, 185, 197, 119, 148, 190, 92, 199, 70, 196, 104, 173, 164, 106, 131, 58, 182, 88, 189, 20, 44, 124, 146, 41, 176, 102, 100, 191, 181, 60, 113, 160, 66, 120, 18, 82, 89, 172, 179, 193, 127, 150, 132, 183, 29, 83, 110, 133, 22, 117, 145, 153, 143, 149, 192, 178, 195, 188, 168, 170, 141, 135, 126, 138, 167, 75, 194, 186, 144, 77, 139, 154, 54, 125, 177, 128, 80, 174, 129, 122, 118, 159, 151, 109, 62, 162, 103, 14, 169, 136, 166, 171, 59, 161, 137, 73]
private def price201 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget201 : PLift (gapBudget 201 price201 = 6761) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons201 : PLift (couponTotal (gaps 201 price201) 2 17 = 10027) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances201 : PLift (pop 17 (rowsMask (coords 201 perm201) 0) = 8409) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board201 : PriceWitness 201 := by
  apply certify (n := 201) perm201 price201 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget201.down,coupons201.down,distances201.down]
  decide

private def perm202 : List ℕ := [78, 81, 47, 175, 33, 68, 36, 7, 67, 85, 34, 44, 37, 52, 144, 48, 71, 191, 45, 69, 39, 75, 43, 55, 104, 73, 121, 22, 16, 26, 76, 160, 19, 17, 96, 63, 167, 82, 42, 60, 38, 41, 98, 24, 120, 111, 110, 65, 10, 4, 49, 80, 12, 30, 11, 18, 20, 181, 5, 115, 192, 32, 27, 146, 200, 162, 58, 89, 77, 83, 31, 57, 107, 137, 126, 6, 97, 176, 178, 8, 155, 70, 72, 25, 143, 0, 46, 196, 64, 119, 35, 29, 62, 15, 54, 140, 9, 61, 141, 50, 100, 133, 84, 153, 157, 152, 171, 145, 102, 125, 134, 180, 13, 92, 177, 154, 51, 99, 91, 114, 74, 28, 190, 118, 79, 127, 23, 164, 123, 163, 1, 170, 150, 188, 101, 184, 93, 148, 59, 142, 105, 90, 147, 88, 129, 94, 87, 159, 199, 106, 201, 3, 66, 169, 109, 124, 132, 174, 56, 108, 194, 112, 185, 136, 158, 183, 182, 186, 151, 198, 117, 95, 53, 135, 14, 122, 149, 156, 173, 2, 130, 197, 86, 195, 193, 179, 187, 166, 189, 131, 139, 168, 21, 128, 113, 165, 103, 116, 138, 172, 40, 161]
private def price202 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget202 : PLift (gapBudget 202 price202 = 6820) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons202 : PLift (couponTotal (gaps 202 price202) 2 17 = 10121) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances202 : PLift (pop 17 (rowsMask (coords 202 perm202) 0) = 8509) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board202 : PriceWitness 202 := by
  apply certify (n := 202) perm202 price202 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget202.down,coupons202.down,distances202.down]
  decide

private def perm203 : List ℕ := [175, 141, 178, 112, 155, 48, 111, 150, 152, 159, 127, 202, 140, 200, 166, 109, 143, 125, 138, 29, 165, 118, 90, 142, 171, 104, 187, 137, 177, 186, 114, 162, 160, 148, 151, 183, 77, 176, 189, 132, 169, 46, 133, 102, 68, 184, 80, 170, 173, 25, 126, 158, 55, 182, 149, 174, 199, 95, 188, 190, 5, 88, 145, 115, 75, 194, 106, 28, 76, 156, 97, 15, 135, 154, 192, 195, 87, 56, 122, 161, 168, 164, 131, 108, 43, 32, 18, 130, 39, 33, 94, 172, 54, 198, 3, 119, 47, 113, 163, 116, 201, 66, 92, 105, 181, 100, 144, 185, 117, 110, 86, 41, 19, 11, 37, 83, 45, 96, 1, 136, 27, 71, 52, 57, 70, 53, 85, 89, 123, 73, 124, 196, 147, 26, 197, 22, 49, 167, 2, 63, 13, 40, 21, 30, 34, 134, 179, 193, 81, 129, 146, 4, 191, 74, 153, 67, 24, 107, 64, 82, 42, 93, 9, 99, 139, 65, 180, 62, 12, 103, 98, 16, 72, 14, 35, 50, 10, 91, 44, 8, 120, 69, 23, 6, 128, 31, 79, 78, 17, 0, 38, 84, 36, 101, 20, 157, 60, 61, 51, 58, 59, 7, 121]
private def price203 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget203 : PLift (gapBudget 203 price203 = 6921) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons203 : PLift (couponTotal (gaps 203 price203) 2 17 = 10180) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances203 : PLift (pop 17 (rowsMask (coords 203 perm203) 0) = 8564) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board203 : PriceWitness 203 := by
  apply certify (n := 203) perm203 price203 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget203.down,coupons203.down,distances203.down]
  decide

private def perm204 : List ℕ := [107, 46, 28, 113, 75, 52, 79, 81, 30, 43, 21, 88, 41, 85, 109, 114, 39, 155, 23, 63, 105, 12, 14, 96, 25, 150, 19, 58, 167, 27, 36, 68, 106, 53, 185, 49, 94, 87, 76, 31, 70, 44, 156, 48, 29, 121, 135, 80, 18, 9, 101, 118, 15, 11, 62, 117, 37, 89, 162, 137, 64, 139, 65, 120, 6, 45, 22, 112, 5, 56, 126, 57, 97, 123, 16, 66, 2, 164, 129, 24, 127, 110, 40, 99, 59, 20, 143, 124, 132, 60, 84, 32, 82, 91, 3, 133, 86, 0, 138, 122, 26, 55, 74, 157, 195, 152, 181, 158, 104, 108, 131, 130, 8, 77, 33, 159, 42, 34, 67, 136, 4, 92, 166, 1, 197, 153, 7, 72, 90, 179, 203, 13, 125, 134, 175, 116, 183, 171, 188, 93, 202, 141, 196, 194, 144, 192, 151, 50, 71, 200, 103, 174, 149, 193, 111, 148, 35, 119, 163, 54, 169, 115, 98, 102, 172, 128, 140, 168, 160, 61, 178, 198, 69, 165, 170, 199, 190, 38, 154, 182, 47, 177, 191, 184, 180, 189, 161, 187, 147, 142, 78, 10, 186, 100, 145, 73, 95, 176, 201, 51, 83, 17, 173, 146]
private def price204 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget204 : PLift (gapBudget 204 price204 = 6921) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons204 : PLift (couponTotal (gaps 204 price204) 2 17 = 10349) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances204 : PLift (pop 17 (rowsMask (coords 204 perm204) 0) = 8640) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board204 : PriceWitness 204 := by
  apply certify (n := 204) perm204 price204 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget204.down,coupons204.down,distances204.down]
  decide

private def perm205 : List ℕ := [48, 95, 54, 129, 127, 43, 8, 25, 151, 138, 24, 96, 42, 51, 34, 52, 28, 72, 36, 60, 58, 105, 64, 41, 202, 1, 9, 37, 59, 166, 26, 83, 78, 74, 39, 2, 32, 11, 22, 130, 70, 16, 104, 177, 7, 128, 107, 29, 61, 71, 147, 67, 92, 20, 68, 122, 100, 121, 86, 165, 17, 111, 90, 31, 181, 150, 75, 3, 200, 126, 27, 66, 44, 12, 53, 45, 91, 76, 195, 82, 10, 6, 143, 21, 119, 79, 113, 97, 23, 179, 191, 15, 110, 77, 133, 0, 155, 85, 188, 87, 98, 93, 106, 81, 102, 47, 204, 57, 190, 109, 184, 62, 33, 193, 46, 176, 173, 63, 56, 201, 30, 125, 14, 154, 101, 137, 108, 19, 199, 80, 73, 189, 152, 84, 141, 38, 13, 120, 148, 162, 196, 124, 140, 158, 99, 183, 163, 94, 115, 55, 89, 203, 112, 65, 156, 186, 172, 69, 144, 157, 169, 135, 145, 49, 40, 174, 164, 117, 116, 50, 168, 159, 175, 180, 192, 132, 149, 187, 182, 185, 114, 197, 170, 18, 194, 161, 134, 167, 171, 146, 136, 118, 153, 198, 131, 35, 178, 123, 142, 5, 139, 103, 4, 88, 160]
private def price205 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget205 : PLift (gapBudget 205 price205 = 7083) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons205 : PLift (couponTotal (gaps 205 price205) 2 17 = 10349) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances205 : PLift (pop 17 (rowsMask (coords 205 perm205) 0) = 8745) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board205 : PriceWitness 205 := by
  apply certify (n := 205) perm205 price205 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget205.down,coupons205.down,distances205.down]
  decide

private def perm206 : List ℕ := [176, 166, 59, 167, 128, 81, 32, 162, 155, 150, 102, 181, 202, 138, 174, 152, 15, 161, 190, 132, 122, 145, 30, 131, 182, 198, 180, 164, 115, 160, 187, 201, 183, 96, 193, 137, 191, 129, 144, 203, 204, 109, 10, 165, 120, 184, 188, 179, 111, 94, 194, 168, 119, 156, 200, 57, 186, 73, 25, 149, 41, 139, 51, 91, 134, 175, 195, 153, 12, 178, 85, 177, 172, 192, 197, 112, 147, 89, 58, 170, 72, 141, 173, 105, 140, 199, 18, 135, 78, 154, 82, 63, 124, 86, 20, 163, 55, 61, 103, 49, 116, 142, 62, 79, 108, 189, 205, 27, 151, 64, 92, 117, 52, 46, 56, 76, 185, 118, 4, 39, 77, 14, 101, 22, 66, 75, 87, 159, 71, 43, 97, 157, 169, 121, 114, 26, 98, 6, 34, 95, 143, 130, 74, 5, 42, 127, 146, 90, 104, 110, 11, 19, 36, 69, 7, 3, 38, 125, 48, 2, 31, 24, 1, 100, 28, 84, 29, 21, 35, 17, 126, 107, 80, 196, 123, 93, 50, 0, 13, 70, 16, 88, 68, 65, 37, 9, 53, 47, 40, 106, 44, 33, 45, 54, 158, 136, 113, 8, 60, 171, 148, 133, 67, 99, 23, 83]
private def price206 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget206 : PLift (gapBudget 206 price206 = 7083) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons206 : PLift (couponTotal (gaps 206 price206) 2 17 = 10515) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances206 : PLift (pop 17 (rowsMask (coords 206 perm206) 0) = 8815) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board206 : PriceWitness 206 := by
  apply certify (n := 206) perm206 price206 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget206.down,coupons206.down,distances206.down]
  decide

private def perm207 : List ℕ := [78, 167, 29, 21, 88, 76, 7, 23, 42, 26, 8, 38, 57, 37, 31, 16, 43, 12, 147, 11, 36, 39, 97, 33, 68, 114, 19, 2, 22, 34, 4, 41, 28, 74, 193, 195, 103, 181, 47, 178, 154, 71, 100, 127, 126, 200, 164, 27, 82, 20, 35, 93, 65, 48, 101, 105, 206, 116, 52, 64, 190, 133, 56, 14, 96, 80, 152, 156, 70, 40, 3, 196, 191, 55, 108, 32, 10, 85, 77, 83, 180, 24, 49, 18, 25, 110, 129, 149, 153, 44, 9, 131, 120, 136, 50, 124, 128, 106, 73, 91, 95, 111, 125, 173, 13, 130, 67, 205, 30, 87, 81, 112, 145, 92, 177, 189, 75, 176, 66, 187, 69, 117, 171, 203, 194, 62, 58, 63, 175, 61, 53, 172, 139, 6, 84, 119, 155, 98, 188, 199, 132, 135, 168, 183, 142, 160, 134, 174, 5, 0, 59, 198, 113, 163, 102, 162, 185, 151, 99, 159, 186, 15, 202, 204, 144, 182, 1, 161, 94, 165, 104, 46, 143, 141, 17, 138, 109, 122, 45, 150, 148, 157, 86, 166, 184, 72, 121, 118, 197, 169, 54, 123, 158, 90, 192, 79, 170, 137, 201, 146, 60, 140, 89, 51, 179, 107, 115]
private def price207 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget207 : PLift (gapBudget 207 price207 = 11053) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons207 : PLift (couponTotal (gaps 207 price207) 3 17 = 15538) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances207 : PLift (pop 17 (rowsMask (coords 207 perm207) 0) = 8879) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board207 : PriceWitness 207 := by
  apply certify (n := 207) perm207 price207 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget207.down,coupons207.down,distances207.down]
  decide

private def perm208 : List ℕ := [116, 195, 152, 140, 134, 115, 153, 137, 135, 128, 202, 62, 159, 126, 149, 190, 185, 182, 179, 183, 180, 160, 194, 187, 144, 129, 143, 189, 71, 32, 165, 173, 198, 127, 33, 199, 170, 95, 154, 155, 89, 111, 147, 151, 0, 91, 203, 60, 162, 191, 148, 119, 174, 157, 206, 79, 58, 205, 181, 207, 96, 37, 142, 166, 68, 110, 188, 90, 186, 161, 120, 9, 130, 156, 177, 125, 108, 30, 3, 64, 109, 11, 138, 201, 86, 158, 171, 175, 164, 150, 6, 168, 18, 141, 133, 100, 145, 83, 107, 197, 146, 24, 77, 67, 172, 31, 176, 87, 117, 104, 196, 39, 78, 136, 45, 103, 13, 184, 74, 167, 124, 46, 1, 200, 70, 204, 99, 114, 84, 15, 42, 106, 101, 61, 94, 21, 75, 92, 113, 193, 7, 19, 131, 163, 36, 54, 178, 82, 73, 93, 169, 44, 2, 59, 98, 43, 192, 121, 53, 80, 52, 34, 41, 63, 85, 23, 26, 8, 123, 132, 88, 14, 10, 25, 50, 139, 5, 17, 57, 35, 27, 69, 56, 38, 20, 47, 48, 51, 66, 55, 118, 40, 16, 49, 29, 112, 81, 12, 22, 122, 102, 65, 76, 105, 4, 72, 97, 28]
private def price208 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget208 : PLift (gapBudget 208 price208 = 7186) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons208 : PLift (couponTotal (gaps 208 price208) 2 17 = 10750) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances208 : PLift (pop 17 (rowsMask (coords 208 perm208) 0) = 8974) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board208 : PriceWitness 208 := by
  apply certify (n := 208) perm208 price208 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget208.down,coupons208.down,distances208.down]
  decide

private def perm209 : List ℕ := [78, 62, 70, 22, 58, 33, 21, 152, 54, 0, 46, 77, 5, 2, 202, 66, 127, 79, 92, 61, 39, 1, 40, 52, 16, 136, 57, 124, 55, 193, 156, 174, 59, 80, 130, 91, 89, 60, 37, 45, 115, 44, 17, 42, 68, 112, 30, 140, 106, 73, 4, 34, 12, 67, 51, 36, 43, 100, 32, 128, 84, 11, 148, 111, 75, 205, 50, 182, 183, 53, 64, 147, 29, 24, 25, 119, 48, 74, 120, 113, 15, 6, 98, 56, 166, 3, 41, 171, 93, 88, 38, 141, 203, 23, 81, 86, 7, 188, 108, 28, 20, 49, 143, 110, 190, 125, 168, 63, 160, 116, 18, 65, 118, 72, 142, 175, 194, 26, 153, 139, 187, 158, 95, 144, 155, 137, 129, 126, 47, 207, 96, 149, 176, 85, 71, 76, 90, 83, 167, 172, 177, 114, 201, 179, 165, 192, 145, 123, 31, 97, 122, 134, 27, 94, 117, 109, 191, 178, 181, 186, 131, 69, 208, 87, 197, 101, 169, 198, 189, 196, 170, 135, 199, 104, 82, 157, 151, 173, 195, 204, 13, 10, 121, 164, 8, 107, 132, 103, 138, 159, 150, 200, 133, 14, 206, 35, 162, 163, 161, 180, 146, 185, 184, 99, 19, 9, 105, 102, 154]
private def price209 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget209 : PLift (gapBudget 209 price209 = 11302) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons209 : PLift (couponTotal (gaps 209 price209) 3 17 = 15792) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances209 : PLift (pop 17 (rowsMask (coords 209 perm209) 0) = 9042) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board209 : PriceWitness 209 := by
  apply certify (n := 209) perm209 price209 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget209.down,coupons209.down,distances209.down]
  decide

private def perm210 : List ℕ := [141, 62, 71, 18, 75, 25, 30, 11, 42, 76, 33, 24, 51, 73, 81, 68, 17, 21, 63, 66, 32, 8, 60, 54, 202, 55, 15, 96, 20, 112, 88, 13, 27, 149, 35, 87, 70, 89, 2, 39, 189, 134, 61, 136, 50, 194, 64, 19, 23, 10, 80, 129, 195, 14, 107, 79, 91, 209, 43, 34, 52, 166, 115, 182, 28, 67, 44, 124, 86, 22, 117, 65, 77, 110, 146, 171, 59, 56, 93, 137, 201, 118, 36, 168, 114, 103, 1, 82, 121, 143, 99, 160, 9, 4, 74, 6, 106, 31, 40, 128, 159, 127, 135, 155, 38, 57, 26, 85, 148, 45, 5, 165, 108, 95, 123, 78, 156, 58, 97, 186, 90, 49, 47, 151, 29, 53, 187, 188, 72, 164, 208, 122, 157, 204, 113, 140, 191, 98, 142, 154, 7, 150, 169, 125, 178, 198, 197, 133, 200, 109, 46, 162, 207, 116, 37, 172, 175, 16, 180, 104, 174, 102, 132, 153, 176, 203, 193, 83, 105, 183, 173, 205, 199, 167, 179, 161, 130, 48, 120, 196, 206, 190, 144, 101, 84, 0, 192, 163, 147, 126, 41, 184, 152, 131, 94, 185, 145, 177, 12, 139, 170, 100, 3, 158, 119, 111, 138, 69, 181, 92]
private def price210 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget210 : PLift (gapBudget 210 price210 = 11416) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons210 : PLift (couponTotal (gaps 210 price210) 3 17 = 15925) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances210 : PLift (pop 17 (rowsMask (coords 210 perm210) 0) = 9129) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board210 : PriceWitness 210 := by
  apply certify (n := 210) perm210 price210 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget210.down,coupons210.down,distances210.down]
  decide

private def perm211 : List ℕ := [57, 6, 36, 33, 124, 34, 101, 61, 89, 49, 31, 17, 81, 48, 154, 29, 56, 51, 45, 70, 4, 155, 109, 63, 47, 8, 177, 68, 15, 0, 12, 62, 86, 90, 22, 65, 23, 140, 26, 42, 59, 43, 169, 189, 112, 10, 3, 77, 104, 69, 78, 66, 53, 11, 30, 9, 127, 98, 37, 38, 13, 106, 20, 60, 28, 115, 107, 117, 208, 14, 178, 67, 83, 27, 139, 40, 171, 187, 91, 206, 80, 41, 32, 1, 121, 97, 94, 126, 156, 24, 113, 162, 132, 5, 79, 193, 103, 105, 44, 7, 202, 55, 2, 54, 181, 174, 176, 190, 64, 161, 96, 18, 114, 52, 95, 123, 172, 102, 204, 143, 74, 133, 166, 158, 179, 167, 196, 151, 108, 198, 147, 134, 200, 191, 146, 141, 153, 195, 75, 148, 207, 99, 145, 87, 209, 21, 85, 144, 39, 84, 119, 16, 137, 25, 135, 170, 182, 184, 50, 93, 205, 73, 72, 76, 19, 118, 92, 136, 138, 100, 110, 71, 82, 152, 185, 183, 120, 210, 159, 125, 128, 173, 186, 203, 164, 131, 130, 157, 168, 88, 58, 129, 192, 163, 199, 197, 194, 201, 122, 111, 180, 35, 149, 188, 160, 175, 116, 142, 165, 150, 46]
private def price211 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget211 : PLift (gapBudget 211 price211 = 7456) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons211 : PLift (couponTotal (gaps 211 price211) 2 17 = 10983) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances211 : PLift (pop 17 (rowsMask (coords 211 perm211) 0) = 9222) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board211 : PriceWitness 211 := by
  apply certify (n := 211) perm211 price211 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget211.down,coupons211.down,distances211.down]
  decide

private def perm212 : List ℕ := [25, 125, 16, 33, 66, 12, 91, 207, 156, 27, 55, 68, 74, 73, 8, 69, 31, 5, 49, 101, 120, 53, 203, 92, 54, 128, 6, 19, 61, 119, 52, 41, 140, 174, 96, 85, 118, 1, 147, 131, 23, 58, 40, 47, 7, 167, 59, 4, 107, 161, 134, 26, 79, 9, 129, 3, 51, 37, 42, 83, 103, 177, 175, 11, 168, 46, 18, 30, 36, 28, 136, 20, 84, 71, 29, 149, 108, 65, 148, 14, 45, 157, 93, 122, 64, 77, 67, 50, 21, 163, 38, 166, 123, 57, 86, 62, 184, 206, 135, 88, 127, 35, 105, 76, 44, 72, 87, 171, 150, 13, 15, 10, 24, 56, 124, 209, 102, 190, 130, 133, 97, 115, 34, 195, 151, 113, 17, 182, 60, 172, 169, 94, 198, 100, 63, 78, 89, 98, 32, 205, 162, 155, 158, 75, 170, 99, 199, 80, 183, 81, 139, 196, 132, 192, 178, 116, 208, 137, 22, 111, 82, 164, 201, 173, 39, 152, 142, 176, 211, 186, 48, 189, 191, 145, 202, 187, 144, 204, 160, 210, 0, 200, 181, 95, 70, 117, 110, 193, 180, 197, 159, 114, 153, 194, 112, 141, 104, 146, 185, 106, 165, 179, 126, 43, 121, 109, 138, 2, 90, 143, 188, 154]
private def price212 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget212 : PLift (gapBudget 212 price212 = 11613) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons212 : PLift (couponTotal (gaps 212 price212) 3 17 = 16246) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances212 : PLift (pop 17 (rowsMask (coords 212 perm212) 0) = 9297) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board212 : PriceWitness 212 := by
  apply certify (n := 212) perm212 price212 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget212.down,coupons212.down,distances212.down]
  decide

private def perm213 : List ℕ := [210, 19, 179, 159, 62, 79, 15, 7, 41, 52, 185, 53, 42, 143, 80, 95, 9, 11, 34, 65, 205, 21, 74, 8, 35, 97, 76, 68, 25, 156, 36, 4, 23, 16, 140, 2, 92, 13, 126, 20, 33, 147, 174, 198, 44, 17, 67, 38, 90, 194, 47, 56, 5, 84, 10, 28, 30, 57, 96, 129, 61, 163, 85, 127, 18, 125, 6, 81, 22, 166, 104, 48, 40, 169, 12, 150, 114, 63, 43, 111, 26, 1, 51, 164, 77, 24, 50, 120, 54, 49, 101, 137, 59, 102, 167, 72, 29, 133, 121, 170, 155, 168, 93, 31, 86, 55, 187, 183, 191, 118, 14, 135, 130, 60, 75, 132, 207, 94, 45, 153, 149, 66, 73, 201, 171, 32, 70, 39, 46, 103, 110, 0, 190, 116, 141, 211, 98, 195, 162, 37, 119, 204, 157, 160, 146, 192, 117, 88, 112, 105, 199, 100, 202, 124, 148, 142, 123, 200, 182, 208, 58, 161, 152, 209, 206, 87, 3, 122, 172, 151, 212, 196, 71, 197, 178, 78, 106, 107, 64, 186, 181, 189, 203, 109, 165, 108, 184, 69, 158, 193, 176, 139, 91, 180, 154, 134, 128, 175, 145, 113, 89, 83, 188, 177, 138, 115, 99, 82, 173, 131, 136, 144, 27]
private def price213 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget213 : PLift (gapBudget 213 price213 = 7624) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons213 : PLift (couponTotal (gaps 213 price213) 2 17 = 11158) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances213 : PLift (pop 17 (rowsMask (coords 213 perm213) 0) = 9393) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board213 : PriceWitness 213 := by
  apply certify (n := 213) perm213 price213 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget213.down,coupons213.down,distances213.down]
  decide

private def perm214 : List ℕ := [88, 107, 114, 180, 119, 203, 137, 167, 139, 168, 211, 197, 144, 155, 182, 33, 206, 132, 175, 74, 200, 201, 123, 121, 143, 204, 160, 99, 156, 128, 66, 146, 179, 1, 158, 148, 112, 149, 194, 86, 65, 142, 176, 192, 152, 170, 37, 154, 141, 184, 187, 103, 205, 162, 163, 198, 105, 135, 157, 185, 120, 190, 127, 101, 136, 26, 12, 188, 186, 116, 63, 115, 147, 49, 53, 87, 29, 40, 138, 90, 108, 6, 164, 150, 4, 93, 195, 54, 177, 165, 118, 213, 95, 8, 79, 183, 131, 43, 199, 78, 133, 173, 61, 111, 124, 30, 212, 18, 196, 64, 126, 70, 71, 145, 151, 91, 130, 181, 85, 52, 122, 39, 51, 80, 169, 104, 171, 191, 73, 159, 24, 109, 83, 140, 57, 189, 17, 84, 102, 76, 67, 14, 209, 27, 28, 32, 25, 69, 59, 174, 92, 44, 56, 20, 34, 153, 19, 81, 48, 166, 31, 89, 161, 98, 110, 23, 113, 96, 193, 75, 11, 36, 82, 172, 50, 21, 9, 41, 77, 100, 2, 60, 13, 5, 97, 134, 3, 72, 45, 10, 7, 58, 55, 68, 35, 15, 46, 208, 16, 47, 129, 202, 210, 0, 22, 125, 207, 62, 42, 38, 117, 178, 106, 94]
private def price214 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget214 : PLift (gapBudget 214 price214 = 11785) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons214 : PLift (couponTotal (gaps 214 price214) 3 17 = 16582) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances214 : PLift (pop 17 (rowsMask (coords 214 perm214) 0) = 9458) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board214 : PriceWitness 214 := by
  apply certify (n := 214) perm214 price214 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget214.down,coupons214.down,distances214.down]
  decide

private def perm215 : List ℕ := [206, 213, 155, 138, 127, 61, 136, 150, 135, 107, 132, 76, 183, 178, 196, 65, 99, 208, 162, 211, 72, 113, 188, 214, 191, 149, 128, 200, 153, 58, 190, 202, 168, 212, 199, 35, 171, 205, 88, 207, 184, 157, 174, 182, 164, 108, 154, 185, 172, 114, 117, 11, 173, 143, 37, 133, 118, 141, 198, 84, 102, 87, 120, 20, 104, 197, 158, 67, 103, 3, 7, 161, 145, 106, 137, 122, 203, 119, 152, 95, 97, 194, 30, 192, 140, 210, 167, 175, 204, 159, 66, 131, 70, 179, 18, 180, 45, 121, 10, 73, 101, 166, 115, 28, 94, 80, 50, 64, 105, 181, 112, 116, 43, 177, 187, 123, 86, 146, 56, 144, 126, 51, 124, 151, 12, 53, 147, 139, 6, 49, 156, 9, 111, 209, 93, 31, 29, 47, 15, 8, 46, 201, 52, 48, 165, 170, 79, 176, 0, 160, 125, 54, 42, 169, 78, 163, 129, 62, 83, 81, 148, 5, 74, 17, 38, 85, 130, 1, 57, 26, 2, 90, 63, 24, 21, 195, 16, 19, 189, 68, 75, 134, 22, 33, 14, 98, 110, 13, 186, 41, 69, 77, 32, 4, 36, 25, 91, 59, 34, 142, 44, 89, 27, 23, 96, 100, 60, 92, 55, 193, 71, 82, 109, 40, 39]
private def price215 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxRecDepth 100000 in
private def budget215 : PLift (gapBudget 215 price215 = 15905) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons215 : PLift (couponTotal (gaps 215 price215) 4 17 = 22232) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances215 : PLift (pop 17 (rowsMask (coords 215 perm215) 0) = 9538) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board215 : PriceWitness 215 := by
  apply certify (n := 215) perm215 price215 4 17 rfl rfl (by decide) rfl (by decide)
  rw [budget215.down,coupons215.down,distances215.down]
  decide

private def perm216 : List ℕ := [62, 83, 28, 58, 50, 177, 21, 108, 45, 6, 31, 89, 38, 42, 59, 24, 76, 55, 103, 149, 18, 69, 172, 175, 72, 48, 26, 44, 134, 57, 82, 10, 13, 36, 146, 143, 35, 5, 25, 54, 151, 41, 147, 71, 0, 52, 40, 53, 61, 188, 34, 30, 8, 73, 199, 77, 111, 120, 68, 133, 19, 158, 95, 125, 166, 186, 67, 3, 49, 92, 171, 91, 75, 126, 179, 98, 130, 93, 150, 145, 79, 27, 106, 161, 22, 37, 107, 63, 141, 56, 119, 85, 33, 20, 96, 102, 117, 97, 60, 157, 4, 11, 135, 139, 115, 2, 1, 152, 128, 86, 180, 105, 167, 113, 14, 170, 81, 205, 184, 137, 7, 12, 80, 109, 174, 9, 165, 90, 94, 122, 196, 136, 194, 212, 32, 101, 65, 210, 23, 142, 156, 121, 104, 197, 78, 193, 159, 99, 140, 153, 195, 74, 187, 213, 131, 215, 214, 16, 164, 112, 155, 64, 118, 88, 116, 208, 203, 211, 209, 182, 144, 138, 110, 129, 173, 181, 185, 51, 206, 123, 17, 163, 204, 178, 207, 66, 176, 200, 192, 15, 198, 46, 154, 201, 148, 47, 202, 124, 169, 189, 160, 132, 87, 191, 168, 100, 84, 29, 162, 43, 183, 127, 39, 114, 190, 70]
private def price216 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget216 : PLift (gapBudget 216 price216 = 12042) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons216 : PLift (couponTotal (gaps 216 price216) 3 17 = 16838) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances216 : PLift (pop 17 (rowsMask (coords 216 perm216) 0) = 9641) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board216 : PriceWitness 216 := by
  apply certify (n := 216) perm216 price216 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget216.down,coupons216.down,distances216.down]
  decide

private def perm217 : List ℕ := [120, 128, 136, 134, 189, 124, 132, 143, 26, 188, 3, 167, 171, 133, 195, 206, 173, 179, 37, 182, 213, 177, 156, 71, 207, 196, 96, 80, 165, 194, 130, 126, 109, 158, 142, 200, 209, 210, 110, 159, 140, 108, 12, 90, 11, 137, 151, 162, 75, 76, 184, 138, 166, 70, 113, 38, 21, 135, 141, 152, 216, 144, 161, 180, 197, 181, 129, 146, 155, 50, 79, 91, 203, 28, 30, 211, 153, 178, 205, 169, 212, 168, 139, 204, 199, 49, 186, 150, 145, 208, 183, 7, 149, 174, 54, 191, 116, 69, 119, 64, 56, 121, 187, 84, 202, 163, 131, 122, 83, 66, 57, 89, 4, 114, 115, 164, 42, 29, 215, 111, 198, 22, 61, 170, 51, 58, 100, 127, 175, 98, 60, 106, 88, 78, 172, 112, 92, 192, 68, 20, 118, 32, 31, 157, 23, 201, 52, 10, 73, 86, 147, 160, 102, 8, 34, 148, 45, 81, 41, 6, 5, 2, 94, 39, 123, 0, 77, 82, 176, 190, 193, 44, 33, 185, 14, 62, 18, 154, 1, 43, 95, 55, 99, 72, 59, 17, 117, 16, 125, 19, 87, 85, 40, 24, 9, 63, 104, 101, 13, 65, 97, 48, 214, 53, 25, 93, 105, 15, 107, 46, 47, 27, 67, 36, 74, 35, 103]
private def price217 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget217 : PLift (gapBudget 217 price217 = 12126) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons217 : PLift (couponTotal (gaps 217 price217) 3 17 = 17012) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances217 : PLift (pop 17 (rowsMask (coords 217 perm217) 0) = 9727) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board217 : PriceWitness 217 := by
  apply certify (n := 217) perm217 price217 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget217.down,coupons217.down,distances217.down]
  decide

private def perm218 : List ℕ := [101, 138, 206, 189, 166, 30, 3, 172, 122, 198, 194, 127, 119, 155, 156, 38, 192, 212, 169, 31, 73, 197, 137, 126, 143, 50, 175, 204, 124, 185, 130, 144, 203, 153, 173, 57, 112, 157, 171, 208, 174, 118, 139, 186, 177, 133, 43, 170, 92, 207, 90, 205, 5, 121, 183, 76, 22, 104, 211, 199, 36, 91, 106, 209, 117, 78, 114, 148, 195, 95, 142, 71, 201, 149, 193, 87, 191, 152, 110, 217, 176, 131, 161, 125, 70, 115, 146, 80, 140, 16, 181, 40, 105, 13, 214, 44, 213, 63, 187, 165, 96, 141, 107, 200, 45, 88, 202, 154, 86, 135, 145, 134, 128, 67, 182, 167, 151, 111, 108, 79, 1, 72, 42, 160, 53, 190, 116, 61, 129, 10, 84, 37, 216, 34, 77, 6, 215, 35, 100, 28, 14, 168, 46, 25, 11, 65, 52, 136, 75, 39, 113, 103, 188, 159, 74, 81, 94, 147, 33, 184, 59, 2, 20, 23, 180, 9, 54, 178, 99, 18, 98, 93, 123, 85, 26, 56, 32, 69, 132, 179, 58, 62, 7, 48, 97, 8, 150, 55, 158, 27, 82, 120, 102, 47, 66, 68, 0, 19, 29, 41, 4, 24, 83, 64, 21, 210, 12, 196, 60, 164, 89, 17, 163, 162, 49, 51, 109, 15]
private def price218 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget218 : PLift (gapBudget 218 price218 = 12244) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons218 : PLift (couponTotal (gaps 218 price218) 3 17 = 17165) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances218 : PLift (pop 17 (rowsMask (coords 218 perm218) 0) = 9810) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board218 : PriceWitness 218 := by
  apply certify (n := 218) perm218 price218 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget218.down,coupons218.down,distances218.down]
  decide

private def perm219 : List ℕ := [150, 40, 146, 145, 11, 174, 105, 168, 176, 207, 181, 192, 0, 111, 187, 183, 5, 125, 143, 95, 129, 188, 151, 39, 186, 200, 122, 62, 193, 178, 104, 213, 196, 171, 77, 180, 157, 123, 56, 162, 191, 132, 195, 158, 218, 96, 118, 166, 212, 182, 199, 79, 201, 148, 167, 159, 152, 208, 161, 189, 30, 216, 153, 205, 43, 87, 142, 80, 179, 70, 127, 134, 204, 198, 106, 117, 109, 190, 110, 140, 6, 197, 42, 66, 58, 27, 93, 185, 211, 35, 18, 177, 46, 128, 184, 101, 144, 131, 203, 156, 88, 71, 135, 16, 202, 124, 115, 45, 90, 206, 133, 160, 34, 108, 92, 102, 44, 49, 119, 147, 136, 165, 97, 1, 130, 78, 155, 210, 173, 21, 194, 139, 52, 114, 126, 169, 94, 83, 10, 13, 75, 50, 7, 214, 60, 138, 103, 84, 164, 85, 38, 149, 19, 170, 154, 26, 215, 2, 67, 12, 28, 112, 17, 163, 8, 217, 113, 76, 22, 89, 23, 41, 32, 72, 98, 81, 47, 175, 107, 69, 209, 74, 36, 57, 53, 141, 68, 59, 65, 82, 48, 33, 29, 86, 137, 9, 51, 91, 25, 20, 121, 116, 73, 54, 3, 15, 63, 14, 64, 55, 99, 4, 100, 172, 24, 61, 31, 120, 37]
private def price219 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget219 : PLift (gapBudget 219 price219 = 12363) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons219 : PLift (couponTotal (gaps 219 price219) 3 17 = 17308) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances219 : PLift (pop 17 (rowsMask (coords 219 perm219) 0) = 9902) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board219 : PriceWitness 219 := by
  apply certify (n := 219) perm219 price219 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget219.down,coupons219.down,distances219.down]
  decide

private def perm220 : List ℕ := [47, 59, 23, 55, 43, 19, 14, 21, 210, 88, 26, 81, 169, 30, 28, 44, 24, 5, 18, 93, 48, 76, 118, 63, 15, 36, 37, 204, 117, 22, 39, 29, 38, 130, 158, 65, 107, 25, 3, 7, 145, 4, 149, 140, 32, 86, 52, 35, 6, 58, 167, 17, 194, 66, 185, 60, 112, 80, 49, 68, 0, 87, 83, 40, 69, 125, 8, 164, 51, 129, 71, 61, 73, 122, 72, 197, 170, 84, 136, 219, 92, 78, 119, 90, 124, 108, 201, 111, 182, 53, 193, 102, 135, 217, 54, 208, 70, 105, 64, 171, 50, 45, 85, 56, 198, 144, 13, 116, 31, 67, 120, 150, 77, 104, 180, 82, 11, 127, 9, 123, 214, 110, 33, 75, 190, 152, 41, 139, 98, 215, 192, 2, 97, 172, 94, 207, 212, 155, 132, 16, 173, 57, 106, 165, 160, 213, 200, 46, 121, 91, 115, 74, 191, 184, 131, 177, 89, 211, 216, 96, 162, 168, 10, 166, 146, 187, 206, 101, 109, 203, 209, 188, 143, 34, 195, 1, 141, 138, 27, 126, 148, 196, 156, 42, 100, 179, 12, 163, 142, 186, 202, 128, 157, 183, 62, 178, 189, 133, 199, 95, 137, 159, 181, 79, 99, 154, 114, 175, 218, 176, 103, 20, 151, 205, 134, 153, 113, 161, 174, 147]
private def price220 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget220 : PLift (gapBudget 220 price220 = 12506) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons220 : PLift (couponTotal (gaps 220 price220) 3 17 = 17432) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances220 : PLift (pop 17 (rowsMask (coords 220 perm220) 0) = 9991) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board220 : PriceWitness 220 := by
  apply certify (n := 220) perm220 price220 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget220.down,coupons220.down,distances220.down]
  decide

private def perm221 : List ℕ := [190, 115, 186, 191, 182, 167, 143, 161, 148, 201, 215, 140, 158, 81, 177, 85, 178, 86, 195, 78, 189, 39, 156, 207, 203, 26, 180, 206, 213, 202, 100, 145, 153, 184, 157, 187, 125, 151, 138, 63, 205, 37, 171, 160, 192, 104, 90, 141, 105, 174, 194, 172, 112, 168, 95, 71, 56, 130, 166, 159, 152, 220, 43, 181, 200, 150, 209, 196, 57, 113, 142, 33, 136, 183, 65, 147, 199, 124, 12, 155, 72, 106, 107, 210, 128, 217, 94, 10, 144, 38, 165, 129, 198, 121, 19, 116, 137, 218, 88, 123, 212, 193, 208, 16, 51, 132, 40, 103, 48, 219, 139, 41, 52, 162, 93, 185, 7, 99, 77, 91, 170, 118, 44, 92, 108, 54, 110, 176, 47, 188, 8, 134, 114, 179, 133, 53, 154, 35, 87, 120, 175, 73, 0, 60, 135, 109, 111, 2, 32, 31, 197, 67, 169, 18, 6, 83, 164, 69, 117, 1, 28, 101, 22, 27, 59, 173, 204, 29, 89, 146, 9, 42, 211, 102, 50, 64, 131, 75, 5, 62, 23, 127, 80, 21, 24, 66, 98, 25, 214, 122, 58, 15, 20, 74, 36, 46, 17, 3, 14, 4, 216, 126, 11, 97, 163, 79, 30, 55, 82, 13, 96, 68, 76, 49, 119, 34, 61, 45, 70, 149, 84]
private def price221 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget221 : PLift (gapBudget 221 price221 = 8218) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons221 : PLift (couponTotal (gaps 221 price221) 2 17 = 11972) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances221 : PLift (pop 17 (rowsMask (coords 221 perm221) 0) = 10109) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board221 : PriceWitness 221 := by
  apply certify (n := 221) perm221 price221 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget221.down,coupons221.down,distances221.down]
  decide

private def perm222 : List ℕ := [161, 164, 165, 64, 183, 62, 45, 78, 86, 25, 27, 28, 41, 33, 26, 58, 47, 10, 188, 73, 24, 90, 60, 1, 74, 216, 76, 49, 36, 99, 13, 42, 19, 145, 106, 55, 30, 82, 31, 8, 12, 40, 100, 34, 146, 23, 20, 112, 94, 89, 116, 72, 140, 210, 66, 17, 133, 155, 51, 118, 104, 22, 0, 81, 79, 122, 9, 21, 16, 119, 56, 35, 150, 107, 114, 65, 196, 43, 61, 98, 52, 5, 2, 69, 169, 18, 108, 32, 207, 48, 80, 148, 3, 157, 95, 149, 92, 93, 84, 135, 96, 111, 132, 195, 144, 7, 75, 190, 63, 59, 179, 136, 102, 167, 101, 130, 124, 11, 134, 173, 37, 138, 219, 158, 197, 141, 126, 151, 71, 147, 220, 127, 54, 208, 53, 176, 221, 67, 137, 131, 68, 213, 180, 87, 105, 88, 206, 166, 182, 97, 120, 212, 115, 211, 172, 204, 113, 186, 4, 77, 162, 142, 200, 153, 110, 209, 159, 170, 39, 160, 194, 154, 121, 117, 217, 202, 181, 184, 156, 177, 38, 203, 174, 152, 171, 143, 83, 139, 189, 187, 198, 91, 178, 185, 125, 85, 192, 214, 175, 123, 6, 201, 15, 199, 50, 29, 109, 57, 193, 205, 128, 44, 218, 129, 168, 215, 191, 14, 103, 163, 70, 46]
private def price222 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget222 : PLift (gapBudget 222 price222 = 8275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons222 : PLift (couponTotal (gaps 222 price222) 2 17 = 12089) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances222 : PLift (pop 17 (rowsMask (coords 222 perm222) 0) = 10184) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board222 : PriceWitness 222 := by
  apply certify (n := 222) perm222 price222 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget222.down,coupons222.down,distances222.down]
  decide

private def perm223 : List ℕ := [176, 25, 11, 9, 108, 157, 24, 17, 46, 10, 161, 32, 67, 82, 90, 70, 40, 80, 62, 86, 15, 217, 54, 101, 8, 43, 84, 66, 64, 63, 52, 79, 185, 103, 0, 21, 50, 112, 203, 55, 106, 212, 7, 13, 19, 193, 163, 200, 109, 38, 56, 166, 77, 73, 99, 6, 118, 23, 29, 35, 136, 49, 3, 45, 87, 5, 149, 81, 20, 18, 91, 89, 12, 75, 147, 26, 155, 61, 28, 51, 31, 4, 152, 78, 69, 76, 34, 126, 113, 181, 164, 169, 133, 2, 30, 177, 44, 178, 206, 48, 146, 53, 122, 153, 140, 123, 59, 120, 96, 117, 42, 97, 58, 199, 33, 36, 148, 168, 134, 196, 174, 121, 98, 189, 14, 93, 71, 127, 102, 129, 154, 132, 159, 216, 143, 94, 180, 95, 47, 172, 139, 195, 128, 141, 215, 198, 88, 39, 219, 170, 110, 130, 218, 209, 107, 65, 156, 145, 104, 201, 1, 83, 60, 207, 100, 160, 182, 37, 150, 175, 214, 131, 41, 187, 135, 222, 191, 208, 210, 197, 165, 137, 173, 57, 192, 16, 220, 183, 85, 202, 105, 205, 171, 142, 162, 74, 204, 144, 190, 72, 124, 211, 213, 194, 186, 158, 68, 119, 138, 92, 221, 151, 179, 184, 116, 188, 22, 114, 111, 167, 125, 27, 115]
private def price223 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget223 : PLift (gapBudget 223 price223 = 13192) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons223 : PLift (couponTotal (gaps 223 price223) 3 17 = 17531) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances223 : PLift (pop 17 (rowsMask (coords 223 perm223) 0) = 10271) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board223 : PriceWitness 223 := by
  apply certify (n := 223) perm223 price223 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget223.down,coupons223.down,distances223.down]
  decide

private def perm224 : List ℕ := [76, 4, 143, 32, 15, 46, 163, 24, 107, 73, 104, 34, 82, 20, 68, 27, 79, 33, 75, 13, 204, 126, 74, 96, 57, 0, 19, 153, 35, 53, 50, 145, 7, 41, 93, 30, 200, 94, 42, 18, 194, 108, 61, 118, 48, 91, 28, 31, 25, 45, 21, 1, 16, 69, 52, 86, 47, 67, 63, 146, 70, 164, 110, 121, 22, 11, 65, 124, 17, 23, 117, 102, 55, 9, 141, 39, 92, 49, 179, 116, 64, 181, 180, 87, 171, 90, 38, 175, 129, 8, 66, 81, 190, 172, 88, 5, 135, 72, 97, 209, 56, 215, 119, 14, 201, 109, 210, 44, 111, 29, 26, 149, 203, 2, 43, 158, 12, 132, 59, 161, 120, 170, 71, 122, 114, 58, 36, 51, 144, 136, 212, 152, 192, 183, 3, 112, 140, 137, 84, 219, 54, 6, 216, 148, 187, 162, 98, 208, 139, 37, 128, 220, 198, 89, 80, 177, 205, 197, 127, 100, 113, 101, 213, 178, 105, 182, 217, 221, 134, 125, 142, 95, 206, 207, 199, 147, 166, 195, 168, 106, 155, 130, 40, 167, 77, 193, 189, 103, 218, 211, 202, 150, 85, 184, 174, 10, 214, 165, 156, 60, 191, 157, 78, 138, 62, 123, 133, 154, 176, 223, 159, 222, 151, 196, 188, 173, 186, 185, 83, 115, 160, 169, 131, 99]
private def price224 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget224 : PLift (gapBudget 224 price224 = 8501) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons224 : PLift (couponTotal (gaps 224 price224) 2 17 = 12231) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances224 : PLift (pop 17 (rowsMask (coords 224 perm224) 0) = 10367) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board224 : PriceWitness 224 := by
  apply certify (n := 224) perm224 price224 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget224.down,coupons224.down,distances224.down]
  decide

private def perm225 : List ℕ := [93, 123, 20, 54, 193, 58, 33, 100, 67, 14, 146, 156, 9, 142, 48, 81, 73, 3, 78, 96, 32, 69, 35, 74, 94, 79, 46, 49, 63, 75, 191, 22, 37, 26, 68, 36, 102, 17, 71, 2, 173, 0, 55, 87, 13, 106, 65, 59, 154, 215, 5, 18, 109, 127, 41, 90, 52, 64, 107, 76, 47, 21, 149, 224, 45, 113, 179, 77, 61, 8, 164, 204, 125, 39, 147, 72, 27, 85, 11, 19, 131, 172, 122, 62, 44, 183, 50, 117, 28, 119, 182, 86, 206, 139, 88, 53, 6, 144, 43, 192, 30, 130, 171, 57, 38, 222, 158, 84, 56, 205, 95, 196, 201, 7, 134, 70, 10, 1, 135, 66, 217, 40, 133, 152, 108, 169, 118, 140, 185, 207, 23, 159, 114, 128, 16, 197, 221, 176, 212, 82, 105, 170, 99, 124, 145, 103, 166, 60, 210, 31, 111, 151, 83, 116, 24, 129, 161, 165, 143, 4, 220, 174, 211, 194, 137, 162, 80, 155, 89, 202, 12, 126, 101, 98, 112, 104, 199, 136, 203, 167, 214, 15, 163, 160, 184, 218, 121, 97, 200, 213, 209, 141, 177, 91, 110, 186, 181, 178, 180, 42, 92, 198, 168, 223, 150, 51, 188, 216, 190, 189, 187, 34, 153, 148, 115, 195, 25, 175, 138, 208, 157, 120, 219, 29, 132]
private def price225 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxRecDepth 100000 in
private def budget225 : PLift (gapBudget 225 price225 = 17955) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons225 : PLift (couponTotal (gaps 225 price225) 4 17 = 23679) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances225 : PLift (pop 17 (rowsMask (coords 225 perm225) 0) = 10426) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board225 : PriceWitness 225 := by
  apply certify (n := 225) perm225 price225 4 17 rfl rfl (by decide) rfl (by decide)
  rw [budget225.down,coupons225.down,distances225.down]
  decide

private def perm226 : List ℕ := [84, 120, 63, 49, 91, 174, 214, 65, 48, 136, 31, 60, 52, 26, 126, 7, 104, 80, 200, 46, 79, 90, 85, 39, 69, 99, 27, 32, 116, 111, 45, 55, 70, 38, 130, 50, 68, 75, 25, 42, 14, 127, 162, 115, 21, 22, 192, 93, 20, 108, 10, 23, 53, 29, 76, 64, 33, 184, 43, 51, 11, 40, 67, 9, 16, 206, 159, 98, 110, 77, 187, 117, 8, 19, 54, 35, 56, 101, 24, 61, 97, 13, 78, 151, 195, 161, 92, 37, 28, 218, 12, 100, 44, 83, 47, 204, 95, 224, 59, 190, 147, 58, 66, 128, 137, 158, 0, 129, 4, 86, 3, 138, 62, 152, 112, 30, 146, 144, 143, 165, 160, 150, 181, 215, 102, 107, 156, 154, 148, 57, 193, 18, 219, 153, 145, 36, 106, 82, 164, 178, 6, 166, 163, 203, 212, 96, 149, 169, 183, 225, 103, 216, 208, 34, 132, 135, 173, 199, 168, 185, 88, 121, 176, 177, 125, 171, 124, 81, 2, 189, 87, 191, 114, 141, 180, 140, 194, 74, 142, 109, 15, 179, 123, 223, 188, 118, 113, 89, 1, 198, 73, 122, 196, 202, 105, 17, 186, 41, 155, 72, 201, 220, 175, 205, 167, 182, 210, 134, 211, 133, 221, 131, 222, 139, 170, 172, 71, 213, 157, 94, 5, 207, 119, 197, 217, 209]
private def price226 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget226 : PLift (gapBudget 226 price226 = 13593) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons226 : PLift (couponTotal (gaps 226 price226) 3 17 = 17961) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances226 : PLift (pop 17 (rowsMask (coords 226 perm226) 0) = 10522) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board226 : PriceWitness 226 := by
  apply certify (n := 226) perm226 price226 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget226.down,coupons226.down,distances226.down]
  decide

private def perm227 : List ℕ := [127, 115, 136, 178, 207, 162, 145, 131, 159, 196, 189, 142, 113, 154, 147, 199, 218, 217, 120, 182, 124, 205, 203, 204, 146, 102, 195, 187, 129, 103, 98, 150, 157, 194, 152, 209, 223, 105, 172, 122, 156, 26, 59, 210, 166, 222, 138, 63, 134, 221, 226, 177, 70, 179, 165, 173, 219, 186, 68, 202, 206, 200, 197, 133, 116, 118, 181, 153, 188, 216, 183, 7, 208, 220, 22, 121, 171, 126, 225, 155, 114, 214, 71, 82, 29, 66, 33, 192, 170, 47, 73, 97, 4, 36, 169, 201, 132, 74, 106, 117, 100, 174, 30, 215, 158, 112, 5, 141, 175, 128, 42, 123, 94, 130, 110, 104, 164, 93, 12, 44, 35, 184, 176, 23, 193, 167, 160, 191, 21, 213, 10, 224, 212, 101, 65, 211, 180, 61, 85, 143, 107, 3, 45, 27, 51, 67, 13, 190, 185, 96, 95, 125, 11, 148, 39, 56, 108, 64, 32, 19, 25, 140, 79, 38, 109, 17, 91, 0, 78, 168, 53, 139, 89, 92, 15, 99, 58, 80, 77, 90, 2, 18, 84, 57, 198, 60, 137, 144, 86, 1, 161, 81, 75, 76, 37, 87, 149, 55, 72, 16, 20, 46, 6, 8, 24, 40, 62, 31, 151, 163, 88, 50, 41, 52, 135, 49, 54, 119, 9, 83, 14, 48, 43, 34, 69, 28, 111]
private def price227 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget227 : PLift (gapBudget 227 price227 = 8854) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons227 : PLift (couponTotal (gaps 227 price227) 2 17 = 12424) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances227 : PLift (pop 17 (rowsMask (coords 227 perm227) 0) = 10647) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board227 : PriceWitness 227 := by
  apply certify (n := 227) perm227 price227 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget227.down,coupons227.down,distances227.down]
  decide

private def perm228 : List ℕ := [130, 38, 133, 54, 149, 222, 18, 86, 9, 155, 71, 126, 14, 80, 83, 120, 19, 13, 35, 12, 15, 121, 94, 81, 103, 26, 175, 39, 23, 8, 21, 102, 34, 53, 27, 30, 191, 11, 132, 42, 119, 177, 134, 22, 65, 91, 58, 73, 98, 43, 25, 186, 51, 146, 3, 85, 49, 87, 153, 63, 77, 66, 64, 48, 0, 40, 104, 36, 108, 17, 47, 75, 61, 10, 62, 114, 207, 31, 4, 170, 37, 46, 16, 131, 100, 203, 60, 76, 41, 67, 20, 162, 109, 101, 111, 74, 142, 192, 97, 2, 128, 200, 6, 33, 214, 5, 139, 113, 57, 56, 127, 216, 150, 152, 174, 45, 167, 122, 116, 173, 213, 215, 195, 223, 209, 88, 110, 145, 124, 52, 201, 79, 138, 93, 82, 151, 55, 125, 68, 156, 205, 72, 219, 224, 194, 99, 70, 118, 227, 166, 96, 95, 190, 29, 7, 206, 159, 157, 107, 169, 180, 158, 1, 225, 50, 148, 59, 217, 226, 171, 32, 188, 78, 147, 189, 69, 44, 135, 143, 218, 89, 220, 92, 208, 117, 129, 115, 106, 28, 181, 183, 185, 202, 168, 105, 144, 165, 176, 182, 140, 123, 198, 163, 197, 172, 161, 211, 112, 137, 84, 90, 154, 221, 164, 179, 193, 204, 212, 187, 184, 24, 141, 210, 199, 136, 196, 178, 160]
private def price228 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxRecDepth 100000 in
private def budget228 : PLift (gapBudget 228 price228 = 18483) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons228 : PLift (couponTotal (gaps 228 price228) 4 17 = 24249) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances228 : PLift (pop 17 (rowsMask (coords 228 perm228) 0) = 10687) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board228 : PriceWitness 228 := by
  apply certify (n := 228) perm228 price228 4 17 rfl rfl (by decide) rfl (by decide)
  rw [budget228.down,coupons228.down,distances228.down]
  decide

private def perm229 : List ℕ := [148, 140, 57, 202, 7, 35, 205, 10, 113, 40, 175, 169, 1, 213, 156, 181, 219, 120, 134, 195, 151, 20, 145, 127, 171, 215, 78, 160, 200, 220, 199, 12, 47, 193, 176, 216, 204, 172, 197, 210, 168, 122, 222, 96, 76, 15, 144, 155, 183, 116, 221, 104, 207, 227, 223, 165, 190, 4, 185, 225, 211, 189, 94, 228, 153, 186, 90, 119, 133, 63, 99, 157, 161, 92, 158, 131, 224, 162, 69, 208, 141, 170, 182, 201, 191, 105, 103, 59, 81, 146, 114, 217, 212, 84, 65, 110, 123, 164, 143, 128, 30, 75, 117, 82, 70, 188, 137, 101, 159, 135, 50, 80, 196, 48, 198, 214, 97, 150, 177, 173, 142, 88, 180, 86, 85, 22, 91, 18, 46, 152, 139, 138, 206, 167, 106, 2, 83, 179, 42, 174, 53, 154, 33, 55, 14, 79, 100, 36, 209, 218, 102, 187, 28, 166, 23, 27, 0, 108, 56, 226, 9, 41, 45, 111, 66, 74, 6, 54, 32, 60, 107, 115, 3, 21, 71, 17, 11, 89, 126, 5, 77, 51, 163, 121, 34, 194, 8, 93, 184, 132, 31, 26, 43, 129, 147, 62, 24, 118, 87, 73, 130, 16, 13, 25, 29, 149, 19, 203, 37, 72, 125, 61, 95, 67, 192, 52, 64, 44, 109, 178, 124, 58, 68, 38, 49, 136, 39, 98, 112]
private def price229 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget229 : PLift (gapBudget 229 price229 = 8976) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons229 : PLift (couponTotal (gaps 229 price229) 2 17 = 12666) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances229 : PLift (pop 17 (rowsMask (coords 229 perm229) 0) = 10825) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board229 : PriceWitness 229 := by
  apply certify (n := 229) perm229 price229 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget229.down,coupons229.down,distances229.down]
  decide

private def perm230 : List ℕ := [179, 8, 63, 110, 116, 23, 20, 191, 160, 128, 159, 184, 168, 67, 162, 108, 103, 170, 189, 187, 171, 0, 197, 100, 195, 154, 125, 123, 199, 172, 181, 229, 219, 228, 121, 196, 111, 138, 201, 225, 216, 150, 143, 175, 166, 210, 183, 192, 222, 4, 76, 180, 158, 119, 124, 122, 94, 78, 109, 144, 126, 156, 193, 220, 204, 209, 115, 202, 217, 206, 91, 142, 99, 137, 136, 186, 223, 155, 135, 147, 87, 79, 149, 92, 71, 89, 98, 164, 221, 148, 45, 82, 198, 178, 19, 163, 30, 68, 215, 133, 105, 177, 140, 207, 25, 59, 127, 16, 167, 101, 97, 106, 46, 212, 173, 32, 161, 38, 200, 72, 84, 53, 3, 120, 80, 70, 131, 107, 54, 85, 226, 152, 205, 55, 151, 153, 165, 81, 43, 61, 203, 157, 169, 182, 224, 141, 88, 208, 56, 2, 139, 18, 134, 66, 104, 190, 52, 96, 227, 86, 17, 112, 11, 14, 36, 90, 77, 185, 74, 117, 58, 37, 57, 75, 50, 218, 13, 194, 33, 26, 48, 102, 21, 28, 176, 27, 129, 51, 83, 214, 113, 5, 213, 15, 1, 130, 69, 39, 132, 10, 49, 24, 34, 211, 145, 40, 118, 73, 146, 60, 42, 62, 6, 44, 7, 29, 47, 41, 174, 188, 12, 22, 9, 31, 35, 95, 64, 114, 93, 65]
private def price230 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxRecDepth 100000 in
private def budget230 : PLift (gapBudget 230 price230 = 19016) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons230 : PLift (couponTotal (gaps 230 price230) 4 17 = 24451) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances230 : PLift (pop 17 (rowsMask (coords 230 perm230) 0) = 10879) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board230 : PriceWitness 230 := by
  apply certify (n := 230) perm230 price230 4 17 rfl rfl (by decide) rfl (by decide)
  rw [budget230.down,coupons230.down,distances230.down]
  decide

private def perm231 : List ℕ := [95, 73, 83, 76, 139, 35, 117, 8, 43, 213, 84, 37, 87, 58, 104, 70, 27, 57, 82, 52, 15, 0, 22, 163, 113, 19, 107, 60, 106, 10, 96, 17, 90, 44, 78, 220, 132, 105, 208, 102, 14, 122, 28, 196, 85, 91, 45, 121, 5, 219, 211, 92, 18, 174, 9, 77, 7, 50, 39, 38, 55, 160, 194, 64, 88, 6, 42, 13, 53, 3, 20, 21, 25, 131, 26, 11, 123, 115, 99, 51, 221, 4, 86, 46, 93, 101, 143, 183, 54, 74, 1, 184, 179, 68, 36, 41, 69, 112, 136, 149, 193, 30, 40, 177, 128, 168, 23, 135, 24, 225, 180, 126, 116, 127, 195, 227, 157, 72, 49, 114, 81, 80, 108, 152, 100, 182, 161, 185, 89, 140, 137, 171, 138, 79, 172, 192, 31, 120, 142, 200, 215, 62, 159, 63, 145, 154, 129, 118, 48, 71, 94, 141, 173, 34, 229, 158, 150, 151, 226, 175, 209, 156, 2, 176, 170, 222, 111, 97, 119, 75, 166, 218, 228, 164, 162, 125, 206, 190, 59, 224, 65, 186, 181, 110, 153, 202, 56, 178, 169, 223, 33, 199, 67, 187, 130, 98, 191, 47, 144, 203, 148, 205, 214, 197, 16, 217, 109, 61, 189, 66, 133, 201, 32, 29, 165, 134, 210, 188, 12, 230, 103, 212, 155, 124, 147, 204, 146, 198, 207, 167, 216]
private def price231 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxRecDepth 100000 in
private def budget231 : PLift (gapBudget 231 price231 = 19279) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons231 : PLift (couponTotal (gaps 231 price231) 4 17 = 24559) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances231 : PLift (pop 17 (rowsMask (coords 231 perm231) 0) = 10966) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board231 : PriceWitness 231 := by
  apply certify (n := 231) perm231 price231 4 17 rfl rfl (by decide) rfl (by decide)
  rw [budget231.down,coupons231.down,distances231.down]
  decide

private def perm232 : List ℕ := [63, 224, 17, 101, 41, 135, 0, 111, 94, 77, 170, 40, 31, 66, 97, 148, 22, 68, 64, 57, 110, 222, 58, 59, 39, 140, 71, 141, 79, 27, 33, 51, 162, 84, 87, 49, 48, 100, 176, 67, 45, 35, 23, 28, 130, 60, 15, 2, 129, 122, 132, 76, 179, 25, 36, 29, 142, 32, 24, 217, 16, 207, 26, 5, 147, 82, 42, 6, 19, 102, 69, 212, 56, 34, 7, 220, 154, 86, 73, 145, 38, 8, 1, 114, 95, 108, 70, 21, 216, 62, 128, 107, 230, 158, 88, 121, 96, 53, 14, 208, 3, 20, 144, 226, 85, 54, 134, 43, 157, 98, 37, 177, 159, 151, 184, 136, 4, 92, 91, 180, 72, 61, 169, 126, 123, 204, 221, 112, 182, 175, 80, 105, 50, 30, 133, 143, 199, 209, 201, 109, 146, 81, 106, 187, 210, 156, 75, 160, 18, 214, 46, 104, 74, 120, 65, 167, 115, 55, 202, 200, 116, 205, 225, 44, 12, 131, 218, 10, 168, 231, 103, 197, 90, 203, 198, 93, 174, 229, 78, 139, 161, 47, 125, 155, 189, 191, 119, 228, 152, 194, 137, 215, 164, 11, 113, 173, 99, 118, 83, 211, 138, 186, 89, 52, 9, 127, 192, 193, 227, 166, 183, 223, 153, 172, 124, 219, 196, 165, 117, 149, 171, 206, 181, 150, 190, 188, 213, 178, 195, 13, 163, 185]
private def price232 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget232 : PLift (gapBudget 232 price232 = 9158) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons232 : PLift (couponTotal (gaps 232 price232) 2 17 = 13020) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances232 : PLift (pop 17 (rowsMask (coords 232 perm232) 0) = 11097) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board232 : PriceWitness 232 := by
  apply certify (n := 232) perm232 price232 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget232.down,coupons232.down,distances232.down]
  decide

private def perm233 : List ℕ := [203, 81, 100, 124, 51, 21, 55, 227, 209, 117, 79, 88, 16, 70, 72, 50, 27, 54, 47, 28, 84, 128, 45, 2, 42, 69, 75, 133, 85, 56, 183, 33, 132, 3, 44, 0, 105, 78, 29, 9, 129, 6, 95, 151, 40, 60, 166, 22, 65, 76, 4, 110, 53, 179, 13, 15, 194, 25, 39, 163, 63, 82, 118, 214, 122, 99, 17, 87, 147, 74, 89, 107, 217, 46, 190, 103, 57, 104, 102, 168, 19, 35, 37, 41, 23, 198, 43, 1, 52, 112, 150, 116, 20, 176, 59, 14, 144, 97, 172, 7, 31, 158, 138, 101, 8, 48, 36, 11, 161, 169, 10, 18, 143, 66, 131, 181, 12, 145, 142, 32, 5, 91, 186, 90, 126, 222, 49, 135, 67, 80, 196, 180, 207, 24, 127, 171, 201, 123, 156, 64, 111, 62, 170, 121, 109, 71, 204, 191, 108, 210, 38, 184, 114, 224, 125, 192, 199, 206, 228, 225, 92, 157, 165, 162, 155, 120, 154, 232, 226, 195, 30, 58, 187, 77, 73, 174, 61, 146, 213, 160, 189, 119, 159, 140, 98, 219, 164, 215, 177, 34, 231, 96, 83, 182, 113, 211, 173, 94, 136, 115, 86, 149, 208, 148, 167, 216, 202, 230, 229, 178, 220, 130, 200, 68, 218, 152, 106, 153, 93, 205, 197, 134, 212, 223, 188, 137, 139, 26, 221, 185, 175, 193, 141]
private def price233 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
set_option maxRecDepth 100000 in
private def budget233 : PLift (gapBudget 233 price233 = 23877) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons233 : PLift (couponTotal (gaps 233 price233) 5 17 = 31753) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances233 : PLift (pop 17 (rowsMask (coords 233 perm233) 0) = 11138) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board233 : PriceWitness 233 := by
  apply certify (n := 233) perm233 price233 5 17 rfl rfl (by decide) rfl (by decide)
  rw [budget233.down,coupons233.down,distances233.down]
  decide

private def perm234 : List ℕ := [99, 125, 62, 161, 41, 220, 51, 157, 81, 84, 116, 33, 192, 2, 47, 79, 163, 46, 18, 49, 108, 10, 147, 126, 91, 106, 45, 77, 134, 6, 38, 48, 74, 104, 109, 69, 75, 28, 89, 12, 29, 31, 197, 9, 59, 96, 124, 122, 40, 30, 111, 56, 5, 34, 4, 14, 13, 44, 121, 98, 68, 149, 148, 71, 53, 35, 151, 3, 27, 114, 186, 55, 65, 90, 103, 16, 141, 19, 153, 50, 155, 120, 130, 145, 20, 166, 11, 78, 100, 7, 66, 76, 23, 187, 137, 17, 61, 160, 131, 110, 72, 113, 181, 176, 94, 200, 179, 118, 233, 119, 15, 225, 43, 97, 1, 32, 93, 102, 52, 85, 87, 132, 204, 0, 57, 26, 138, 201, 80, 73, 164, 64, 86, 211, 213, 22, 217, 63, 193, 158, 142, 39, 8, 127, 169, 208, 112, 195, 178, 171, 21, 67, 70, 159, 105, 228, 227, 189, 128, 24, 230, 139, 37, 177, 115, 194, 146, 206, 123, 180, 205, 92, 58, 25, 190, 42, 54, 224, 214, 156, 107, 172, 129, 143, 203, 144, 222, 216, 167, 162, 83, 140, 150, 219, 212, 154, 183, 165, 229, 221, 188, 152, 185, 198, 135, 136, 218, 175, 226, 215, 223, 117, 133, 36, 95, 232, 196, 174, 60, 170, 199, 191, 101, 184, 231, 88, 182, 209, 173, 82, 202, 207, 210, 168]
private def price234 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
set_option maxRecDepth 100000 in
private def budget234 : PLift (gapBudget 234 price234 = 24216) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons234 : PLift (couponTotal (gaps 234 price234) 5 17 = 31887) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances234 : PLift (pop 17 (rowsMask (coords 234 perm234) 0) = 11232) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board234 : PriceWitness 234 := by
  apply certify (n := 234) perm234 price234 5 17 rfl rfl (by decide) rfl (by decide)
  rw [budget234.down,coupons234.down,distances234.down]
  decide

private def perm235 : List ℕ := [149, 108, 119, 207, 8, 109, 176, 146, 213, 187, 145, 178, 158, 204, 162, 220, 157, 230, 179, 61, 180, 132, 118, 56, 93, 209, 195, 185, 114, 138, 164, 226, 84, 97, 198, 184, 221, 214, 219, 101, 224, 147, 68, 139, 55, 106, 218, 183, 79, 225, 208, 216, 193, 210, 229, 127, 89, 173, 197, 156, 144, 191, 200, 166, 151, 69, 19, 189, 28, 161, 94, 192, 133, 126, 50, 199, 100, 175, 155, 232, 136, 87, 234, 217, 196, 148, 223, 168, 49, 82, 165, 129, 202, 181, 188, 85, 231, 122, 124, 203, 71, 33, 141, 227, 116, 42, 103, 81, 7, 102, 107, 120, 143, 150, 54, 117, 60, 36, 130, 163, 206, 160, 152, 153, 154, 37, 182, 26, 123, 233, 38, 70, 98, 212, 75, 47, 159, 43, 215, 211, 40, 137, 177, 134, 34, 16, 205, 194, 41, 90, 186, 30, 115, 58, 10, 20, 74, 112, 170, 121, 52, 190, 63, 78, 4, 110, 24, 111, 3, 5, 18, 53, 222, 88, 31, 27, 77, 21, 128, 11, 171, 73, 51, 92, 95, 201, 174, 76, 48, 44, 72, 13, 91, 172, 0, 113, 1, 22, 17, 6, 45, 2, 167, 105, 9, 15, 86, 46, 23, 66, 131, 25, 32, 39, 29, 125, 104, 83, 99, 228, 64, 35, 65, 62, 80, 67, 59, 169, 57, 135, 14, 12, 142, 96, 140]
private def price235 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget235 : PLift (gapBudget 235 price235 = 14407) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons235 : PLift (couponTotal (gaps 235 price235) 3 17 = 19622) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances235 : PLift (pop 17 (rowsMask (coords 235 perm235) 0) = 11354) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board235 : PriceWitness 235 := by
  apply certify (n := 235) perm235 price235 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget235.down,coupons235.down,distances235.down]
  decide

private def perm236 : List ℕ := [121, 185, 145, 215, 205, 156, 151, 142, 180, 159, 161, 144, 135, 168, 97, 172, 39, 200, 177, 182, 7, 219, 197, 208, 220, 113, 105, 78, 202, 89, 106, 165, 112, 91, 139, 186, 183, 131, 233, 216, 184, 98, 100, 95, 213, 198, 211, 117, 42, 111, 147, 195, 201, 140, 199, 224, 56, 229, 138, 22, 206, 173, 225, 134, 217, 192, 181, 235, 234, 31, 187, 75, 66, 207, 166, 90, 188, 13, 212, 20, 67, 203, 24, 210, 221, 231, 25, 118, 190, 124, 232, 154, 54, 62, 204, 23, 155, 146, 35, 214, 96, 189, 128, 115, 191, 40, 10, 193, 129, 227, 223, 82, 169, 116, 158, 137, 103, 8, 71, 94, 41, 86, 163, 123, 63, 30, 17, 26, 228, 164, 70, 196, 153, 230, 167, 136, 110, 170, 176, 104, 109, 77, 148, 9, 132, 48, 171, 74, 99, 87, 65, 1, 126, 160, 179, 174, 157, 38, 88, 43, 28, 12, 64, 125, 19, 209, 57, 101, 175, 73, 18, 122, 34, 2, 76, 127, 162, 6, 61, 194, 44, 59, 81, 84, 149, 45, 80, 119, 178, 108, 83, 218, 69, 141, 0, 55, 102, 51, 133, 53, 14, 16, 49, 4, 60, 3, 150, 11, 143, 93, 130, 72, 29, 120, 68, 50, 222, 32, 52, 92, 33, 152, 85, 226, 15, 5, 107, 79, 27, 46, 47, 36, 58, 114, 21, 37]
private def price236 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxRecDepth 100000 in
private def budget236 : PLift (gapBudget 236 price236 = 19517) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons236 : PLift (couponTotal (gaps 236 price236) 4 17 = 26163) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances236 : PLift (pop 17 (rowsMask (coords 236 perm236) 0) = 11436) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board236 : PriceWitness 236 := by
  apply certify (n := 236) perm236 price236 4 17 rfl rfl (by decide) rfl (by decide)
  rw [budget236.down,coupons236.down,distances236.down]
  decide

private def perm237 : List ℕ := [49, 33, 60, 79, 72, 90, 92, 65, 99, 23, 113, 13, 31, 212, 54, 86, 38, 56, 69, 80, 19, 204, 190, 45, 152, 66, 43, 76, 9, 97, 74, 87, 1, 55, 62, 57, 84, 16, 40, 193, 100, 98, 6, 14, 61, 7, 51, 82, 155, 129, 42, 109, 89, 142, 236, 4, 53, 103, 169, 5, 8, 222, 48, 144, 20, 102, 26, 21, 161, 30, 77, 68, 116, 35, 178, 58, 78, 18, 199, 164, 22, 50, 71, 95, 120, 36, 162, 75, 104, 52, 2, 108, 213, 37, 34, 141, 41, 81, 195, 226, 203, 151, 180, 111, 221, 205, 125, 153, 93, 44, 216, 227, 67, 96, 123, 130, 143, 159, 124, 29, 163, 59, 160, 140, 15, 150, 91, 137, 215, 158, 12, 10, 127, 149, 94, 32, 145, 85, 121, 156, 27, 217, 186, 165, 70, 47, 232, 39, 175, 114, 88, 185, 128, 131, 3, 200, 106, 115, 135, 0, 148, 202, 224, 132, 198, 184, 174, 179, 117, 196, 220, 172, 138, 157, 189, 147, 201, 235, 11, 181, 24, 118, 230, 209, 146, 219, 107, 182, 119, 83, 206, 64, 228, 192, 208, 211, 105, 112, 73, 101, 25, 214, 229, 176, 231, 233, 110, 154, 63, 166, 187, 167, 183, 171, 136, 168, 218, 17, 234, 207, 170, 46, 223, 188, 28, 133, 122, 139, 191, 225, 210, 177, 173, 126, 134, 194, 197]
private def price237 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget237 : PLift (gapBudget 237 price237 = 14880) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons237 : PLift (couponTotal (gaps 237 price237) 3 17 = 19702) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances237 : PLift (pop 17 (rowsMask (coords 237 perm237) 0) = 11557) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board237 : PriceWitness 237 := by
  apply certify (n := 237) perm237 price237 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget237.down,coupons237.down,distances237.down]
  decide

private def perm238 : List ℕ := [186, 107, 76, 108, 14, 59, 38, 126, 208, 193, 24, 103, 31, 49, 29, 32, 70, 86, 51, 34, 9, 64, 23, 87, 151, 100, 93, 41, 53, 42, 30, 219, 16, 62, 35, 102, 28, 135, 236, 39, 90, 97, 48, 46, 19, 10, 7, 81, 56, 109, 173, 3, 137, 106, 159, 72, 13, 66, 212, 22, 178, 43, 40, 134, 223, 85, 4, 6, 2, 138, 95, 89, 26, 20, 111, 58, 57, 232, 105, 155, 79, 210, 25, 147, 84, 234, 98, 61, 96, 37, 148, 130, 118, 139, 129, 71, 209, 11, 196, 133, 110, 18, 45, 52, 226, 63, 185, 5, 36, 1, 94, 73, 188, 12, 166, 167, 162, 99, 101, 8, 194, 44, 54, 104, 146, 165, 33, 142, 91, 221, 164, 127, 158, 153, 205, 144, 117, 149, 202, 67, 74, 69, 157, 82, 160, 217, 235, 237, 145, 181, 169, 120, 50, 182, 197, 189, 214, 174, 230, 190, 21, 27, 228, 128, 78, 168, 131, 231, 200, 113, 143, 92, 216, 80, 220, 179, 122, 163, 17, 140, 123, 75, 152, 184, 199, 225, 136, 201, 124, 60, 112, 171, 218, 233, 211, 83, 195, 119, 177, 88, 203, 215, 229, 125, 121, 213, 47, 176, 207, 156, 15, 224, 191, 65, 115, 183, 161, 222, 55, 175, 154, 180, 206, 192, 141, 187, 116, 0, 150, 68, 172, 204, 77, 170, 227, 198, 132, 114]
private def price238 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget238 : PLift (gapBudget 238 price238 = 14923) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons238 : PLift (couponTotal (gaps 238 price238) 3 17 = 19957) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances238 : PLift (pop 17 (rowsMask (coords 238 perm238) 0) = 11628) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board238 : PriceWitness 238 := by
  apply certify (n := 238) perm238 price238 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget238.down,coupons238.down,distances238.down]
  decide

private def perm239 : List ℕ := [212, 177, 185, 163, 189, 219, 108, 90, 165, 137, 166, 223, 149, 193, 112, 220, 228, 169, 157, 140, 154, 196, 204, 160, 96, 147, 51, 238, 183, 209, 182, 211, 56, 123, 218, 191, 206, 187, 222, 232, 126, 161, 210, 175, 73, 186, 69, 172, 235, 208, 226, 178, 156, 150, 237, 233, 229, 224, 194, 89, 198, 236, 158, 115, 62, 38, 221, 167, 179, 128, 99, 134, 80, 152, 74, 44, 199, 159, 217, 215, 146, 133, 201, 230, 181, 214, 32, 138, 205, 200, 15, 131, 122, 227, 92, 77, 234, 28, 33, 21, 127, 85, 192, 109, 145, 82, 103, 213, 180, 24, 197, 63, 202, 104, 49, 203, 43, 174, 78, 153, 110, 135, 65, 141, 53, 95, 216, 75, 36, 188, 23, 72, 60, 143, 25, 17, 45, 66, 144, 173, 71, 113, 151, 114, 83, 121, 57, 20, 58, 111, 55, 125, 79, 100, 119, 87, 101, 91, 64, 155, 148, 18, 1, 84, 139, 31, 3, 142, 76, 176, 50, 67, 46, 47, 61, 86, 12, 168, 195, 59, 29, 190, 81, 13, 136, 7, 105, 5, 164, 6, 0, 130, 35, 27, 9, 22, 102, 14, 117, 88, 70, 98, 48, 4, 52, 16, 41, 37, 129, 10, 19, 170, 34, 26, 8, 107, 120, 207, 2, 94, 42, 97, 118, 39, 30, 171, 225, 93, 54, 40, 68, 11, 124, 184, 231, 132, 162, 106, 116]
private def price239 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
set_option maxRecDepth 100000 in
private def budget239 : PLift (gapBudget 239 price239 = 25645) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons239 : PLift (couponTotal (gaps 239 price239) 5 17 = 32824) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances239 : PLift (pop 17 (rowsMask (coords 239 perm239) 0) = 11700) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board239 : PriceWitness 239 := by
  apply certify (n := 239) perm239 price239 5 17 rfl rfl (by decide) rfl (by decide)
  rw [budget239.down,coupons239.down,distances239.down]
  decide

private def perm240 : List ℕ := [5, 59, 82, 154, 50, 234, 135, 9, 35, 54, 18, 56, 233, 70, 63, 55, 48, 112, 109, 46, 83, 165, 170, 158, 226, 66, 78, 36, 0, 93, 80, 43, 27, 85, 17, 22, 23, 117, 44, 69, 73, 153, 37, 218, 126, 1, 133, 122, 120, 58, 26, 172, 127, 39, 28, 8, 13, 87, 124, 98, 97, 41, 57, 224, 68, 113, 33, 47, 236, 12, 40, 53, 92, 164, 143, 25, 125, 168, 176, 30, 115, 2, 3, 156, 79, 77, 19, 174, 65, 121, 110, 175, 16, 134, 160, 167, 76, 129, 86, 191, 100, 49, 222, 45, 147, 107, 90, 96, 4, 67, 99, 105, 94, 116, 103, 71, 149, 51, 111, 188, 181, 177, 102, 128, 150, 81, 84, 171, 223, 29, 184, 118, 204, 123, 34, 173, 186, 180, 190, 169, 131, 11, 199, 197, 62, 140, 20, 72, 24, 225, 15, 104, 195, 14, 161, 142, 210, 237, 108, 91, 42, 95, 178, 7, 183, 52, 232, 221, 163, 130, 74, 235, 219, 106, 89, 209, 148, 139, 138, 75, 137, 101, 193, 146, 88, 144, 182, 198, 238, 216, 119, 208, 60, 213, 227, 214, 162, 220, 202, 64, 239, 231, 185, 229, 194, 217, 211, 189, 152, 215, 196, 206, 21, 192, 228, 132, 61, 159, 10, 200, 151, 157, 205, 207, 230, 212, 187, 166, 31, 201, 114, 136, 155, 203, 145, 179, 6, 38, 141, 32]
private def price240 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
set_option maxRecDepth 100000 in
private def budget240 : PLift (gapBudget 240 price240 = 25941) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons240 : PLift (couponTotal (gaps 240 price240) 5 17 = 33009) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances240 : PLift (pop 17 (rowsMask (coords 240 perm240) 0) = 11797) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board240 : PriceWitness 240 := by
  apply certify (n := 240) perm240 price240 5 17 rfl rfl (by decide) rfl (by decide)
  rw [budget240.down,coupons240.down,distances240.down]
  decide

private def perm241 : List ℕ := [86, 108, 66, 33, 32, 90, 2, 217, 92, 153, 50, 237, 78, 51, 25, 17, 58, 23, 36, 24, 4, 44, 177, 145, 129, 47, 71, 196, 20, 99, 69, 107, 163, 91, 6, 80, 67, 26, 76, 9, 159, 123, 48, 10, 122, 114, 88, 212, 218, 19, 115, 98, 87, 16, 42, 104, 105, 141, 46, 127, 150, 85, 11, 45, 54, 79, 3, 18, 56, 59, 37, 95, 41, 34, 13, 101, 73, 112, 1, 8, 70, 120, 27, 169, 62, 39, 40, 117, 160, 15, 233, 89, 116, 121, 94, 194, 30, 83, 31, 144, 137, 82, 7, 68, 136, 77, 190, 231, 52, 154, 106, 157, 147, 49, 124, 43, 139, 65, 151, 195, 204, 111, 186, 152, 158, 0, 60, 29, 180, 81, 103, 199, 161, 188, 197, 234, 221, 28, 110, 187, 208, 35, 100, 140, 64, 203, 38, 174, 57, 175, 181, 206, 22, 131, 156, 21, 149, 12, 14, 134, 178, 93, 125, 130, 205, 75, 113, 238, 213, 225, 128, 132, 210, 235, 61, 229, 211, 219, 133, 236, 55, 5, 176, 72, 202, 239, 201, 162, 198, 170, 173, 119, 220, 148, 74, 146, 166, 240, 155, 207, 143, 232, 209, 168, 185, 63, 226, 97, 223, 183, 216, 172, 109, 142, 214, 189, 102, 191, 182, 230, 215, 192, 184, 228, 222, 53, 193, 84, 167, 165, 96, 164, 135, 224, 126, 118, 171, 179, 200, 227, 138]
private def price241 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget241 : PLift (gapBudget 241 price241 = 15228) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons241 : PLift (couponTotal (gaps 241 price241) 3 17 = 20525) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances241 : PLift (pop 17 (rowsMask (coords 241 perm241) 0) = 11925) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board241 : PriceWitness 241 := by
  apply certify (n := 241) perm241 price241 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget241.down,coupons241.down,distances241.down]
  decide

private def perm242 : List ℕ := [183, 21, 137, 105, 30, 69, 20, 133, 194, 156, 203, 7, 94, 125, 141, 77, 64, 23, 13, 90, 108, 41, 83, 55, 71, 59, 106, 24, 170, 110, 36, 16, 144, 52, 86, 22, 101, 27, 40, 150, 138, 19, 192, 53, 234, 201, 135, 34, 181, 95, 78, 167, 107, 6, 39, 51, 12, 54, 66, 11, 2, 17, 25, 3, 96, 213, 211, 15, 103, 84, 93, 117, 26, 149, 100, 44, 67, 42, 87, 45, 118, 29, 10, 31, 35, 49, 176, 184, 169, 74, 18, 215, 47, 28, 155, 33, 175, 152, 85, 91, 114, 112, 208, 38, 61, 0, 139, 60, 48, 223, 143, 164, 65, 79, 116, 43, 81, 102, 88, 165, 92, 111, 228, 190, 56, 37, 146, 218, 147, 1, 130, 200, 153, 72, 126, 127, 98, 76, 109, 62, 128, 174, 50, 97, 154, 46, 70, 182, 241, 157, 140, 158, 236, 124, 120, 151, 73, 32, 80, 229, 8, 162, 5, 119, 237, 207, 171, 121, 220, 238, 240, 197, 145, 132, 193, 177, 99, 216, 82, 217, 205, 230, 180, 210, 142, 231, 134, 209, 160, 187, 123, 129, 186, 191, 227, 115, 179, 122, 226, 89, 225, 199, 196, 235, 219, 75, 68, 168, 206, 198, 195, 63, 104, 161, 221, 204, 232, 214, 188, 9, 131, 212, 173, 166, 159, 222, 148, 239, 4, 172, 136, 163, 233, 57, 202, 185, 58, 224, 14, 178, 189, 113]
private def price242 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget242 : PLift (gapBudget 242 price242 = 15459) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons242 : PLift (couponTotal (gaps 242 price242) 3 17 = 20583) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances242 : PLift (pop 17 (rowsMask (coords 242 perm242) 0) = 12021) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board242 : PriceWitness 242 := by
  apply certify (n := 242) perm242 price242 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget242.down,coupons242.down,distances242.down]
  decide

private def perm243 : List ℕ := [198, 210, 199, 217, 206, 233, 161, 94, 172, 2, 193, 196, 184, 171, 29, 17, 176, 113, 211, 223, 201, 183, 99, 147, 162, 158, 37, 197, 155, 204, 129, 166, 97, 20, 179, 194, 175, 228, 170, 148, 4, 236, 235, 202, 226, 174, 131, 163, 33, 167, 7, 218, 6, 205, 187, 154, 241, 72, 178, 238, 156, 138, 215, 81, 232, 168, 239, 137, 186, 208, 219, 173, 209, 180, 177, 93, 216, 230, 185, 39, 224, 70, 122, 157, 149, 102, 104, 135, 61, 152, 95, 237, 85, 78, 169, 139, 38, 100, 240, 90, 200, 101, 119, 49, 134, 112, 79, 50, 126, 65, 234, 231, 84, 32, 153, 88, 221, 191, 44, 144, 160, 190, 41, 118, 242, 164, 109, 86, 165, 117, 229, 182, 150, 146, 91, 108, 114, 76, 225, 123, 77, 195, 189, 46, 26, 80, 87, 115, 203, 48, 127, 15, 212, 53, 188, 151, 42, 19, 62, 18, 82, 3, 12, 130, 60, 132, 159, 56, 83, 116, 145, 0, 69, 143, 128, 207, 103, 136, 71, 141, 222, 43, 111, 28, 24, 16, 74, 34, 67, 36, 73, 92, 121, 66, 22, 75, 89, 96, 9, 54, 107, 105, 5, 220, 124, 25, 8, 55, 1, 120, 30, 52, 59, 57, 13, 140, 68, 142, 31, 47, 23, 27, 11, 133, 110, 21, 214, 35, 63, 40, 192, 45, 14, 213, 51, 58, 10, 227, 181, 125, 98, 64, 106]
private def price243 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]
set_option maxRecDepth 100000 in
private def budget243 : PLift (gapBudget 243 price243 = 9768) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons243 : PLift (couponTotal (gaps 243 price243) 2 17 = 14528) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances243 : PLift (pop 17 (rowsMask (coords 243 perm243) 0) = 12149) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board243 : PriceWitness 243 := by
  apply certify (n := 243) perm243 price243 2 17 rfl rfl (by decide) rfl (by decide)
  rw [budget243.down,coupons243.down,distances243.down]
  decide

private def perm244 : List ℕ := [140, 90, 27, 36, 118, 48, 0, 152, 139, 177, 216, 190, 209, 175, 126, 151, 170, 12, 202, 240, 183, 199, 212, 127, 182, 165, 161, 57, 191, 136, 206, 155, 226, 188, 68, 210, 237, 169, 214, 163, 157, 203, 2, 241, 234, 146, 80, 231, 58, 162, 138, 198, 79, 224, 197, 187, 73, 53, 171, 178, 217, 238, 185, 228, 213, 196, 42, 33, 34, 148, 159, 150, 208, 201, 186, 158, 100, 230, 164, 116, 75, 96, 119, 222, 121, 154, 243, 167, 141, 166, 200, 130, 85, 189, 242, 122, 147, 89, 179, 204, 31, 218, 49, 86, 28, 83, 160, 233, 180, 111, 194, 105, 173, 221, 143, 205, 98, 72, 134, 106, 44, 232, 74, 50, 174, 239, 149, 125, 236, 10, 78, 76, 123, 52, 129, 211, 235, 54, 223, 142, 124, 101, 137, 7, 16, 181, 69, 207, 66, 113, 99, 24, 84, 77, 5, 39, 195, 193, 176, 109, 9, 8, 97, 145, 168, 115, 47, 227, 108, 131, 132, 91, 215, 153, 81, 144, 220, 133, 13, 120, 219, 128, 172, 102, 55, 156, 92, 51, 107, 65, 94, 6, 225, 229, 70, 15, 21, 43, 14, 22, 20, 110, 135, 93, 40, 17, 63, 95, 38, 82, 184, 61, 60, 117, 192, 46, 41, 29, 88, 35, 4, 26, 19, 23, 37, 32, 3, 71, 103, 62, 25, 59, 56, 112, 30, 1, 114, 11, 87, 45, 67, 64, 104, 18]
private def price244 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
set_option maxRecDepth 100000 in
private def budget244 : PLift (gapBudget 244 price244 = 37359) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons244 : PLift (couponTotal (gaps 244 price244) 7 17 = 47757) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances244 : PLift (pop 17 (rowsMask (coords 244 perm244) 0) = 12165) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board244 : PriceWitness 244 := by
  apply certify (n := 244) perm244 price244 7 17 rfl rfl (by decide) rfl (by decide)
  rw [budget244.down,coupons244.down,distances244.down]
  decide

private def perm245 : List ℕ := [219, 156, 218, 185, 173, 119, 221, 138, 171, 158, 179, 182, 228, 201, 232, 115, 167, 135, 200, 210, 199, 202, 196, 13, 243, 175, 104, 230, 215, 183, 89, 198, 194, 150, 131, 241, 107, 153, 233, 137, 236, 234, 187, 18, 8, 154, 197, 213, 229, 192, 159, 127, 71, 110, 26, 164, 155, 223, 225, 217, 172, 165, 112, 224, 46, 240, 220, 148, 191, 222, 212, 239, 176, 149, 207, 163, 139, 42, 64, 120, 205, 174, 125, 206, 208, 160, 82, 98, 216, 211, 129, 157, 72, 74, 132, 189, 35, 166, 65, 10, 48, 238, 4, 56, 146, 108, 186, 93, 67, 75, 231, 118, 88, 134, 45, 38, 178, 188, 180, 177, 227, 168, 226, 37, 53, 113, 62, 235, 17, 69, 92, 116, 31, 66, 76, 144, 6, 55, 195, 151, 190, 34, 0, 41, 242, 109, 90, 121, 209, 100, 52, 61, 24, 12, 244, 237, 133, 161, 28, 145, 97, 22, 54, 32, 101, 130, 20, 25, 44, 162, 123, 169, 105, 11, 181, 43, 68, 122, 2, 141, 63, 95, 77, 15, 5, 7, 140, 117, 152, 170, 27, 3, 14, 84, 114, 147, 83, 136, 91, 184, 36, 214, 124, 87, 94, 96, 204, 40, 57, 78, 23, 128, 49, 102, 59, 143, 19, 47, 193, 81, 79, 111, 80, 73, 58, 30, 9, 70, 29, 60, 203, 85, 99, 142, 103, 16, 51, 106, 39, 50, 86, 21, 126, 1, 33]
private def price245 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget245 : PLift (gapBudget 245 price245 = 15719) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons245 : PLift (couponTotal (gaps 245 price245) 3 17 = 21154) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances245 : PLift (pop 17 (rowsMask (coords 245 perm245) 0) = 12299) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board245 : PriceWitness 245 := by
  apply certify (n := 245) perm245 price245 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget245.down,coupons245.down,distances245.down]
  decide

private def perm246 : List ℕ := [135, 203, 114, 212, 190, 98, 162, 207, 197, 50, 201, 24, 165, 195, 188, 226, 159, 127, 173, 101, 229, 218, 232, 174, 231, 78, 208, 45, 149, 140, 95, 219, 243, 39, 211, 204, 235, 206, 215, 234, 236, 214, 177, 185, 202, 88, 89, 196, 137, 175, 186, 167, 76, 193, 153, 142, 107, 238, 145, 181, 55, 192, 130, 73, 93, 171, 143, 216, 104, 187, 210, 244, 225, 230, 75, 240, 131, 194, 213, 163, 170, 164, 184, 178, 191, 85, 157, 44, 183, 133, 94, 69, 28, 205, 223, 60, 123, 242, 102, 49, 90, 239, 176, 67, 241, 58, 152, 38, 141, 35, 125, 0, 228, 91, 100, 200, 147, 136, 87, 4, 134, 103, 158, 148, 151, 139, 97, 12, 166, 77, 144, 120, 237, 56, 156, 112, 68, 168, 179, 10, 161, 1, 222, 224, 117, 220, 182, 34, 109, 80, 209, 113, 116, 180, 5, 53, 172, 3, 129, 9, 63, 6, 84, 16, 30, 37, 217, 227, 86, 31, 154, 8, 105, 96, 71, 40, 65, 26, 7, 20, 132, 146, 41, 121, 19, 64, 122, 198, 42, 199, 110, 11, 83, 29, 59, 27, 126, 43, 70, 15, 21, 118, 57, 48, 99, 23, 81, 72, 111, 119, 61, 245, 106, 92, 22, 36, 150, 108, 46, 52, 189, 155, 128, 2, 62, 66, 25, 138, 221, 14, 82, 115, 18, 17, 54, 124, 51, 32, 233, 74, 47, 13, 169, 160, 79, 33]
private def price246 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget246 : PLift (gapBudget 246 price246 = 15715) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons246 : PLift (couponTotal (gaps 246 price246) 3 17 = 21447) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances246 : PLift (pop 17 (rowsMask (coords 246 perm246) 0) = 12388) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board246 : PriceWitness 246 := by
  apply certify (n := 246) perm246 price246 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget246.down,coupons246.down,distances246.down]
  decide

private def perm247 : List ℕ := [59, 66, 77, 79, 32, 42, 213, 143, 72, 17, 7, 116, 168, 115, 94, 23, 86, 50, 20, 41, 133, 74, 37, 100, 47, 99, 206, 78, 35, 70, 44, 43, 82, 208, 21, 13, 33, 3, 110, 29, 46, 22, 55, 8, 163, 117, 1, 200, 132, 184, 26, 76, 71, 67, 239, 93, 49, 107, 4, 124, 53, 91, 64, 54, 45, 58, 14, 103, 62, 28, 10, 222, 149, 34, 125, 83, 203, 36, 48, 51, 18, 166, 40, 179, 159, 199, 9, 231, 57, 136, 217, 39, 162, 186, 25, 81, 6, 38, 96, 65, 31, 56, 24, 0, 108, 137, 161, 214, 122, 234, 105, 11, 129, 196, 198, 190, 139, 195, 145, 63, 120, 194, 95, 30, 219, 111, 128, 109, 148, 191, 92, 188, 174, 201, 60, 244, 131, 170, 165, 114, 52, 141, 73, 12, 84, 154, 118, 182, 146, 185, 175, 157, 75, 192, 151, 89, 87, 181, 197, 171, 180, 167, 230, 216, 68, 152, 69, 236, 242, 178, 189, 98, 121, 169, 193, 240, 127, 106, 183, 158, 140, 90, 245, 16, 228, 160, 207, 142, 243, 238, 80, 85, 150, 119, 153, 223, 113, 101, 173, 61, 215, 97, 130, 235, 134, 224, 147, 232, 233, 246, 102, 212, 227, 210, 241, 15, 220, 156, 144, 104, 155, 204, 176, 126, 172, 2, 27, 237, 209, 226, 5, 19, 221, 229, 88, 138, 112, 211, 202, 177, 205, 218, 187, 164, 123, 135, 225]
private def price247 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxRecDepth 100000 in
private def budget247 : PLift (gapBudget 247 price247 = 32565) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons247 : PLift (couponTotal (gaps 247 price247) 6 17 = 42187) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances247 : PLift (pop 17 (rowsMask (coords 247 perm247) 0) = 12459) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board247 : PriceWitness 247 := by
  apply certify (n := 247) perm247 price247 6 17 rfl rfl (by decide) rfl (by decide)
  rw [budget247.down,coupons247.down,distances247.down]
  decide

private def perm248 : List ℕ := [86, 52, 133, 77, 105, 9, 137, 80, 44, 93, 41, 20, 145, 49, 220, 116, 73, 30, 56, 58, 71, 185, 146, 232, 8, 10, 34, 98, 155, 104, 25, 37, 65, 66, 118, 120, 3, 110, 16, 21, 6, 55, 23, 114, 47, 75, 92, 95, 60, 78, 130, 159, 12, 64, 27, 63, 19, 4, 101, 79, 0, 127, 74, 117, 51, 106, 61, 125, 26, 109, 1, 123, 14, 129, 84, 35, 179, 54, 111, 138, 45, 42, 59, 224, 38, 178, 22, 40, 119, 225, 24, 87, 180, 121, 151, 33, 17, 157, 94, 187, 100, 72, 43, 167, 89, 18, 246, 103, 36, 53, 28, 11, 216, 76, 102, 140, 166, 217, 144, 204, 128, 126, 177, 31, 208, 237, 243, 171, 107, 205, 193, 244, 230, 96, 227, 143, 189, 5, 163, 172, 97, 194, 99, 236, 83, 134, 184, 195, 7, 226, 197, 132, 242, 170, 207, 228, 131, 82, 57, 162, 85, 48, 90, 67, 112, 139, 169, 88, 233, 188, 13, 154, 181, 69, 142, 68, 190, 156, 160, 235, 186, 239, 241, 213, 141, 122, 135, 136, 206, 152, 124, 182, 183, 173, 115, 39, 81, 108, 198, 175, 164, 247, 153, 210, 211, 147, 219, 148, 29, 149, 199, 209, 91, 200, 2, 229, 165, 176, 240, 212, 231, 174, 222, 223, 202, 62, 201, 245, 238, 161, 32, 214, 113, 46, 150, 192, 70, 221, 215, 15, 203, 234, 196, 158, 50, 168, 191, 218]
private def price248 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget248 : PLift (gapBudget 248 price248 = 15899) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons248 : PLift (couponTotal (gaps 248 price248) 3 17 = 21872) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances248 : PLift (pop 17 (rowsMask (coords 248 perm248) 0) = 12619) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board248 : PriceWitness 248 := by
  apply certify (n := 248) perm248 price248 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget248.down,coupons248.down,distances248.down]
  decide

private def perm249 : List ℕ := [25, 68, 244, 64, 22, 50, 6, 80, 89, 52, 49, 224, 60, 73, 108, 15, 18, 83, 14, 26, 115, 211, 86, 28, 61, 29, 47, 143, 13, 205, 54, 2, 41, 100, 37, 55, 53, 159, 10, 103, 85, 78, 1, 4, 46, 147, 57, 197, 69, 21, 231, 38, 8, 160, 93, 39, 70, 156, 35, 161, 118, 191, 56, 24, 51, 84, 12, 134, 113, 3, 65, 58, 23, 242, 140, 87, 5, 62, 187, 7, 112, 63, 137, 91, 66, 34, 74, 233, 88, 131, 0, 67, 105, 145, 243, 32, 132, 220, 162, 148, 92, 129, 155, 167, 27, 20, 241, 59, 215, 77, 45, 111, 236, 104, 126, 110, 214, 44, 192, 43, 163, 17, 120, 94, 234, 141, 42, 195, 173, 199, 146, 164, 190, 193, 136, 208, 204, 169, 121, 194, 203, 245, 142, 182, 124, 98, 122, 138, 238, 48, 153, 225, 207, 228, 119, 186, 226, 11, 76, 154, 166, 97, 36, 212, 150, 116, 95, 114, 248, 71, 144, 240, 99, 127, 179, 30, 128, 117, 175, 109, 216, 201, 198, 40, 130, 188, 19, 79, 101, 139, 217, 235, 246, 227, 237, 222, 209, 232, 123, 239, 172, 152, 202, 184, 149, 178, 31, 33, 221, 125, 247, 135, 185, 133, 171, 158, 213, 72, 102, 229, 106, 230, 174, 157, 189, 81, 96, 180, 168, 75, 219, 16, 183, 107, 196, 176, 170, 200, 206, 90, 82, 223, 181, 218, 165, 210, 9, 177, 151]
private def price249 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 100000 in
private def budget249 : PLift (gapBudget 249 price249 = 15983) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons249 : PLift (couponTotal (gaps 249 price249) 3 17 = 22104) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances249 : PLift (pop 17 (rowsMask (coords 249 perm249) 0) = 12725) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board249 : PriceWitness 249 := by
  apply certify (n := 249) perm249 price249 3 17 rfl rfl (by decide) rfl (by decide)
  rw [budget249.down,coupons249.down,distances249.down]
  decide

private def perm250 : List ℕ := [185, 139, 98, 183, 176, 177, 222, 25, 141, 153, 214, 209, 220, 51, 206, 186, 182, 180, 242, 191, 132, 187, 234, 196, 169, 112, 237, 160, 238, 113, 143, 70, 188, 213, 219, 216, 157, 190, 211, 236, 202, 247, 31, 131, 155, 138, 179, 235, 144, 170, 212, 149, 210, 148, 231, 246, 181, 249, 200, 225, 172, 227, 166, 243, 58, 240, 199, 128, 163, 189, 241, 125, 229, 94, 78, 5, 63, 130, 248, 77, 223, 127, 175, 79, 194, 221, 8, 136, 208, 87, 123, 11, 61, 24, 126, 30, 96, 134, 218, 62, 162, 124, 156, 192, 168, 73, 129, 159, 121, 201, 145, 154, 230, 64, 120, 101, 184, 173, 34, 244, 147, 161, 165, 15, 91, 135, 215, 97, 205, 27, 68, 198, 142, 55, 90, 50, 22, 122, 114, 228, 80, 60, 71, 9, 108, 7, 107, 65, 19, 1, 193, 111, 84, 29, 49, 151, 158, 217, 35, 69, 115, 81, 83, 66, 20, 232, 119, 164, 110, 82, 174, 47, 46, 6, 116, 13, 197, 140, 204, 4, 226, 239, 14, 117, 17, 76, 26, 37, 39, 133, 103, 48, 233, 150, 167, 89, 16, 102, 33, 178, 85, 106, 36, 100, 41, 59, 88, 42, 245, 137, 2, 3, 75, 52, 152, 21, 43, 203, 95, 99, 118, 28, 207, 44, 32, 54, 86, 93, 12, 57, 53, 146, 0, 18, 10, 23, 38, 105, 67, 74, 104, 40, 92, 195, 56, 72, 171, 45, 224, 109]
private def price250 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxRecDepth 100000 in
private def budget250 : PLift (gapBudget 250 price250 = 22155) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons250 : PLift (couponTotal (gaps 250 price250) 4 17 = 28916) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances250 : PLift (pop 17 (rowsMask (coords 250 perm250) 0) = 12771) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board250 : PriceWitness 250 := by
  apply certify (n := 250) perm250 price250 4 17 rfl rfl (by decide) rfl (by decide)
  rw [budget250.down,coupons250.down,distances250.down]
  decide

private def perm251 : List ℕ := [231, 222, 224, 169, 137, 159, 84, 218, 181, 225, 223, 122, 191, 221, 246, 207, 217, 247, 211, 189, 182, 140, 242, 82, 193, 116, 130, 170, 237, 188, 210, 215, 174, 238, 136, 176, 13, 219, 131, 150, 129, 110, 93, 186, 32, 212, 179, 160, 175, 185, 183, 190, 64, 201, 76, 106, 187, 177, 69, 78, 208, 31, 248, 216, 7, 206, 202, 105, 52, 198, 230, 98, 75, 236, 143, 244, 196, 133, 241, 111, 17, 234, 200, 123, 243, 203, 245, 205, 171, 104, 158, 155, 228, 168, 229, 81, 145, 120, 48, 197, 239, 227, 153, 149, 107, 41, 138, 54, 4, 141, 119, 172, 249, 213, 209, 142, 232, 162, 233, 71, 35, 204, 125, 0, 25, 139, 235, 167, 63, 199, 148, 83, 112, 180, 37, 178, 3, 66, 40, 156, 194, 195, 57, 44, 67, 95, 58, 151, 12, 2, 135, 115, 173, 15, 165, 91, 36, 74, 214, 60, 124, 240, 154, 1, 45, 34, 113, 56, 161, 132, 10, 88, 86, 49, 6, 16, 192, 46, 62, 90, 184, 250, 103, 92, 117, 8, 9, 70, 65, 127, 108, 99, 50, 21, 42, 166, 152, 220, 73, 23, 55, 118, 29, 24, 30, 68, 19, 43, 97, 72, 144, 53, 61, 134, 80, 163, 39, 11, 28, 157, 85, 109, 14, 114, 5, 102, 18, 79, 51, 20, 26, 126, 96, 94, 22, 226, 38, 89, 101, 100, 47, 164, 121, 147, 87, 146, 59, 27, 128, 77, 33]
private def price251 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
set_option maxRecDepth 100000 in
private def budget251 : PLift (gapBudget 251 price251 = 33884) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons251 : PLift (couponTotal (gaps 251 price251) 6 17 = 43240) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances251 : PLift (pop 17 (rowsMask (coords 251 perm251) 0) = 12861) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board251 : PriceWitness 251 := by
  apply certify (n := 251) perm251 price251 6 17 rfl rfl (by decide) rfl (by decide)
  rw [budget251.down,coupons251.down,distances251.down]
  decide

private def perm252 : List ℕ := [209, 161, 105, 47, 122, 133, 211, 16, 67, 15, 59, 121, 74, 70, 14, 51, 107, 114, 21, 138, 28, 146, 52, 39, 185, 6, 78, 159, 11, 92, 23, 55, 90, 1, 49, 64, 20, 8, 181, 37, 135, 87, 61, 110, 40, 134, 26, 88, 17, 123, 174, 81, 10, 143, 19, 240, 3, 50, 42, 27, 29, 126, 2, 221, 57, 106, 35, 63, 38, 65, 68, 96, 182, 25, 168, 18, 24, 169, 179, 244, 130, 56, 98, 7, 30, 79, 149, 136, 80, 77, 139, 91, 104, 116, 102, 113, 158, 191, 60, 43, 178, 34, 93, 196, 12, 108, 58, 195, 85, 150, 9, 120, 118, 45, 36, 32, 151, 33, 201, 202, 119, 248, 109, 129, 4, 153, 62, 89, 145, 137, 156, 71, 100, 72, 230, 128, 41, 112, 232, 180, 132, 99, 184, 0, 223, 46, 82, 73, 13, 154, 53, 210, 140, 226, 157, 31, 190, 166, 48, 186, 247, 243, 127, 86, 66, 220, 227, 5, 141, 216, 236, 225, 171, 229, 95, 235, 215, 242, 131, 219, 44, 204, 245, 251, 231, 165, 152, 241, 222, 163, 69, 125, 176, 199, 76, 228, 238, 160, 233, 148, 142, 224, 111, 188, 103, 83, 175, 170, 189, 54, 246, 192, 212, 101, 203, 97, 198, 22, 193, 239, 187, 217, 147, 164, 155, 115, 173, 200, 194, 214, 172, 84, 206, 213, 75, 197, 249, 207, 94, 218, 167, 250, 177, 208, 234, 117, 162, 205, 237, 183, 124, 144]
private def price252 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
set_option maxRecDepth 100000 in
private def budget252 : PLift (gapBudget 252 price252 = 22296) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons252 : PLift (couponTotal (gaps 252 price252) 4 17 = 29614) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances252 : PLift (pop 17 (rowsMask (coords 252 perm252) 0) = 12979) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board252 : PriceWitness 252 := by
  apply certify (n := 252) perm252 price252 4 17 rfl rfl (by decide) rfl (by decide)
  rw [budget252.down,coupons252.down,distances252.down]
  decide

private def perm253 : List ℕ := [163, 220, 137, 88, 96, 27, 83, 78, 54, 7, 187, 50, 29, 15, 93, 87, 126, 102, 61, 20, 53, 24, 2, 168, 9, 46, 69, 22, 45, 19, 31, 123, 56, 17, 76, 36, 110, 32, 127, 64, 129, 14, 63, 124, 1, 40, 70, 52, 148, 214, 66, 81, 122, 59, 179, 100, 44, 37, 35, 23, 58, 104, 67, 38, 73, 95, 13, 85, 10, 6, 97, 33, 48, 109, 112, 195, 94, 82, 90, 75, 18, 21, 243, 241, 152, 68, 77, 235, 12, 181, 162, 206, 209, 30, 218, 103, 119, 47, 79, 16, 107, 55, 51, 114, 144, 149, 120, 92, 74, 136, 3, 116, 201, 198, 231, 11, 121, 204, 138, 222, 175, 91, 62, 8, 180, 185, 86, 169, 248, 115, 165, 156, 194, 219, 99, 71, 233, 183, 237, 111, 49, 117, 239, 42, 89, 182, 211, 166, 39, 191, 245, 186, 134, 128, 132, 57, 225, 244, 176, 228, 4, 125, 236, 196, 26, 130, 150, 159, 60, 106, 65, 34, 173, 213, 238, 72, 212, 105, 197, 232, 101, 217, 140, 0, 161, 84, 118, 189, 164, 208, 145, 167, 234, 113, 199, 192, 193, 224, 251, 178, 210, 153, 174, 171, 157, 246, 227, 108, 133, 154, 143, 252, 249, 230, 250, 215, 177, 184, 151, 135, 131, 41, 5, 240, 155, 221, 28, 203, 205, 223, 202, 147, 207, 216, 190, 226, 188, 80, 98, 229, 160, 142, 200, 43, 242, 170, 172, 247, 158, 25, 139, 146, 141]
private def price253 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
set_option maxRecDepth 100000 in
private def budget253 : PLift (gapBudget 253 price253 = 40199) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons253 : PLift (couponTotal (gaps 253 price253) 7 17 = 51157) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances253 : PLift (pop 17 (rowsMask (coords 253 perm253) 0) = 13054) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board253 : PriceWitness 253 := by
  apply certify (n := 253) perm253 price253 7 17 rfl rfl (by decide) rfl (by decide)
  rw [budget253.down,coupons253.down,distances253.down]
  decide

private def perm254 : List ℕ := [94, 140, 100, 119, 58, 57, 76, 231, 103, 189, 114, 66, 30, 191, 116, 23, 11, 187, 155, 6, 133, 98, 68, 67, 19, 124, 21, 44, 59, 136, 7, 69, 216, 3, 24, 50, 74, 77, 46, 61, 38, 190, 80, 110, 51, 13, 234, 33, 54, 102, 5, 111, 25, 184, 106, 185, 149, 75, 127, 126, 9, 12, 142, 125, 56, 41, 82, 45, 170, 16, 4, 70, 28, 84, 2, 99, 134, 135, 88, 42, 17, 165, 0, 158, 122, 34, 95, 247, 220, 49, 175, 239, 83, 131, 123, 162, 121, 60, 78, 238, 141, 138, 120, 47, 65, 169, 20, 35, 108, 211, 143, 152, 55, 15, 91, 250, 31, 18, 93, 104, 48, 242, 182, 161, 72, 200, 209, 26, 96, 64, 14, 85, 198, 146, 36, 160, 249, 203, 62, 29, 90, 113, 214, 166, 145, 228, 32, 87, 178, 39, 225, 10, 154, 81, 168, 117, 150, 172, 97, 148, 176, 71, 40, 132, 230, 118, 252, 241, 245, 253, 112, 128, 224, 1, 129, 195, 153, 86, 37, 144, 173, 73, 244, 199, 197, 109, 115, 8, 192, 163, 52, 151, 232, 229, 208, 171, 193, 137, 139, 210, 215, 206, 63, 218, 130, 196, 43, 251, 227, 157, 27, 186, 212, 194, 89, 22, 236, 181, 183, 174, 219, 79, 156, 105, 223, 213, 92, 207, 205, 53, 240, 221, 204, 188, 248, 107, 179, 159, 246, 237, 233, 226, 217, 243, 202, 101, 222, 201, 167, 147, 177, 164, 235, 180]
private def price254 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7]
set_option maxRecDepth 100000 in
private def budget254 : PLift (gapBudget 254 price254 = 40184) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons254 : PLift (couponTotal (gaps 254 price254) 7 17 = 51878) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances254 : PLift (pop 17 (rowsMask (coords 254 perm254) 0) = 13155) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board254 : PriceWitness 254 := by
  apply certify (n := 254) perm254 price254 7 17 rfl rfl (by decide) rfl (by decide)
  rw [budget254.down,coupons254.down,distances254.down]
  decide

private def perm255 : List ℕ := [145, 56, 247, 54, 116, 70, 75, 86, 94, 122, 10, 7, 65, 123, 129, 172, 12, 126, 81, 21, 89, 135, 106, 131, 102, 40, 246, 111, 36, 42, 105, 82, 48, 68, 85, 57, 230, 30, 93, 43, 84, 155, 26, 73, 71, 100, 1, 50, 24, 22, 104, 25, 80, 113, 44, 160, 127, 67, 74, 203, 18, 45, 41, 53, 227, 32, 34, 39, 23, 193, 27, 3, 11, 38, 4, 83, 33, 137, 138, 213, 149, 17, 0, 8, 109, 52, 47, 101, 195, 51, 5, 125, 173, 49, 108, 119, 221, 189, 13, 59, 209, 110, 46, 250, 14, 2, 226, 15, 112, 202, 128, 136, 35, 98, 115, 55, 143, 133, 63, 91, 76, 251, 207, 244, 6, 200, 163, 58, 142, 120, 190, 206, 20, 78, 37, 77, 215, 90, 141, 188, 198, 161, 184, 245, 248, 31, 168, 187, 79, 9, 60, 134, 219, 175, 117, 114, 151, 169, 220, 150, 146, 186, 223, 95, 242, 107, 241, 72, 28, 232, 130, 178, 148, 140, 99, 154, 216, 217, 29, 69, 158, 166, 204, 103, 177, 66, 176, 194, 167, 183, 171, 144, 208, 157, 97, 224, 212, 87, 222, 16, 88, 201, 147, 197, 233, 240, 124, 234, 181, 19, 164, 174, 254, 253, 235, 92, 118, 214, 185, 243, 61, 96, 152, 180, 239, 252, 205, 179, 165, 153, 192, 228, 156, 170, 231, 162, 121, 249, 62, 218, 238, 139, 199, 236, 64, 191, 229, 225, 132, 159, 196, 237, 182, 211, 210]
private def price255 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
set_option maxRecDepth 100000 in
private def budget255 : PLift (gapBudget 255 price255 = 29046) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons255 : PLift (couponTotal (gaps 255 price255) 5 17 = 37275) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances255 : PLift (pop 17 (rowsMask (coords 255 perm255) 0) = 13267) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board255 : PriceWitness 255 := by
  apply certify (n := 255) perm255 price255 5 17 rfl rfl (by decide) rfl (by decide)
  rw [budget255.down,coupons255.down,distances255.down]
  decide

private def perm256 : List ℕ := [238, 225, 237, 136, 143, 75, 197, 229, 194, 228, 199, 210, 222, 86, 217, 181, 223, 127, 192, 246, 200, 255, 157, 212, 64, 215, 232, 154, 141, 142, 55, 195, 148, 149, 70, 175, 185, 242, 122, 164, 91, 111, 163, 61, 67, 245, 62, 170, 231, 244, 158, 135, 213, 182, 230, 233, 83, 203, 235, 179, 198, 216, 187, 186, 139, 130, 191, 128, 247, 102, 201, 112, 224, 138, 171, 35, 77, 66, 46, 251, 162, 206, 180, 151, 241, 248, 202, 124, 90, 167, 183, 208, 165, 137, 211, 10, 146, 118, 161, 176, 189, 250, 54, 80, 226, 116, 19, 196, 221, 254, 99, 205, 150, 132, 125, 172, 155, 184, 72, 147, 96, 178, 121, 166, 145, 43, 177, 9, 156, 152, 174, 109, 243, 110, 7, 65, 131, 79, 140, 252, 20, 89, 32, 240, 23, 28, 13, 253, 168, 133, 58, 204, 193, 42, 113, 239, 39, 5, 117, 214, 57, 49, 100, 123, 18, 4, 1, 22, 218, 144, 40, 119, 31, 97, 84, 234, 25, 160, 30, 53, 169, 159, 21, 29, 36, 88, 207, 16, 17, 92, 3, 108, 2, 73, 60, 120, 34, 126, 95, 81, 249, 69, 41, 190, 6, 38, 94, 11, 87, 71, 48, 0, 115, 173, 107, 209, 219, 27, 63, 14, 15, 78, 37, 12, 236, 8, 103, 56, 114, 47, 33, 52, 220, 153, 26, 76, 104, 106, 45, 50, 74, 134, 82, 98, 105, 93, 129, 51, 59, 85, 227, 44, 101, 188, 24, 68]
private def price256 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 4, 4, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
set_option maxRecDepth 100000 in
private def budget256 : PLift (gapBudget 256 price256 = 46835) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def coupons256 : PLift (couponTotal (gaps 256 price256) 8 17 = 59927) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def distances256 : PLift (pop 17 (rowsMask (coords 256 perm256) 0) = 13346) := ⟨rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem board256 : PriceWitness 256 := by
  apply certify (n := 256) perm256 price256 8 17 rfl rfl (by decide) rfl (by decide)
  rw [budget256.down,coupons256.down,distances256.down]
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem finite_certificate : OMA.R_oeis_a320574_R1_H1_R3.H1 := by
  intro n low high
  by_cases h130 : n ≤ 130
  ·
    by_cases h67 : n ≤ 67
    ·
      by_cases h36 : n ≤ 36
      ·
        by_cases h20 : n ≤ 20
        ·
          by_cases h12 : n ≤ 12
          ·
            by_cases h8 : n ≤ 8
            ·
              by_cases h6 : n ≤ 6
              ·
                by_cases h5 : n ≤ 5
                ·
                  have e : n = 5 := by omega
                  subst n
                  exact board5
                ·
                  have e : n = 6 := by omega
                  subst n
                  exact board6
              ·
                by_cases h7 : n ≤ 7
                ·
                  have e : n = 7 := by omega
                  subst n
                  exact board7
                ·
                  have e : n = 8 := by omega
                  subst n
                  exact board8
            ·
              by_cases h10 : n ≤ 10
              ·
                by_cases h9 : n ≤ 9
                ·
                  have e : n = 9 := by omega
                  subst n
                  exact board9
                ·
                  have e : n = 10 := by omega
                  subst n
                  exact board10
              ·
                by_cases h11 : n ≤ 11
                ·
                  have e : n = 11 := by omega
                  subst n
                  exact board11
                ·
                  have e : n = 12 := by omega
                  subst n
                  exact board12
          ·
            by_cases h16 : n ≤ 16
            ·
              by_cases h14 : n ≤ 14
              ·
                by_cases h13 : n ≤ 13
                ·
                  have e : n = 13 := by omega
                  subst n
                  exact board13
                ·
                  have e : n = 14 := by omega
                  subst n
                  exact board14
              ·
                by_cases h15 : n ≤ 15
                ·
                  have e : n = 15 := by omega
                  subst n
                  exact board15
                ·
                  have e : n = 16 := by omega
                  subst n
                  exact board16
            ·
              by_cases h18 : n ≤ 18
              ·
                by_cases h17 : n ≤ 17
                ·
                  have e : n = 17 := by omega
                  subst n
                  exact board17
                ·
                  have e : n = 18 := by omega
                  subst n
                  exact board18
              ·
                by_cases h19 : n ≤ 19
                ·
                  have e : n = 19 := by omega
                  subst n
                  exact board19
                ·
                  have e : n = 20 := by omega
                  subst n
                  exact board20
        ·
          by_cases h28 : n ≤ 28
          ·
            by_cases h24 : n ≤ 24
            ·
              by_cases h22 : n ≤ 22
              ·
                by_cases h21 : n ≤ 21
                ·
                  have e : n = 21 := by omega
                  subst n
                  exact board21
                ·
                  have e : n = 22 := by omega
                  subst n
                  exact board22
              ·
                by_cases h23 : n ≤ 23
                ·
                  have e : n = 23 := by omega
                  subst n
                  exact board23
                ·
                  have e : n = 24 := by omega
                  subst n
                  exact board24
            ·
              by_cases h26 : n ≤ 26
              ·
                by_cases h25 : n ≤ 25
                ·
                  have e : n = 25 := by omega
                  subst n
                  exact board25
                ·
                  have e : n = 26 := by omega
                  subst n
                  exact board26
              ·
                by_cases h27 : n ≤ 27
                ·
                  have e : n = 27 := by omega
                  subst n
                  exact board27
                ·
                  have e : n = 28 := by omega
                  subst n
                  exact board28
          ·
            by_cases h32 : n ≤ 32
            ·
              by_cases h30 : n ≤ 30
              ·
                by_cases h29 : n ≤ 29
                ·
                  have e : n = 29 := by omega
                  subst n
                  exact board29
                ·
                  have e : n = 30 := by omega
                  subst n
                  exact board30
              ·
                by_cases h31 : n ≤ 31
                ·
                  have e : n = 31 := by omega
                  subst n
                  exact board31
                ·
                  have e : n = 32 := by omega
                  subst n
                  exact board32
            ·
              by_cases h34 : n ≤ 34
              ·
                by_cases h33 : n ≤ 33
                ·
                  have e : n = 33 := by omega
                  subst n
                  exact board33
                ·
                  have e : n = 34 := by omega
                  subst n
                  exact board34
              ·
                by_cases h35 : n ≤ 35
                ·
                  have e : n = 35 := by omega
                  subst n
                  exact board35
                ·
                  have e : n = 36 := by omega
                  subst n
                  exact board36
      ·
        by_cases h52 : n ≤ 52
        ·
          by_cases h44 : n ≤ 44
          ·
            by_cases h40 : n ≤ 40
            ·
              by_cases h38 : n ≤ 38
              ·
                by_cases h37 : n ≤ 37
                ·
                  have e : n = 37 := by omega
                  subst n
                  exact board37
                ·
                  have e : n = 38 := by omega
                  subst n
                  exact board38
              ·
                by_cases h39 : n ≤ 39
                ·
                  have e : n = 39 := by omega
                  subst n
                  exact board39
                ·
                  have e : n = 40 := by omega
                  subst n
                  exact board40
            ·
              by_cases h42 : n ≤ 42
              ·
                by_cases h41 : n ≤ 41
                ·
                  have e : n = 41 := by omega
                  subst n
                  exact board41
                ·
                  have e : n = 42 := by omega
                  subst n
                  exact board42
              ·
                by_cases h43 : n ≤ 43
                ·
                  have e : n = 43 := by omega
                  subst n
                  exact board43
                ·
                  have e : n = 44 := by omega
                  subst n
                  exact board44
          ·
            by_cases h48 : n ≤ 48
            ·
              by_cases h46 : n ≤ 46
              ·
                by_cases h45 : n ≤ 45
                ·
                  have e : n = 45 := by omega
                  subst n
                  exact board45
                ·
                  have e : n = 46 := by omega
                  subst n
                  exact board46
              ·
                by_cases h47 : n ≤ 47
                ·
                  have e : n = 47 := by omega
                  subst n
                  exact board47
                ·
                  have e : n = 48 := by omega
                  subst n
                  exact board48
            ·
              by_cases h50 : n ≤ 50
              ·
                by_cases h49 : n ≤ 49
                ·
                  have e : n = 49 := by omega
                  subst n
                  exact board49
                ·
                  have e : n = 50 := by omega
                  subst n
                  exact board50
              ·
                by_cases h51 : n ≤ 51
                ·
                  have e : n = 51 := by omega
                  subst n
                  exact board51
                ·
                  have e : n = 52 := by omega
                  subst n
                  exact board52
        ·
          by_cases h60 : n ≤ 60
          ·
            by_cases h56 : n ≤ 56
            ·
              by_cases h54 : n ≤ 54
              ·
                by_cases h53 : n ≤ 53
                ·
                  have e : n = 53 := by omega
                  subst n
                  exact board53
                ·
                  have e : n = 54 := by omega
                  subst n
                  exact board54
              ·
                by_cases h55 : n ≤ 55
                ·
                  have e : n = 55 := by omega
                  subst n
                  exact board55
                ·
                  have e : n = 56 := by omega
                  subst n
                  exact board56
            ·
              by_cases h58 : n ≤ 58
              ·
                by_cases h57 : n ≤ 57
                ·
                  have e : n = 57 := by omega
                  subst n
                  exact board57
                ·
                  have e : n = 58 := by omega
                  subst n
                  exact board58
              ·
                by_cases h59 : n ≤ 59
                ·
                  have e : n = 59 := by omega
                  subst n
                  exact board59
                ·
                  have e : n = 60 := by omega
                  subst n
                  exact board60
          ·
            by_cases h64 : n ≤ 64
            ·
              by_cases h62 : n ≤ 62
              ·
                by_cases h61 : n ≤ 61
                ·
                  have e : n = 61 := by omega
                  subst n
                  exact board61
                ·
                  have e : n = 62 := by omega
                  subst n
                  exact board62
              ·
                by_cases h63 : n ≤ 63
                ·
                  have e : n = 63 := by omega
                  subst n
                  exact board63
                ·
                  have e : n = 64 := by omega
                  subst n
                  exact board64
            ·
              by_cases h66 : n ≤ 66
              ·
                by_cases h65 : n ≤ 65
                ·
                  have e : n = 65 := by omega
                  subst n
                  exact board65
                ·
                  have e : n = 66 := by omega
                  subst n
                  exact board66
              ·
                have e : n = 67 := by omega
                subst n
                exact board67
    ·
      by_cases h99 : n ≤ 99
      ·
        by_cases h83 : n ≤ 83
        ·
          by_cases h75 : n ≤ 75
          ·
            by_cases h71 : n ≤ 71
            ·
              by_cases h69 : n ≤ 69
              ·
                by_cases h68 : n ≤ 68
                ·
                  have e : n = 68 := by omega
                  subst n
                  exact board68
                ·
                  have e : n = 69 := by omega
                  subst n
                  exact board69
              ·
                by_cases h70 : n ≤ 70
                ·
                  have e : n = 70 := by omega
                  subst n
                  exact board70
                ·
                  have e : n = 71 := by omega
                  subst n
                  exact board71
            ·
              by_cases h73 : n ≤ 73
              ·
                by_cases h72 : n ≤ 72
                ·
                  have e : n = 72 := by omega
                  subst n
                  exact board72
                ·
                  have e : n = 73 := by omega
                  subst n
                  exact board73
              ·
                by_cases h74 : n ≤ 74
                ·
                  have e : n = 74 := by omega
                  subst n
                  exact board74
                ·
                  have e : n = 75 := by omega
                  subst n
                  exact board75
          ·
            by_cases h79 : n ≤ 79
            ·
              by_cases h77 : n ≤ 77
              ·
                by_cases h76 : n ≤ 76
                ·
                  have e : n = 76 := by omega
                  subst n
                  exact board76
                ·
                  have e : n = 77 := by omega
                  subst n
                  exact board77
              ·
                by_cases h78 : n ≤ 78
                ·
                  have e : n = 78 := by omega
                  subst n
                  exact board78
                ·
                  have e : n = 79 := by omega
                  subst n
                  exact board79
            ·
              by_cases h81 : n ≤ 81
              ·
                by_cases h80 : n ≤ 80
                ·
                  have e : n = 80 := by omega
                  subst n
                  exact board80
                ·
                  have e : n = 81 := by omega
                  subst n
                  exact board81
              ·
                by_cases h82 : n ≤ 82
                ·
                  have e : n = 82 := by omega
                  subst n
                  exact board82
                ·
                  have e : n = 83 := by omega
                  subst n
                  exact board83
        ·
          by_cases h91 : n ≤ 91
          ·
            by_cases h87 : n ≤ 87
            ·
              by_cases h85 : n ≤ 85
              ·
                by_cases h84 : n ≤ 84
                ·
                  have e : n = 84 := by omega
                  subst n
                  exact board84
                ·
                  have e : n = 85 := by omega
                  subst n
                  exact board85
              ·
                by_cases h86 : n ≤ 86
                ·
                  have e : n = 86 := by omega
                  subst n
                  exact board86
                ·
                  have e : n = 87 := by omega
                  subst n
                  exact board87
            ·
              by_cases h89 : n ≤ 89
              ·
                by_cases h88 : n ≤ 88
                ·
                  have e : n = 88 := by omega
                  subst n
                  exact board88
                ·
                  have e : n = 89 := by omega
                  subst n
                  exact board89
              ·
                by_cases h90 : n ≤ 90
                ·
                  have e : n = 90 := by omega
                  subst n
                  exact board90
                ·
                  have e : n = 91 := by omega
                  subst n
                  exact board91
          ·
            by_cases h95 : n ≤ 95
            ·
              by_cases h93 : n ≤ 93
              ·
                by_cases h92 : n ≤ 92
                ·
                  have e : n = 92 := by omega
                  subst n
                  exact board92
                ·
                  have e : n = 93 := by omega
                  subst n
                  exact board93
              ·
                by_cases h94 : n ≤ 94
                ·
                  have e : n = 94 := by omega
                  subst n
                  exact board94
                ·
                  have e : n = 95 := by omega
                  subst n
                  exact board95
            ·
              by_cases h97 : n ≤ 97
              ·
                by_cases h96 : n ≤ 96
                ·
                  have e : n = 96 := by omega
                  subst n
                  exact board96
                ·
                  have e : n = 97 := by omega
                  subst n
                  exact board97
              ·
                by_cases h98 : n ≤ 98
                ·
                  have e : n = 98 := by omega
                  subst n
                  exact board98
                ·
                  have e : n = 99 := by omega
                  subst n
                  exact board99
      ·
        by_cases h115 : n ≤ 115
        ·
          by_cases h107 : n ≤ 107
          ·
            by_cases h103 : n ≤ 103
            ·
              by_cases h101 : n ≤ 101
              ·
                by_cases h100 : n ≤ 100
                ·
                  have e : n = 100 := by omega
                  subst n
                  exact board100
                ·
                  have e : n = 101 := by omega
                  subst n
                  exact board101
              ·
                by_cases h102 : n ≤ 102
                ·
                  have e : n = 102 := by omega
                  subst n
                  exact board102
                ·
                  have e : n = 103 := by omega
                  subst n
                  exact board103
            ·
              by_cases h105 : n ≤ 105
              ·
                by_cases h104 : n ≤ 104
                ·
                  have e : n = 104 := by omega
                  subst n
                  exact board104
                ·
                  have e : n = 105 := by omega
                  subst n
                  exact board105
              ·
                by_cases h106 : n ≤ 106
                ·
                  have e : n = 106 := by omega
                  subst n
                  exact board106
                ·
                  have e : n = 107 := by omega
                  subst n
                  exact board107
          ·
            by_cases h111 : n ≤ 111
            ·
              by_cases h109 : n ≤ 109
              ·
                by_cases h108 : n ≤ 108
                ·
                  have e : n = 108 := by omega
                  subst n
                  exact board108
                ·
                  have e : n = 109 := by omega
                  subst n
                  exact board109
              ·
                by_cases h110 : n ≤ 110
                ·
                  have e : n = 110 := by omega
                  subst n
                  exact board110
                ·
                  have e : n = 111 := by omega
                  subst n
                  exact board111
            ·
              by_cases h113 : n ≤ 113
              ·
                by_cases h112 : n ≤ 112
                ·
                  have e : n = 112 := by omega
                  subst n
                  exact board112
                ·
                  have e : n = 113 := by omega
                  subst n
                  exact board113
              ·
                by_cases h114 : n ≤ 114
                ·
                  have e : n = 114 := by omega
                  subst n
                  exact board114
                ·
                  have e : n = 115 := by omega
                  subst n
                  exact board115
        ·
          by_cases h123 : n ≤ 123
          ·
            by_cases h119 : n ≤ 119
            ·
              by_cases h117 : n ≤ 117
              ·
                by_cases h116 : n ≤ 116
                ·
                  have e : n = 116 := by omega
                  subst n
                  exact board116
                ·
                  have e : n = 117 := by omega
                  subst n
                  exact board117
              ·
                by_cases h118 : n ≤ 118
                ·
                  have e : n = 118 := by omega
                  subst n
                  exact board118
                ·
                  have e : n = 119 := by omega
                  subst n
                  exact board119
            ·
              by_cases h121 : n ≤ 121
              ·
                by_cases h120 : n ≤ 120
                ·
                  have e : n = 120 := by omega
                  subst n
                  exact board120
                ·
                  have e : n = 121 := by omega
                  subst n
                  exact board121
              ·
                by_cases h122 : n ≤ 122
                ·
                  have e : n = 122 := by omega
                  subst n
                  exact board122
                ·
                  have e : n = 123 := by omega
                  subst n
                  exact board123
          ·
            by_cases h127 : n ≤ 127
            ·
              by_cases h125 : n ≤ 125
              ·
                by_cases h124 : n ≤ 124
                ·
                  have e : n = 124 := by omega
                  subst n
                  exact board124
                ·
                  have e : n = 125 := by omega
                  subst n
                  exact board125
              ·
                by_cases h126 : n ≤ 126
                ·
                  have e : n = 126 := by omega
                  subst n
                  exact board126
                ·
                  have e : n = 127 := by omega
                  subst n
                  exact board127
            ·
              by_cases h129 : n ≤ 129
              ·
                by_cases h128 : n ≤ 128
                ·
                  have e : n = 128 := by omega
                  subst n
                  exact board128
                ·
                  have e : n = 129 := by omega
                  subst n
                  exact board129
              ·
                have e : n = 130 := by omega
                subst n
                exact board130
  ·
    by_cases h193 : n ≤ 193
    ·
      by_cases h162 : n ≤ 162
      ·
        by_cases h146 : n ≤ 146
        ·
          by_cases h138 : n ≤ 138
          ·
            by_cases h134 : n ≤ 134
            ·
              by_cases h132 : n ≤ 132
              ·
                by_cases h131 : n ≤ 131
                ·
                  have e : n = 131 := by omega
                  subst n
                  exact board131
                ·
                  have e : n = 132 := by omega
                  subst n
                  exact board132
              ·
                by_cases h133 : n ≤ 133
                ·
                  have e : n = 133 := by omega
                  subst n
                  exact board133
                ·
                  have e : n = 134 := by omega
                  subst n
                  exact board134
            ·
              by_cases h136 : n ≤ 136
              ·
                by_cases h135 : n ≤ 135
                ·
                  have e : n = 135 := by omega
                  subst n
                  exact board135
                ·
                  have e : n = 136 := by omega
                  subst n
                  exact board136
              ·
                by_cases h137 : n ≤ 137
                ·
                  have e : n = 137 := by omega
                  subst n
                  exact board137
                ·
                  have e : n = 138 := by omega
                  subst n
                  exact board138
          ·
            by_cases h142 : n ≤ 142
            ·
              by_cases h140 : n ≤ 140
              ·
                by_cases h139 : n ≤ 139
                ·
                  have e : n = 139 := by omega
                  subst n
                  exact board139
                ·
                  have e : n = 140 := by omega
                  subst n
                  exact board140
              ·
                by_cases h141 : n ≤ 141
                ·
                  have e : n = 141 := by omega
                  subst n
                  exact board141
                ·
                  have e : n = 142 := by omega
                  subst n
                  exact board142
            ·
              by_cases h144 : n ≤ 144
              ·
                by_cases h143 : n ≤ 143
                ·
                  have e : n = 143 := by omega
                  subst n
                  exact board143
                ·
                  have e : n = 144 := by omega
                  subst n
                  exact board144
              ·
                by_cases h145 : n ≤ 145
                ·
                  have e : n = 145 := by omega
                  subst n
                  exact board145
                ·
                  have e : n = 146 := by omega
                  subst n
                  exact board146
        ·
          by_cases h154 : n ≤ 154
          ·
            by_cases h150 : n ≤ 150
            ·
              by_cases h148 : n ≤ 148
              ·
                by_cases h147 : n ≤ 147
                ·
                  have e : n = 147 := by omega
                  subst n
                  exact board147
                ·
                  have e : n = 148 := by omega
                  subst n
                  exact board148
              ·
                by_cases h149 : n ≤ 149
                ·
                  have e : n = 149 := by omega
                  subst n
                  exact board149
                ·
                  have e : n = 150 := by omega
                  subst n
                  exact board150
            ·
              by_cases h152 : n ≤ 152
              ·
                by_cases h151 : n ≤ 151
                ·
                  have e : n = 151 := by omega
                  subst n
                  exact board151
                ·
                  have e : n = 152 := by omega
                  subst n
                  exact board152
              ·
                by_cases h153 : n ≤ 153
                ·
                  have e : n = 153 := by omega
                  subst n
                  exact board153
                ·
                  have e : n = 154 := by omega
                  subst n
                  exact board154
          ·
            by_cases h158 : n ≤ 158
            ·
              by_cases h156 : n ≤ 156
              ·
                by_cases h155 : n ≤ 155
                ·
                  have e : n = 155 := by omega
                  subst n
                  exact board155
                ·
                  have e : n = 156 := by omega
                  subst n
                  exact board156
              ·
                by_cases h157 : n ≤ 157
                ·
                  have e : n = 157 := by omega
                  subst n
                  exact board157
                ·
                  have e : n = 158 := by omega
                  subst n
                  exact board158
            ·
              by_cases h160 : n ≤ 160
              ·
                by_cases h159 : n ≤ 159
                ·
                  have e : n = 159 := by omega
                  subst n
                  exact board159
                ·
                  have e : n = 160 := by omega
                  subst n
                  exact board160
              ·
                by_cases h161 : n ≤ 161
                ·
                  have e : n = 161 := by omega
                  subst n
                  exact board161
                ·
                  have e : n = 162 := by omega
                  subst n
                  exact board162
      ·
        by_cases h178 : n ≤ 178
        ·
          by_cases h170 : n ≤ 170
          ·
            by_cases h166 : n ≤ 166
            ·
              by_cases h164 : n ≤ 164
              ·
                by_cases h163 : n ≤ 163
                ·
                  have e : n = 163 := by omega
                  subst n
                  exact board163
                ·
                  have e : n = 164 := by omega
                  subst n
                  exact board164
              ·
                by_cases h165 : n ≤ 165
                ·
                  have e : n = 165 := by omega
                  subst n
                  exact board165
                ·
                  have e : n = 166 := by omega
                  subst n
                  exact board166
            ·
              by_cases h168 : n ≤ 168
              ·
                by_cases h167 : n ≤ 167
                ·
                  have e : n = 167 := by omega
                  subst n
                  exact board167
                ·
                  have e : n = 168 := by omega
                  subst n
                  exact board168
              ·
                by_cases h169 : n ≤ 169
                ·
                  have e : n = 169 := by omega
                  subst n
                  exact board169
                ·
                  have e : n = 170 := by omega
                  subst n
                  exact board170
          ·
            by_cases h174 : n ≤ 174
            ·
              by_cases h172 : n ≤ 172
              ·
                by_cases h171 : n ≤ 171
                ·
                  have e : n = 171 := by omega
                  subst n
                  exact board171
                ·
                  have e : n = 172 := by omega
                  subst n
                  exact board172
              ·
                by_cases h173 : n ≤ 173
                ·
                  have e : n = 173 := by omega
                  subst n
                  exact board173
                ·
                  have e : n = 174 := by omega
                  subst n
                  exact board174
            ·
              by_cases h176 : n ≤ 176
              ·
                by_cases h175 : n ≤ 175
                ·
                  have e : n = 175 := by omega
                  subst n
                  exact board175
                ·
                  have e : n = 176 := by omega
                  subst n
                  exact board176
              ·
                by_cases h177 : n ≤ 177
                ·
                  have e : n = 177 := by omega
                  subst n
                  exact board177
                ·
                  have e : n = 178 := by omega
                  subst n
                  exact board178
        ·
          by_cases h186 : n ≤ 186
          ·
            by_cases h182 : n ≤ 182
            ·
              by_cases h180 : n ≤ 180
              ·
                by_cases h179 : n ≤ 179
                ·
                  have e : n = 179 := by omega
                  subst n
                  exact board179
                ·
                  have e : n = 180 := by omega
                  subst n
                  exact board180
              ·
                by_cases h181 : n ≤ 181
                ·
                  have e : n = 181 := by omega
                  subst n
                  exact board181
                ·
                  have e : n = 182 := by omega
                  subst n
                  exact board182
            ·
              by_cases h184 : n ≤ 184
              ·
                by_cases h183 : n ≤ 183
                ·
                  have e : n = 183 := by omega
                  subst n
                  exact board183
                ·
                  have e : n = 184 := by omega
                  subst n
                  exact board184
              ·
                by_cases h185 : n ≤ 185
                ·
                  have e : n = 185 := by omega
                  subst n
                  exact board185
                ·
                  have e : n = 186 := by omega
                  subst n
                  exact board186
          ·
            by_cases h190 : n ≤ 190
            ·
              by_cases h188 : n ≤ 188
              ·
                by_cases h187 : n ≤ 187
                ·
                  have e : n = 187 := by omega
                  subst n
                  exact board187
                ·
                  have e : n = 188 := by omega
                  subst n
                  exact board188
              ·
                by_cases h189 : n ≤ 189
                ·
                  have e : n = 189 := by omega
                  subst n
                  exact board189
                ·
                  have e : n = 190 := by omega
                  subst n
                  exact board190
            ·
              by_cases h192 : n ≤ 192
              ·
                by_cases h191 : n ≤ 191
                ·
                  have e : n = 191 := by omega
                  subst n
                  exact board191
                ·
                  have e : n = 192 := by omega
                  subst n
                  exact board192
              ·
                have e : n = 193 := by omega
                subst n
                exact board193
    ·
      by_cases h225 : n ≤ 225
      ·
        by_cases h209 : n ≤ 209
        ·
          by_cases h201 : n ≤ 201
          ·
            by_cases h197 : n ≤ 197
            ·
              by_cases h195 : n ≤ 195
              ·
                by_cases h194 : n ≤ 194
                ·
                  have e : n = 194 := by omega
                  subst n
                  exact board194
                ·
                  have e : n = 195 := by omega
                  subst n
                  exact board195
              ·
                by_cases h196 : n ≤ 196
                ·
                  have e : n = 196 := by omega
                  subst n
                  exact board196
                ·
                  have e : n = 197 := by omega
                  subst n
                  exact board197
            ·
              by_cases h199 : n ≤ 199
              ·
                by_cases h198 : n ≤ 198
                ·
                  have e : n = 198 := by omega
                  subst n
                  exact board198
                ·
                  have e : n = 199 := by omega
                  subst n
                  exact board199
              ·
                by_cases h200 : n ≤ 200
                ·
                  have e : n = 200 := by omega
                  subst n
                  exact board200
                ·
                  have e : n = 201 := by omega
                  subst n
                  exact board201
          ·
            by_cases h205 : n ≤ 205
            ·
              by_cases h203 : n ≤ 203
              ·
                by_cases h202 : n ≤ 202
                ·
                  have e : n = 202 := by omega
                  subst n
                  exact board202
                ·
                  have e : n = 203 := by omega
                  subst n
                  exact board203
              ·
                by_cases h204 : n ≤ 204
                ·
                  have e : n = 204 := by omega
                  subst n
                  exact board204
                ·
                  have e : n = 205 := by omega
                  subst n
                  exact board205
            ·
              by_cases h207 : n ≤ 207
              ·
                by_cases h206 : n ≤ 206
                ·
                  have e : n = 206 := by omega
                  subst n
                  exact board206
                ·
                  have e : n = 207 := by omega
                  subst n
                  exact board207
              ·
                by_cases h208 : n ≤ 208
                ·
                  have e : n = 208 := by omega
                  subst n
                  exact board208
                ·
                  have e : n = 209 := by omega
                  subst n
                  exact board209
        ·
          by_cases h217 : n ≤ 217
          ·
            by_cases h213 : n ≤ 213
            ·
              by_cases h211 : n ≤ 211
              ·
                by_cases h210 : n ≤ 210
                ·
                  have e : n = 210 := by omega
                  subst n
                  exact board210
                ·
                  have e : n = 211 := by omega
                  subst n
                  exact board211
              ·
                by_cases h212 : n ≤ 212
                ·
                  have e : n = 212 := by omega
                  subst n
                  exact board212
                ·
                  have e : n = 213 := by omega
                  subst n
                  exact board213
            ·
              by_cases h215 : n ≤ 215
              ·
                by_cases h214 : n ≤ 214
                ·
                  have e : n = 214 := by omega
                  subst n
                  exact board214
                ·
                  have e : n = 215 := by omega
                  subst n
                  exact board215
              ·
                by_cases h216 : n ≤ 216
                ·
                  have e : n = 216 := by omega
                  subst n
                  exact board216
                ·
                  have e : n = 217 := by omega
                  subst n
                  exact board217
          ·
            by_cases h221 : n ≤ 221
            ·
              by_cases h219 : n ≤ 219
              ·
                by_cases h218 : n ≤ 218
                ·
                  have e : n = 218 := by omega
                  subst n
                  exact board218
                ·
                  have e : n = 219 := by omega
                  subst n
                  exact board219
              ·
                by_cases h220 : n ≤ 220
                ·
                  have e : n = 220 := by omega
                  subst n
                  exact board220
                ·
                  have e : n = 221 := by omega
                  subst n
                  exact board221
            ·
              by_cases h223 : n ≤ 223
              ·
                by_cases h222 : n ≤ 222
                ·
                  have e : n = 222 := by omega
                  subst n
                  exact board222
                ·
                  have e : n = 223 := by omega
                  subst n
                  exact board223
              ·
                by_cases h224 : n ≤ 224
                ·
                  have e : n = 224 := by omega
                  subst n
                  exact board224
                ·
                  have e : n = 225 := by omega
                  subst n
                  exact board225
      ·
        by_cases h241 : n ≤ 241
        ·
          by_cases h233 : n ≤ 233
          ·
            by_cases h229 : n ≤ 229
            ·
              by_cases h227 : n ≤ 227
              ·
                by_cases h226 : n ≤ 226
                ·
                  have e : n = 226 := by omega
                  subst n
                  exact board226
                ·
                  have e : n = 227 := by omega
                  subst n
                  exact board227
              ·
                by_cases h228 : n ≤ 228
                ·
                  have e : n = 228 := by omega
                  subst n
                  exact board228
                ·
                  have e : n = 229 := by omega
                  subst n
                  exact board229
            ·
              by_cases h231 : n ≤ 231
              ·
                by_cases h230 : n ≤ 230
                ·
                  have e : n = 230 := by omega
                  subst n
                  exact board230
                ·
                  have e : n = 231 := by omega
                  subst n
                  exact board231
              ·
                by_cases h232 : n ≤ 232
                ·
                  have e : n = 232 := by omega
                  subst n
                  exact board232
                ·
                  have e : n = 233 := by omega
                  subst n
                  exact board233
          ·
            by_cases h237 : n ≤ 237
            ·
              by_cases h235 : n ≤ 235
              ·
                by_cases h234 : n ≤ 234
                ·
                  have e : n = 234 := by omega
                  subst n
                  exact board234
                ·
                  have e : n = 235 := by omega
                  subst n
                  exact board235
              ·
                by_cases h236 : n ≤ 236
                ·
                  have e : n = 236 := by omega
                  subst n
                  exact board236
                ·
                  have e : n = 237 := by omega
                  subst n
                  exact board237
            ·
              by_cases h239 : n ≤ 239
              ·
                by_cases h238 : n ≤ 238
                ·
                  have e : n = 238 := by omega
                  subst n
                  exact board238
                ·
                  have e : n = 239 := by omega
                  subst n
                  exact board239
              ·
                by_cases h240 : n ≤ 240
                ·
                  have e : n = 240 := by omega
                  subst n
                  exact board240
                ·
                  have e : n = 241 := by omega
                  subst n
                  exact board241
        ·
          by_cases h249 : n ≤ 249
          ·
            by_cases h245 : n ≤ 245
            ·
              by_cases h243 : n ≤ 243
              ·
                by_cases h242 : n ≤ 242
                ·
                  have e : n = 242 := by omega
                  subst n
                  exact board242
                ·
                  have e : n = 243 := by omega
                  subst n
                  exact board243
              ·
                by_cases h244 : n ≤ 244
                ·
                  have e : n = 244 := by omega
                  subst n
                  exact board244
                ·
                  have e : n = 245 := by omega
                  subst n
                  exact board245
            ·
              by_cases h247 : n ≤ 247
              ·
                by_cases h246 : n ≤ 246
                ·
                  have e : n = 246 := by omega
                  subst n
                  exact board246
                ·
                  have e : n = 247 := by omega
                  subst n
                  exact board247
              ·
                by_cases h248 : n ≤ 248
                ·
                  have e : n = 248 := by omega
                  subst n
                  exact board248
                ·
                  have e : n = 249 := by omega
                  subst n
                  exact board249
          ·
            by_cases h253 : n ≤ 253
            ·
              by_cases h251 : n ≤ 251
              ·
                by_cases h250 : n ≤ 250
                ·
                  have e : n = 250 := by omega
                  subst n
                  exact board250
                ·
                  have e : n = 251 := by omega
                  subst n
                  exact board251
              ·
                by_cases h252 : n ≤ 252
                ·
                  have e : n = 252 := by omega
                  subst n
                  exact board252
                ·
                  have e : n = 253 := by omega
                  subst n
                  exact board253
            ·
              by_cases h255 : n ≤ 255
              ·
                by_cases h254 : n ≤ 254
                ·
                  have e : n = 254 := by omega
                  subst n
                  exact board254
                ·
                  have e : n = 255 := by omega
                  subst n
                  exact board255
              ·
                have e : n = 256 := by omega
                subst n
                exact board256

end DiagonalRookNumerics

theorem OMA.solution : OMA.R_oeis_a320574_R1_H1_R3.H1 := DiagonalRookNumerics.finite_certificate
