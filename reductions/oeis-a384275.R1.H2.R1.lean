import OMAReductions.R_oeis_a384275_R1

/-! First appearances of prime factors in Scott R. Shannon's sequence A384275.
The finite-prefix and greedy specification lemmas are from @vidvudsc's
merged proof of oeis-a384275.R1.H1 (PR 229270, building on the permutation
result of @fundedkaizen in PR 163840).
Credit: @ZedingZhang for the first-multiple counting argument. -/
namespace ShannonPrimeIndex
open OMA.S_oeis_a384275

private lemma gcd_gt_one {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hpos : 0 < x) : 1 < x.gcd y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hx hy))

private lemma shared_prime {x y : ℕ} (h : 1 < x.gcd y) :
    ∃ p, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (ne_of_gt h)
  exact ⟨p, hp, hpd.trans (Nat.gcd_dvd_left _ _), hpd.trans (Nat.gcd_dvd_right _ _)⟩

private noncomputable def value (k : ℕ) : ℕ := (terms k).headD 0

private lemma value_zero : value 0 = 4 := rfl

private lemma value_succ (k : ℕ) : value (k + 1) = next (terms k) := rfl

private lemma bounded_list (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max a B, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_max_left _ _
      · exact (hB x hx).trans (le_max_right _ _)

private lemma two_old (k : ℕ) : 2 ∈ (terms k).tail := by
  induction k with
  | zero => decide
  | succ k ih =>
      change 2 ∈ terms k
      exact List.mem_of_mem_tail ih

private def Old (k m : ℕ) : Prop := ∃ x ∈ (terms k).tail, 1 < m.gcd x

private lemma even_old {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) (k : ℕ) : Old k m :=
  ⟨2, two_old k, gcd_gt_one (by decide : 1 < 2) he dvd_rfl hm⟩

private lemma step_spec (k : ℕ) (hk : 1 < value k) :
    0 < value (k + 1) ∧ value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ Old k (value (k + 1)) := by
  obtain ⟨B,hB⟩ := bounded_list (terms k)
  let m := 2 * value k * (B+1)
  have hl : B+1 ≤ m := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
  have hv : value k ∣ m := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  apply Nat.sInf_mem (s := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < x.gcd (value k) ∧ Old k x})
  exact ⟨m, by omega, fun hf => (by have := hB _ hf; omega),
    gcd_gt_one hk hv dvd_rfl (by omega), even_old (by omega) h2 k⟩

private lemma value_gt_one (k : ℕ) : 1 < value k := by
  induction k with
  | zero => rw [value_zero]; decide
  | succ k ih =>
      obtain ⟨hpos, _, hg, _⟩ := step_spec k ih
      exact hg.trans_le (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ _))

private lemma step (k : ℕ) :
    value (k + 1) ∉ terms k ∧
      1 < (value (k + 1)).gcd (value k) ∧ Old k (value (k + 1)) :=
  (step_spec k (value_gt_one k)).2

private lemma greedy {k m : ℕ} (hp : 0 < m) (hf : m ∉ terms k)
    (hg : 1 < m.gcd (value k)) (hb : Old k m) : value (k + 1) ≤ m := by
  rw [value_succ, next]
  exact Nat.sInf_le ⟨hp, hf, hg, hb⟩

private lemma mem_terms {k x : ℕ} :
    x ∈ terms k ↔ (x = 1 ∨ x = 2) ∨ ∃ i ≤ k, x = value i := by
  induction k with
  | zero => simp [terms, value_zero]; tauto
  | succ k ih =>
      change x ∈ value (k + 1) :: terms k ↔ _
      rw [List.mem_cons, ih]
      constructor
      · rintro (h | h | ⟨i, hi, h⟩)
        · exact Or.inr ⟨k + 1, le_rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, by omega, h⟩
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inr (Or.inl h)
        · obtain hlt | heq := lt_or_eq_of_le hi
          · exact Or.inr (Or.inr ⟨i, by omega, h⟩)
          · exact Or.inl (heq ▸ h)

private lemma terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

private lemma a_one : a 1 = 1 := rfl
private lemma a_two : a 2 = 2 := rfl

private lemma a_add_three (k : ℕ) : a (k + 3) = value k := by
  unfold a
  rw [List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
  have h : k + 3 + 3 - 1 - (k + 3 - 1) = 3 := by omega
  rw [h]
  cases k <;> rfl

private lemma index_cases {n : ℕ} (hn : 1 ≤ n) : n = 1 ∨ n = 2 ∨ ∃ k, n = k+3 := by
  by_cases h : n = 1
  · exact Or.inl h
  by_cases h' : n = 2
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr ⟨n-3, by omega⟩)

/-- If a prime first appears in `p*c`, the cofactor still shares an old prime
with each of the two witnesses used by the greedy definition. -/
private theorem strip_new_prime {p c x : ℕ} (hp : p.Prime) (fresh : ¬ p ∣ x)
    (shared : 1 < (p*c).gcd x) : ∃ q, q.Prime ∧ q ∣ c ∧ q ∣ x := by
  obtain ⟨q, hq, hm, hx⟩ := shared_prime shared
  rcases hq.dvd_mul.mp hm with h | h
  · have e : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).1 h
    exact False.elim (fresh (e ▸ hx))
  · exact ⟨q, hq, h, hx⟩

private theorem first_multiple_data (k p c : ℕ) (hp : p.Prime)
    (fresh : ∀ x ∈ terms k, ¬ p ∣ x) (he : value (k+1) = p*c) :
    1 < c ∧ (∀ m, 0 < m → m < p → m*c ∈ terms k) ∧
    ∃ s, s.Prime ∧ s ∣ c ∧ s ∣ value k ∧ ∃ z ∈ (terms k).tail, s ∣ z := by
  classical
  obtain ⟨_, ha, x, hx, hb⟩ := step k
  rw [he] at ha hb
  have hhead : value k ∈ terms k := mem_terms.2 (Or.inr ⟨k, le_rfl, rfl⟩)
  obtain ⟨q, hq, hqc, hqv⟩ := strip_new_prime hp (fresh _ hhead) ha
  obtain ⟨r, hr, hrc, hrx⟩ := strip_new_prime hp (fresh _ (List.mem_of_mem_tail hx)) hb
  have hc0 : 0 < c := by
    have h := value_gt_one (k+1)
    rw [he] at h
    by_contra hh
    have : c = 0 := by omega
    simp [this] at h
  have hc : 1 < c := hq.one_lt.trans_le (Nat.le_of_dvd hc0 hqc)
  have oldmul (m : ℕ) (hm : 0 < m) (hmp : m < p) : m*c ∈ terms k := by
    by_contra hn
    have hmc := Nat.mul_pos hm hc0
    have ha' := gcd_gt_one hq.one_lt (dvd_mul_of_dvd_right hqc m) hqv hmc
    have hb' : Old k (m*c) := ⟨x, hx, gcd_gt_one hr.one_lt (dvd_mul_of_dvd_right hrc m) hrx hmc⟩
    have hle := greedy hmc hn ha' hb'
    rw [he] at hle
    exact (not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_right hmp hc0)
  have hc_mem : c ∈ terms k := by simpa using oldmul 1 (by decide) hp.one_lt
  have locate (l : List ℕ) (h : c ∈ l) : c = l.headD 0 ∨ c ∈ l.tail := by
    cases l with
    | nil => simp at h
    | cons a l => exact List.mem_cons.mp h
  refine ⟨hc, oldmul, ?_⟩
  rcases locate (terms k) hc_mem with head | tail
  · have hrv : r ∣ value k := by change r ∣ (terms k).headD 0; rwa [← head]
    exact ⟨r,hr,hrc,hrv,x,hx,hrx⟩
  · exact ⟨q,hq,hqc,hqv,c,tail,hqc⟩

private theorem first_multiple_bound (k p c : ℕ) (hp : p.Prime)
    (fresh : ∀ x ∈ terms k, ¬ p ∣ x) (he : value (k+1) = p*c) : p ≤ k+3 := by
  classical
  obtain ⟨hc,oldmul,_⟩ := first_multiple_data k p c hp fresh he
  have hc0 : 0 < c := by omega
  let f (m : ℕ) := if m = 0 then 1 else m*c
  have hm : Set.MapsTo f (↑(Finset.range p)) (↑(terms k).toFinset) := by
    intro m hm
    have hmp := Finset.mem_range.mp hm
    apply List.mem_toFinset.mpr
    by_cases h : m = 0
    · simpa [f,h] using ((mem_terms (k := k)).2 (Or.inl (Or.inl rfl)) : 1 ∈ terms k)
    · simpa [f,h] using oldmul m (by omega) hmp
  have hi : Set.InjOn f (↑(Finset.range p)) := by
    intro b _ d _ heq
    by_cases hb0 : b=0 <;> by_cases hd0 : d=0
    · omega
    · have hd := Nat.le_mul_of_pos_left c (by omega : 0 < d)
      simp [f,hb0,hd0] at heq
      omega
    · have hb := Nat.le_mul_of_pos_left c (by omega : 0 < b)
      simp [f,hb0,hd0] at heq
      omega
    · simpa [f,hb0,hd0,mul_right_cancel_iff_of_pos hc0] using heq
  have count := (Finset.card_le_card_of_injOn f hm hi).trans (List.toFinset_card_le (l := terms k))
  simpa [terms_length] using count

private theorem prime_factor_in_prefix {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (k : ℕ) :
    ∀ x ∈ terms k, p ∣ x → p < k+3 := by
  induction k with
  | zero =>
    intro x hx hd
    change x ∈ [4,2,1] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h4 : p ∣ 2*2 := hd
      have h2 : p ∣ 2 := (hp.dvd_mul.mp h4).elim id id
      have := Nat.le_of_dvd (by decide : 0 < 2) h2
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 1) hd
      omega
  | succ k ih =>
    intro x hx hd
    change x ∈ value (k+1) :: terms k at hx
    rcases List.mem_cons.mp hx with he | hm
    · subst x
      by_cases earlier : ∃ y ∈ terms k, p ∣ y
      · obtain ⟨y, hy, hpy⟩ := earlier
        have := ih y hy hpy
        omega
      · obtain ⟨c,hc⟩ := hd
        have h := first_multiple_bound k p c hp (fun y hy hpy => earlier ⟨y,hy,hpy⟩) hc
        omega
    · have := ih x hm hd
      omega

/-- Every odd prime factor of a positive-indexed term is smaller than its index. -/
theorem odd_prime_factor_lt_index {p n : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hn : 0 < n) (hd : p ∣ a n) : p < n := by
  rcases index_cases hn with rfl | rfl | ⟨k,rfl⟩
  · rw [a_one] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  · rw [a_two] at hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  · rw [a_add_three] at hd
    exact prime_factor_in_prefix hp hodd k _ (mem_terms.2 (Or.inr ⟨k,le_rfl,rfl⟩)) hd

theorem odd_prime_not_fixed {p : ℕ} (hp : p.Prime) (hodd : 2 < p) : a p ≠ p := by
  intro he
  have hd : p ∣ a p := he.symm ▸ dvd_rfl
  exact (Nat.lt_irrefl _) (odd_prime_factor_lt_index hp hodd hp.pos hd)

private theorem preceding_primes (k : ℕ) (q : ℕ) (hq : q.Prime)
    (seen : ∃ x ∈ terms k, q ∣ x) (p : ℕ) (hp : p.Prime) (hlt : p < q) :
    ∃ x ∈ terms k, p ∣ x := by
  induction k with
  | zero =>
    have hq2 : 2 < q := lt_of_le_of_lt hp.two_le hlt
    obtain ⟨x,hx,hd⟩ := seen
    have h := prime_factor_in_prefix hq hq2 0 x hx hd
    omega
  | succ k ih =>
    by_cases before : ∃ x ∈ terms k, q ∣ x
    · obtain ⟨x,hx,hd⟩ := ih before
      exact ⟨x,List.mem_cons_of_mem _ hx,hd⟩
    · obtain ⟨x,hx,hd⟩ := seen
      change x ∈ value (k+1) :: terms k at hx
      rcases List.mem_cons.mp hx with e | hm
      · subst x
        obtain ⟨c,hc⟩ := hd
        obtain ⟨_,old,_⟩ := first_multiple_data k q c hq (fun z hz hqz => before ⟨z,hz,hqz⟩) hc
        exact ⟨p*c,List.mem_cons_of_mem _ (old p hp.pos hlt),dvd_mul_right p c⟩
      · exact False.elim (before ⟨x,hm,hd⟩)

/-- The first term containing a new prime `p` has exactly two distinct prime
factors. Its smaller prime factor was already shared by two preceding terms. -/
theorem first_prime_semiprime {k p : ℕ} (hp : p.Prime)
    (fresh : ∀ x ∈ terms k, ¬ p ∣ x) (hd : p ∣ next (terms k)) :
    ∃ q, q.Prime ∧ q < p ∧ next (terms k) = p*q ∧
      q ∣ (terms k).headD 0 ∧ (∃ z ∈ (terms k).tail, q ∣ z) ∧
      ∀ m, 0 < m → m < p → m*q ∈ terms k := by
  obtain ⟨c,he⟩ := hd
  obtain ⟨hc,old,q,hq,hqc,hqh,z,hz,hqz⟩ := first_multiple_data k p c hp fresh he
  have hpos := Nat.mul_pos hp.pos hq.pos
  have hqprod : q ∣ p*q := dvd_mul_left q p
  have nf : p*q ∉ terms k := fun hh => fresh _ hh (dvd_mul_right p q)
  have hle := greedy hpos nf (gcd_gt_one hq.one_lt hqprod hqh hpos)
    ⟨z,hz,gcd_gt_one hq.one_lt hqprod hqz hpos⟩
  change next (terms k) ≤ p*q at hle
  rw [he] at hle
  have ce : c = q := le_antisymm (Nat.le_of_mul_le_mul_left hle hp.pos) (Nat.le_of_dvd (by omega) hqc)
  subst c
  have smaller : q < p := by
    by_contra! hh
    rcases lt_or_eq_of_le hh with lt | eq
    · obtain ⟨x,hx,hpx⟩ := preceding_primes k q hq ⟨z,List.mem_of_mem_tail hz,hqz⟩ p hp lt
      exact fresh _ hx hpx
    · exact fresh _ (List.mem_of_mem_tail hz) (eq ▸ hqz)
  exact ⟨q,hq,smaller,he,hqh,⟨z,hz,hqz⟩,old⟩

/-- Selecting the prime itself requires two earlier multiples. -/
theorem odd_prime_value_delay {n p : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hn : 0 < n) (he : a n = p) : p+2 < n := by
  have hd : p ∣ a n := he.symm ▸ dvd_rfl
  have below := odd_prime_factor_lt_index hp hodd hn hd
  obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
  have hv : value (k+1) = p := (a_add_three (k+1)).symm.trans he
  obtain ⟨_,_,x,hx,hshare⟩ := step k
  rw [hv] at hshare
  obtain ⟨r,hr,hrp,hrx⟩ := shared_prime hshare
  have e := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
  have hpx : p ∣ x := e ▸ hrx
  cases k with
  | zero =>
    have b := prime_factor_in_prefix hp hodd 0 x (List.mem_of_mem_tail hx) hpx
    omega
  | succ k =>
    have b := prime_factor_in_prefix hp hodd k x hx hpx
    omega

private def eligible (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m) && decide (1 < m.gcd (l.headD 0)) && decide (m ∉ l) &&
    l.tail.any (fun x => decide (1 < m.gcd x))

private theorem eligible_spec (l : List ℕ) (m : ℕ) : eligible l m = true ↔
    0 < m ∧ m ∉ l ∧ 1 < m.gcd (l.headD 0) ∧ ∃ x ∈ l.tail, 1 < m.gcd x := by
  simp [eligible, and_assoc, and_left_comm, and_comm]

private theorem next_checked (l : List ℕ) (m : ℕ) (ha : eligible l m = true)
    (hb : (List.range m).all (fun j => !(eligible l j)) = true) : next l = m := by
  let s : Set ℕ := {j | 0 < j ∧ j ∉ l ∧ 1 < j.gcd (l.headD 0) ∧ ∃ x ∈ l.tail, 1 < j.gcd x}
  have hm : m ∈ s := (eligible_spec l m).1 ha
  change sInf s = m
  apply Nat.le_antisymm (Nat.sInf_le hm)
  by_contra! hl
  have ht := (eligible_spec l (sInf s)).2 (Nat.sInf_mem ⟨m,hm⟩)
  have hf := List.all_eq_true.mp hb (sInf s) (List.mem_range.mpr hl)
  simp [ht] at hf

private def checkTable (k : ℕ) (l : List ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => (eligible l x && (List.range x).all (fun j => !(eligible l j))) &&
      decide (x = k+4 ↔ k+4 = 9) && checkTable (k+1) (x::l) xs

private theorem checked_interval (xs : List ℕ) (k : ℕ) (h : checkTable k (terms k) xs = true) :
    ∀ n, k+4 ≤ n → n < k+4+xs.length → (a n = n ↔ n=9) := by
  induction xs generalizing k with
  | nil =>
    intro n hn hlo
    simp only [List.length_nil, Nat.add_zero] at hlo
    omega
  | cons x xs ih =>
    simp only [checkTable,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨helig,hmin⟩,hfix⟩,htail⟩ := h
    have he := next_checked _ _ helig hmin
    have hstep : terms (k+1) = x :: terms k := by rw [terms,he]
    rw [← hstep] at htail
    intro n hlo hhi
    simp only [List.length_cons] at hhi
    rcases eq_or_lt_of_le hlo with e | larger
    · subst n
      have hval : a (k+4) = x := (a_add_three (k+1)).trans ((value_succ k).trans he)
      simpa only [hval] using hfix
    · exact ih (k+1) htail n (by omega) (by omega)

private def sample : List ℕ := [6, 8, 10, 12, 3, 9, 15, 5, 20, 14, 16, 18, 21, 7, 28, 22, 24, 26, 30, 25, 35, 40, 32, 34, 36, 27, 33, 11, 44, 38, 42, 39, 13, 52, 46, 48, 45, 50, 54, 51, 17, 68, 56, 49, 63, 57, 19, 76, 58, 60, 55, 65, 70, 62, 64, 66, 69, 23, 92, 72, 74, 78, 75, 80, 82, 84, 77, 88, 86, 90, 81, 87, 29, 116, 94, 96, 93, 31, 124, 98, 91, 104, 100, 85, 95, 105, 99, 102, 106, 108, 110, 112, 114, 111, 37, 148, 118, 120, 115, 125, 130, 117, 123, 41, 164, 122, 126, 119, 133, 140, 128, 132, 121, 143, 154, 134, 136, 138, 129, 43, 172, 142, 144, 135, 141]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem checked_sample : checkTable 0 (terms 0) sample = true := by decide

set_option maxRecDepth 32768 in
theorem early_fixed {n : ℕ} (hn : 0 < n) (hsmall : n ≤ 128) :
    a n = n ↔ n=1 ∨ n=2 ∨ n=9 := by
  by_cases h : n < 4
  · interval_cases n <;> simp_all [a_one, a_two, show a 3 = 4 from rfl]
  · have hlen : sample.length = 125 := by decide
    have hh := checked_interval sample 0 checked_sample n (by omega) (by omega)
    omega

end ShannonPrimeIndex

namespace OMA.R_oeis_a384275_R1_H2_R1
open OMA.S_oeis_a384275

/-- Composite indices whose prime divisors have all appeared before the step. -/
def H1 : Prop := ∀ n : ℕ, 128 < n → ¬ n.Prime →
  (∀ p, p.Prime → p ∣ n → ∃ x ∈ terms (n-4), p ∣ x) → a n ≠ n

/-- First occurrences only need the semiprime case. The smaller prime already
divides the head and an older term, and its first p-1 multiples have appeared. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → q.Prime → q < p → 128 < p*q →
  (∀ x ∈ terms (p*q-4), ¬ p ∣ x) → q ∣ (terms (p*q-4)).headD 0 →
  (∃ z ∈ (terms (p*q-4)).tail, q ∣ z) →
  (∀ m, 0 < m → m < p → m*q ∈ terms (p*q-4)) → a (p*q) ≠ p*q

theorem main : H1 → H2 → OMA.R_oeis_a384275_R1.H2 := by
  classical
  intro old newPrime
  ext n
  change (1 ≤ n ∧ a n = n) ↔ n ∈ ({1,2,9} : Set ℕ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases small : n ≤ 128
  · by_cases hn : 0 < n
    · have hh := ShannonPrimeIndex.early_fixed hn small
      omega
    · omega
  have far : 128 < n := by omega
  have neq : a n ≠ n := by
    by_cases hprime : n.Prime
    · exact ShannonPrimeIndex.odd_prime_not_fixed hprime (by omega)
    by_cases seen : ∀ p, p.Prime → p ∣ n → ∃ x ∈ terms (n-4), p ∣ x
    · exact old n far hprime seen
    · push Not at seen
      obtain ⟨p,hp,hpn,fresh⟩ := seen
      intro fixed
      have bridge := ShannonPrimeIndex.a_add_three (n-4+1)
      change a (n-4+1+3) = next (terms (n-4)) at bridge
      rw [show n-4+1+3 = n by omega, fixed] at bridge
      obtain ⟨q,hq,lt,e,head,tail,smaller⟩ := ShannonPrimeIndex.first_prime_semiprime hp fresh (bridge ▸ hpn)
      have en : n=p*q := bridge.trans e
      subst n
      exact newPrime p q hp hq lt far fresh head tail smaller fixed
  omega

end OMA.R_oeis_a384275_R1_H2_R1
