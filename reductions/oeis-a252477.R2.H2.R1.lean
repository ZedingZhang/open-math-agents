import OMAReductions.R_oeis_a252477_R2

-- Reduction oeis-a252477.R2.H2.R1 of step oeis-a252477.R2.H2
-- Credit: @ZedingZhang

/-!
Work backwards from a prime q in the upper half of the square interval.
The left endpoint q-2m is allowed, q itself is excluded. If q is the
first prime between the squares, every prime in this window is below m².

We prove an exact decomposition for any interval (p,u] with p positive
and u below (m+1)². A composite n smaller than the cube of its least
prime factor is the product of a unique pair of primes a ≤ b < a².
Here a ≤ m, including a=b=m when m is prime. The two estimates below
are sufficient conditions. Neither is needed in the small cases.
-/

namespace OMA.R_oeis_a252477_R2_H2_R1

open Finset

/-- Lower estimate for the survivors in the half-open interval. -/
def H1 : Prop :=
  ∀ m q : ℕ, 16 ≤ m → m * (m + 1) < q → q < (m + 1) ^ 2 → q.Prime →
    3 * m < 2 * Nat.log 2 m *
      ((Ico (q - 2 * m) q).filter (fun n => n < n.minFac ^ 3)).card

/-- Upper estimate via prime counts in short quotient intervals. -/
def H2 : Prop :=
  ∀ m q : ℕ, 16 ≤ m → m * (m + 1) < q → q < (m + 1) ^ 2 → q.Prime →
    2 * Nat.log 2 m *
      (∑ a ∈ (Icc 2 m).filter Nat.Prime,
        ((Ioc (max (a - 1) ((q - 2 * m - 1) / a))
          (min (a ^ 2 - 1) ((q - 1) / a))).filter Nat.Prime).card) ≤ 3 * m

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/Lemoine.lemoine_conjecture.R1.H2.R2.lean#L34-L50 (via LTS Wiki)
lemma cofactor_prime {q : ℕ} (hq : 2 ≤ q) (hc : ¬ q.Prime)
    (ht : q < q.minFac ^ 3) : (q / q.minFac).Prime := by
  have hd := Nat.minFac_prime (n := q) (by omega)
  have hr := Nat.minFac_le_div (by omega : 0 < q) hc
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have htwo := hd.two_le
  by_contra h
  have hs := Nat.minFac_sq_le_self (by omega : 0 < q / q.minFac) h
  have hp := Nat.minFac_prime (n := q / q.minFac) (by omega)
  have hdiv : q / q.minFac ∣ q := ⟨q.minFac, (Nat.div_mul_cancel (Nat.minFac_dvd q)).symm⟩
  have hle := Nat.minFac_le_of_dvd hp.two_le (dvd_trans (Nat.minFac_dvd _) hdiv)
  apply (not_le_of_gt ht)
  calc
    q.minFac ^ 3 = q.minFac * q.minFac ^ 2 := pow_succ' _ 2
    _ ≤ q.minFac * (q / q.minFac) :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hle 2).trans hs)
    _ = q := he

lemma quotient_mem {a b p u : ℕ} (ha : a.Prime) :
    b ∈ (Ioc (max (a - 1) (p / a)) (min (a ^ 2 - 1) (u / a))).filter Nat.Prime ↔
    b.Prime ∧ a ≤ b ∧ b < a ^ 2 ∧ p < a * b ∧ a * b ≤ u := by
  have h2 := ha.two_le
  have hsq : 1 ≤ a ^ 2 := by nlinarith
  rw [mem_filter, mem_Ioc, max_lt_iff, le_min_iff, Nat.div_lt_iff_lt_mul ha.pos,
    Nat.le_div_iff_mul_le ha.pos, Nat.mul_comm b a]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,h₃,h₄⟩,hb⟩
    exact ⟨hb, by omega, by omega, h₂, h₄⟩
  · rintro ⟨hb, h₁, h₂, h₃, h₄⟩
    exact ⟨⟨⟨by omega,h₃⟩,by omega,h₄⟩,hb⟩

lemma smaller_factor {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    (a * b).minFac = a := by
  have h1 : a * b ≠ 1 := by nlinarith [ha.two_le, hb.two_le]
  have hf := Nat.minFac_prime h1
  apply le_antisymm (Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b))
  rcases hf.dvd_mul.mp (Nat.minFac_dvd (a * b)) with hd | hd
  · exact ((Nat.prime_dvd_prime_iff_eq hf ha).mp hd).symm.le
  · exact hab.trans ((Nat.prime_dvd_prime_iff_eq hf hb).mp hd).symm.le

/-- Count the composite survivors exactly, including the possible diagonal. -/
lemma count_pairs {m p u : ℕ} (hl : 1 ≤ p) (hu : u < (m + 1) ^ 2) :
    (((Ioc p u).filter (fun n => n < n.minFac ^ 3)).filter
      (fun n => ¬ n.Prime)).card =
    ∑ a ∈ (Icc 2 m).filter Nat.Prime,
      ((Ioc (max (a - 1) (p / a))
        (min (a ^ 2 - 1) (u / a))).filter Nat.Prime).card := by
  let A := (Icc 2 m).filter Nat.Prime
  let B (a : ℕ) := (Ioc (max (a - 1) (p / a))
    (min (a ^ 2 - 1) (u / a))).filter Nat.Prime
  let S := ((Ioc p u).filter (fun n => n < n.minFac ^ 3)).filter
    (fun n => ¬ n.Prime)
  change S.card = ∑ a ∈ A, (B a).card
  rw [← card_sigma (σ := fun _ : ℕ => ℕ) A B]
  refine card_bij (fun n _ => ⟨n.minFac, n / n.minFac⟩) ?_ ?_ ?_
  · intro n hn
    simp only [S, mem_filter, mem_Ioc] at hn
    obtain ⟨⟨⟨hpn, hnu⟩, hr⟩, hc⟩ := hn
    have hn2 : 2 ≤ n := by omega
    have ha := Nat.minFac_prime (n := n) (by omega)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hc
    have ha' : n.minFac ≤ m := by
      by_contra! h
      nlinarith [Nat.pow_le_pow_left (show m + 1 ≤ n.minFac by omega) 2]
    have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
    have hcut : n / n.minFac < n.minFac ^ 2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := n.minFac)
      rw [he, ← pow_succ']
      exact hr
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.two_le, ha'⟩, ha⟩, ?_⟩
    exact (quotient_mem ha).mpr ⟨cofactor_prime hn2 hc hr,
      Nat.minFac_le_div (by omega) hc, hcut, by rwa [he], by rwa [he]⟩
  · intro n hn k hk e
    have h := congrArg (fun v : (Σ _ : ℕ, ℕ) => v.1 * v.2) e
    change n.minFac * (n / n.minFac) = k.minFac * (k / k.minFac) at h
    rwa [Nat.mul_div_cancel' (Nat.minFac_dvd n), Nat.mul_div_cancel' (Nat.minFac_dvd k)] at h
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha, hb⟩ := mem_sigma.mp hab
    have hap : a.Prime := (mem_filter.mp ha).2
    obtain ⟨hbp,hle,hlt,hlo,hhi⟩ :=
      (quotient_mem (b := b) (p := p) (u := u) hap).mp hb
    have hf := smaller_factor hap hbp hle
    have hr : a * b < (a * b).minFac ^ 3 := by
      rw [hf, pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hlt hap.pos
    refine ⟨a * b, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩,hr⟩,
      Nat.not_prime_mul hap.ne_one hbp.ne_one⟩, ?_⟩
    change (⟨(a * b).minFac, (a * b) / (a * b).minFac⟩ : Σ _ : ℕ, ℕ) = ⟨a, b⟩
    rw [hf, Nat.mul_div_cancel_left _ hap.pos]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6644cad7d149f75998ead5c85fbf1447d2ddba1/reductions/Oppermann.oppermann_conjecture.parts.i.R1.H2.R2.lean#L171-L193 (via LTS Wiki)
-- Adapted to moving cube cutoffs and a window crossing a square.
lemma sieve_identity {m p u : ℕ} (hl : 1 ≤ p) (hu : u < (m + 1) ^ 2) :
    ((Ioc p u).filter (fun n => n < n.minFac ^ 3)).card =
    ((Ioc p u).filter Nat.Prime).card +
    ∑ a ∈ (Icc 2 m).filter Nat.Prime,
      ((Ioc (max (a - 1) (p / a))
        (min (a ^ 2 - 1) (u / a))).filter Nat.Prime).card := by
  let W := Ioc p u
  let S := W.filter (fun n => n < n.minFac ^ 3)
  have keep : S.filter Nat.Prime = W.filter Nat.Prime := by
    ext n
    simp only [S, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hw, hn⟩
      refine ⟨⟨hw, ?_⟩, hn⟩
      rw [hn.minFac_eq]
      simpa using (pow_lt_pow_right₀ hn.one_lt (by decide : 1 < (3 : ℕ)))
  rw [← count_pairs hl hu]
  have total := card_filter_add_card_filter_not (s := S) Nat.Prime
  rw [keep] at total
  exact total.symm

lemma lower_half (m : ℕ) (hm : 2 ≤ m) (hs : m < 16) :
    ∃ t : ℕ, m ^ 2 < t ∧ t < m * (m + 1) ∧ t.Prime := by
  interval_cases m
  · exact ⟨5, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by norm_num⟩
  · exact ⟨53, by decide, by decide, by norm_num⟩
  · exact ⟨67, by decide, by decide, by norm_num⟩
  · exact ⟨83, by decide, by decide, by norm_num⟩
  · exact ⟨101, by decide, by decide, by norm_num⟩
  · exact ⟨127, by decide, by decide, by norm_num⟩
  · exact ⟨149, by decide, by decide, by norm_num⟩
  · exact ⟨173, by decide, by decide, by norm_num⟩
  · exact ⟨197, by decide, by decide, by norm_num⟩
  · exact ⟨227, by decide, by decide, by norm_num⟩

lemma left_window (low : H1) (high : H2) {m q : ℕ} (hm : 16 ≤ m)
    (hl : m * (m + 1) < q) (hu : q < (m + 1) ^ 2) (hq : q.Prime) :
    ∃ p : ℕ, p.Prime ∧ q - 2 * m ≤ p ∧ p < q := by
  have hq' : 2 * m + 2 ≤ q := by nlinarith
  have w : Ico (q - 2 * m) q = Ioc (q - 2 * m - 1) (q - 1) := by
    ext n
    rw [mem_Ico, mem_Ioc]
    omega
  have h := low m q hm hl hu hq
  have eq := sieve_identity (show 1 ≤ q - 2 * m - 1 by omega)
    (show q - 1 < (m + 1) ^ 2 by omega)
  rw [← w] at eq
  rw [eq] at h
  have pos : 0 < ((Ico (q - 2 * m) q).filter Nat.Prime).card := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, zero_add] at h
    exact (not_lt_of_ge (high m q hm hl hu hq)) h
  obtain ⟨p,hp⟩ := card_pos.mp pos
  exact ⟨p, (mem_filter.mp hp).2, mem_Ico.mp (mem_filter.mp hp).1⟩

theorem main : H1 → H2 → OMA.R_oeis_a252477_R2.H2 := by
  intro low high m q hm hl hu hq first
  by_cases hs : m < 16
  · obtain ⟨t,ht,ht',htp⟩ := lower_half m hm hs
    exact (first t ht (ht'.trans hl) htp).elim
  obtain ⟨p,hp,hlo,hpq⟩ := left_window low high (by omega) hl hu hq
  refine ⟨p,hp,?_,by omega⟩
  rcases lt_trichotomy p (m ^ 2) with h | h | h
  · exact h
  · exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (x := m) (h ▸ hp)).elim
  · exact (first p h hpq hp).elim

end OMA.R_oeis_a252477_R2_H2_R1
