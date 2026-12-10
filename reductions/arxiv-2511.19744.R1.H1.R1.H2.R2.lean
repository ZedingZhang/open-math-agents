import OMAReductions.R_arxiv_2511_19744_R1_H1_R1
import Mathlib

/-!
# Two deterministic prime searches for the residual case of the Toda-prime conjecture

Start at 55, skipping the prime 3, or start at 165, skipping one specified prime.
At each stage adjoin the least fresh odd prime p different from the skipped prime
such that p-1 divides four times the current product. If no such prime exists,
the product stays fixed. The two hypotheses say that these searches never stop.
Every individual stage is a finite calculation.

The equivalence below uses the first-generation candidates of the merged parent
reduction by @dogaozden. The nondivisibility lemma is from the merged reduction
arxiv-2511.19744.R2 by @SulkBash, and the sufficient criterion and the prime 3
come from arxiv-2511.19744.R1. See McKean, https://arxiv.org/abs/2511.19744.
-/

namespace OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R2

open OMA.S_arxiv_2511_19744 Function
open OMA.R_arxiv_2511_19744_R1 (isTodaPrime_of toda3)

/-- Every step on the orbit from 55 that omits 3 adjoins a new prime. -/
def H1 : Prop :=
  let step (skip n : ℕ) :=
    let pool := ((4*n).divisors.image (·+1)).filter
      (fun p : ℕ => p.Prime ∧ Odd p ∧ p ≠ skip ∧ ¬ p ∣ n)
    if h : pool.Nonempty then n * pool.min' h else n
  ∀ k : ℕ, let n := (step 3)^[k] 55; n < step 3 n

/-- From 165 the search continues after any one prime is excluded. -/
def H2 : Prop :=
  let step (skip n : ℕ) :=
    let pool := ((4*n).divisors.image (·+1)).filter
      (fun p : ℕ => p.Prime ∧ Odd p ∧ p ≠ skip ∧ ¬ p ∣ n)
    if h : pool.Nonempty then n * pool.min' h else n
  ∀ skip : ℕ, skip.Prime → ∀ k : ℕ,
    let n := (step skip)^[k] 165; n < step skip n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2511.19744.R2.lean
-- not_dvd_of_isTodaPrime, by @SulkBash (via LTS Wiki).
theorem toda_fresh {n p : ℕ} (h : IsTodaPrime n p) : ¬ p ∣ n := by
  obtain ⟨hp, -, hd, hc⟩ := h
  intro hpn
  have h4 : p ∣ 4 * n / (p - 1) * (p - 1) := by
    rw [Nat.div_mul_cancel hd]
    exact Dvd.dvd.mul_left hpn 4
  have h2 := hp.two_le
  rcases (Nat.Prime.dvd_mul hp).1 h4 with h | h
  · exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h)
  · have := Nat.le_of_dvd (by omega) h
    omega

private theorem step_spec (skip n : ℕ) (hn : 0 < n) :
    let pool := ((4*n).divisors.image (·+1)).filter
      (fun p : ℕ => p.Prime ∧ Odd p ∧ p ≠ skip ∧ ¬ p ∣ n)
    let x := if h : pool.Nonempty then n * pool.min' h else n
    (x = n ∧ ∀ p, IsTodaPrime n p → p = skip) ∨
      ∃ p, IsTodaPrime n p ∧ p ≠ skip ∧ x = n*p := by
  let pool := ((4*n).divisors.image (·+1)).filter
    (fun p : ℕ => p.Prime ∧ Odd p ∧ p ≠ skip ∧ ¬ p ∣ n)
  have member (p : ℕ) : p ∈ pool ↔ IsTodaPrime n p ∧ p ≠ skip := by
    constructor
    · intro h
      obtain ⟨hm,hp,ho,he,hd⟩ := Finset.mem_filter.mp h
      obtain ⟨d,hdv,rfl⟩ := Finset.mem_image.mp hm
      exact ⟨isTodaPrime_of hp ho (by simpa using Nat.dvd_of_mem_divisors hdv) hd,he⟩
    · rintro ⟨hp,he⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p-1,?_,?_⟩, hp.1,hp.2.1,he,toda_fresh hp⟩
      · exact Nat.mem_divisors.mpr ⟨hp.2.2.1,by positivity⟩
      · have := hp.1.two_le
        omega
  change (let x := if h : pool.Nonempty then n * pool.min' h else n
          (x=n ∧ ∀ p, IsTodaPrime n p → p=skip) ∨
            ∃ p, IsTodaPrime n p ∧ p≠skip ∧ x=n*p)
  by_cases h : pool.Nonempty
  · simp only [dif_pos h]
    obtain ⟨hp,he⟩ := (member _).mp (Finset.min'_mem pool h)
    exact Or.inr ⟨pool.min' h,hp,he,rfl⟩
  · simp only [dif_neg h]
    left
    refine ⟨by trivial,?_⟩
    intro p hp
    by_contra he
    exact h ⟨p,(member p).mpr ⟨hp,he⟩⟩

/-- If at most the skipped prime can witness n, every term of a search seeded
at a divisor of n must remain a divisor of n. Strict growth contradicts this. -/
private theorem orbit_contradiction {step : ℕ → ℕ} {skip seed n : ℕ}
    (spec : ∀ x : ℕ, 0 < x → (step x = x ∧ ∀ p, IsTodaPrime x p → p=skip) ∨
      ∃ p, IsTodaPrime x p ∧ p ≠ skip ∧ step x=x*p)
    (hn : 0<n) (hs : seed ∣ n) (only : ∀ p, IsTodaPrime n p → p=skip)
    (growth : ∀ k : ℕ, let x := step^[k] seed; x < step x) : False := by
  have divides (k : ℕ) : step^[k] seed ∣ n := by
    induction k with
    | zero => exact hs
    | succ k ih =>
      let x := step^[k] seed
      have hx : x ∣ n := ih
      have xpos : 0 < x := Nat.pos_of_dvd_of_pos hx hn
      rw [iterate_succ_apply']
      rcases spec x xpos with ⟨fixed,_⟩ | ⟨p,hp,he,mul⟩
      · exact fixed ▸ hx
      · change step x ∣ n
        rw [mul]
        have d : p ∣ n := by
          by_contra hpn
          exact he (only p (isTodaPrime_of hp.1 hp.2.1
            (hp.2.2.1.trans (Nat.mul_dvd_mul_left 4 hx)) hpn))
        exact ((hp.1.coprime_iff_not_dvd.mpr (toda_fresh hp)).symm).mul_dvd_of_dvd_of_dvd hx d
  have lower (k : ℕ) : k ≤ step^[k] seed := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [iterate_succ_apply']
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (growth k))
  exact (Nat.not_succ_le_self n) ((lower (n+1)).trans (Nat.le_of_dvd hn (divides (n+1))))

private theorem force {n skip p : ℕ} (only : ∀ q, IsTodaPrime n q → q=skip)
    (hp : p.Prime) (ho : Odd p) (hd : p-1 ∣ 4*n) (he : p≠skip) : p ∣ n := by
  by_contra h
  exact he (only p (isTodaPrime_of hp ho hd h))

private theorem excludes_two {n skip : ℕ} (only : ∀ p, IsTodaPrime n p → p=skip)
    (two : ∃ p q, p≠q ∧ IsTodaPrime n p ∧ IsTodaPrime n q) : False := by
  obtain ⟨p,q,ne,hp,hq⟩ := two
  exact ne ((only p hp).trans (only q hq).symm)

theorem no_fixed_55 (original : OMA.R_arxiv_2511_19744_R1_H1_R1.H2)
    {n : ℕ} (hn : 0<n) (base : 55∣n) (n3 : ¬3∣n) (only : ∀ p, IsTodaPrime n p → p=3) : False := by
  have hd : 23∣n := force only (by decide) (by decide)
    ((by decide : 23-1∣4*55).trans (Nat.mul_dvd_mul_left 4 base)) (by decide)
  have both : 1265∣n := (by decide : Nat.Coprime 55 23).mul_dvd_of_dvd_of_dvd base hd
  have rest : ∀ p ∈ ({47,461,1013,2531} : Finset ℕ), p∣n := by
    intro p h
    have facts : ∀ p ∈ ({47,461,1013,2531} : Finset ℕ),
        p.Prime ∧ Odd p ∧ p-1∣4*1265 ∧ p≠3 := by decide +kernel
    obtain ⟨hp,ho,hp',he⟩ := facts p h
    exact force only hp ho (hp'.trans (Nat.mul_dvd_mul_left 4 both)) he
  exact excludes_two only (original n hn base (Or.inl ⟨n3,hd,rest⟩))

theorem no_fixed_165 (original : OMA.R_arxiv_2511_19744_R1_H1_R1.H2)
    {n skip : ℕ} (hn : 0<n) (base : 165∣n) (only : ∀ p, IsTodaPrime n p → p=skip) : False := by
  let candidates : Finset ℕ := {7,13,23,31,61,67,331,661}
  have facts : ∀ p ∈ candidates, p.Prime ∧ Odd p ∧ p-1∣4*165 := by decide +kernel
  have sub : candidates.filter (fun p => ¬p∣n) ⊆ {skip} := by
    intro p hm
    obtain ⟨hp,miss⟩ := Finset.mem_filter.mp hm
    obtain ⟨prime,odd,d⟩ := facts p hp
    by_contra h
    exact miss (force only prime odd (d.trans (Nat.mul_dvd_mul_left 4 base)) (by simpa using h))
  have card : (candidates.filter (fun p => ¬p∣n)).card ≤ 1 := by
    simpa using Finset.card_le_card sub
  exact excludes_two only (original n hn ((by decide : 55∣165).trans base)
    (Or.inr ⟨(by decide : 3∣165).trans base,card⟩))

private theorem increasing_orbit {step : ℕ → ℕ} {seed : ℕ} {P : ℕ → Prop}
    (start : P seed) (advance : ∀ x, P x → P (step x) ∧ x < step x) (k : ℕ) :
    P (step^[k] seed) ∧ step^[k] seed < step (step^[k] seed) := by
  have all (j : ℕ) : P (step^[j] seed) := by
    induction j with
    | zero => exact start
    | succ j ih =>
      rw [iterate_succ_apply']
      exact (advance _ ih).1
  exact ⟨all k,(advance _ (all k)).2⟩

/-- Both search conditions are necessary as well as sufficient. -/
theorem orbit_equivalence : (H1 ∧ H2) ↔ OMA.R_arxiv_2511_19744_R1_H1_R1.H2 := by
  let step (skip n : ℕ) :=
    let pool := ((4*n).divisors.image (·+1)).filter
      (fun p : ℕ => p.Prime ∧ Odd p ∧ p ≠ skip ∧ ¬ p ∣ n)
    if h : pool.Nonempty then n * pool.min' h else n
  have spec (skip n : ℕ) (hn : 0<n) :
      (step skip n=n ∧ ∀ p, IsTodaPrime n p → p=skip) ∨
      ∃ p, IsTodaPrime n p ∧ p≠skip ∧ step skip n=n*p := step_spec skip n hn
  constructor
  · rintro ⟨h1,h2⟩ n hn base cases
    by_contra neg
    rcases cases with ⟨n3,_⟩ | ⟨d3,_⟩
    · have only (p : ℕ) (hp : IsTodaPrime n p) : p=3 := by
        by_contra ne
        exact neg ⟨p,3,ne,hp,toda3 n3⟩
      exact orbit_contradiction (spec 3) hn base only h1
    · have single : ∃ skip : ℕ, skip.Prime ∧ ∀ p, IsTodaPrime n p → p=skip := by
        by_cases any : ∃ p, IsTodaPrime n p
        · obtain ⟨e,he⟩ := any
          exact ⟨e,he.1,fun p hp => by by_contra ne; exact neg ⟨p,e,ne,hp,he⟩⟩
        · exact ⟨2,by decide,fun p hp => False.elim (any ⟨p,hp⟩)⟩
      obtain ⟨e,he,only⟩ := single
      have d165 : 165∣n := (by decide : Nat.Coprime 3 55).mul_dvd_of_dvd_of_dvd d3 base
      exact orbit_contradiction (spec e) hn d165 only (h2 e he)
  · intro original
    constructor
    · intro k
      apply (increasing_orbit (step := step 3) (seed := 55)
        (P := fun x => 0<x ∧ 55∣x ∧ ¬3∣x) (by decide) ?_ k).2
      intro x hx
      rcases spec 3 x hx.1 with ⟨_,only⟩ | ⟨p,hp,ne,h⟩
      · exact (no_fixed_55 original hx.1 hx.2.1 hx.2.2 only).elim
      · rw [h]
        have nc : ¬3∣p := fun d => ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp d).symm
        exact ⟨⟨Nat.mul_pos hx.1 hp.1.pos, hx.2.1.trans (dvd_mul_right _ _),
          fun d => ((Nat.prime_three.dvd_mul.mp d).elim hx.2.2 nc)⟩,
          by simpa using Nat.mul_lt_mul_of_pos_left hp.1.one_lt hx.1⟩
    · intro e _ k
      apply (increasing_orbit (step := step e) (seed := 165)
        (P := fun x => 0<x ∧ 165∣x) (by decide) ?_ k).2
      intro x hx
      rcases spec e x hx.1 with ⟨_,only⟩ | ⟨p,hp,_,h⟩
      · exact (no_fixed_165 original hx.1 hx.2 only).elim
      · rw [h]
        exact ⟨⟨Nat.mul_pos hx.1 hp.1.pos,hx.2.trans (dvd_mul_right _ _)⟩,
          by simpa using Nat.mul_lt_mul_of_pos_left hp.1.one_lt hx.1⟩

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H1_R1.H2 :=
  fun h1 h2 => orbit_equivalence.mp ⟨h1,h2⟩

end OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R2

