import OMAReductions.R_oeis_a384336_R1
import Mathlib

/-!
# A finite divisibility cover and semiprime successor windows for A384336

Each recurrent value whose proper divisors are transient produces every
sufficiently large integer. Distinct such values give distinct predecessor
indices. In a counterexample at fixed multiplicity r there are at most r of
them, and every recurrent positive value is divisible by one of them (H1).
At r=2 they are exactly 3 and 4. For a prime q of final multiplicity s and
a large twice-only prime p, the first two qp visits produce distinct multiples
of three or four within [s+3,s+6], excluding s=7,8 modulo 12 (H2).
The remaining questions isolate escape from the two-element cover, and
escape from finite covers once five recurs. Their necessity is also proved.

The established prime, four, and ranked-visit formulas are due to @thehalvo:
https://github.com/lefttosolve2/open-math-agents/blob/2c33a7a5e642cc57b3dd345e448871da222ab182/reductions/oeis-a384336.R1.lean
The independent pending work on existence of a recurrent integer is
https://github.com/lefttosolve2/open-math-agents/pull/195846 .
-/
-- Credit: @ZedingZhang
namespace OMA.R_oeis_a384336_R1_H2_R1
open Finset OMA.S_oeis_a384336

/-- Counting different predecessors bounds the minimal recurrent divisors. -/
def H1 : Prop := ∀r:ℕ,2 ≤ r → {p:ℕ | p.Prime ∧ 2<p ∧ (∃n,r ≤ ((List.range n).map a).count p) ∧ ∀n,((List.range n).map a).count p ≤ r}.Infinite →
    ∃s:Finset ℕ,s.card ≤ r ∧ 3∈s ∧ 4∈s ∧ (3 ≤ r → 5∈s) ∧
    (∀v∈s,(0<v ∧ {i:ℕ | a i=v}.Infinite ∧ ∀ d:ℕ,d∣v → d<v → ¬{i:ℕ | a i=d}.Infinite)) ∧ (∀x:ℕ,0<x → {i:ℕ | a i=x}.Infinite → ∃v∈s,v∣x)

/-- Two large-prime semiprime visits force recurrent six and eight and
exclude two congruence classes for stabilized prime multiplicities. -/
def H2 : Prop := {p:ℕ | p.Prime ∧ 2<p ∧ (∃n,2 ≤ ((List.range n).map a).count p) ∧ ∀n,((List.range n).map a).count p ≤ 2}.Infinite → {i:ℕ | a i=3}.Infinite → {i:ℕ | a i=4}.Infinite → (∀x:ℕ,0<x → {i:ℕ | a i=x}.Infinite → 3∣x ∨ 4∣x) →
    {i:ℕ | a i=6}.Infinite ∧ {i:ℕ | a i=8}.Infinite ∧ ∀q s:ℕ,q.Prime → (∃k:ℕ,∀i ≥ k,((List.range i).map a).count q=s) → s%12≠7 ∧ s%12≠8

/-- Escape the two-element cover, or exhibit an incompatible multiplicity. -/
def H3 : Prop := {i:ℕ | a i=3}.Infinite → {i:ℕ | a i=4}.Infinite → {i:ℕ | a i=6}.Infinite → {i:ℕ | a i=8}.Infinite →
    (∃x:ℕ,0<x ∧ {i:ℕ | a i=x}.Infinite ∧ ¬3∣x ∧ ¬4∣x) ∨
    ∃q s:ℕ,q.Prime ∧ (∃k:ℕ,∀i ≥ k,((List.range i).map a).count q=s) ∧ (s%12=7 ∨ s%12=8)

/-- Once five recurs, escape each finite collection of minimal recurrent
divisors containing 3,4,5 by a recurrent positive integer. -/
def H4 : Prop := {i:ℕ | a i=3}.Infinite → {i:ℕ | a i=4}.Infinite → {i:ℕ | a i=5}.Infinite → ∀s:Finset ℕ,3∈s → 4∈s → 5∈s →
    (∀v∈s,(0<v ∧ {i:ℕ | a i=v}.Infinite ∧ ∀ d:ℕ,d∣v → d<v → ¬{i:ℕ | a i=d}.Infinite)) → ∃x:ℕ,0<x ∧ {i:ℕ | a i=x}.Infinite ∧ ∀v∈s,¬v∣x

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a384336_R1.H2 := by
  intro cover window escape other r hr
  by_contra bad
  obtain ⟨s,size,h3,h4,h5,src,cov⟩ := cover r hr bad
  have rec3 := (src 3 h3).2.1
  have rec4 := (src 4 h4).2.1
  by_cases r2:r=2
  · subst r
    have sub : ({3,4}:Finset ℕ)⊆s := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact h3
      · exact h4
    have eq : ({3,4}:Finset ℕ)=s := Finset.eq_of_subset_of_card_le sub (by simpa using size)
    have first : (∀x:ℕ,0<x → {i:ℕ | a i=x}.Infinite → 3∣x ∨ 4∣x) := by
      intro x hx rec
      obtain ⟨v,hv,dvd⟩ := cov x hx rec
      rw [←eq] at hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact Or.inl dvd
      · exact Or.inr dvd
    obtain ⟨six,eight,modular⟩ := window bad rec3 rec4 first
    rcases escape rec3 rec4 six eight with ⟨x,hx,rec,no3,no4⟩|⟨q,t,qp,stable,res⟩
    · exact (first x hx rec).elim no3 no4
    · obtain ⟨a,b⟩ := modular q t qp stable
      exact res.elim a b
  · have five := h5 (by omega)
    obtain ⟨x,hx,rec,no⟩ := other rec3 rec4 (src 5 five).2.1 s h3 h4 five src
    obtain ⟨v,hv,dvd⟩ := cov x hx rec
    exact no v hv dvd

/-- The two open dynamics assertions are also necessary. -/
theorem converse (h:OMA.R_oeis_a384336_R1.H2) : H3 ∧ H4 := by
  have all (h3:{i:ℕ | a i=3}.Infinite) : ∀m:ℕ,3 ≤ m → {i:ℕ | a i=m}.Infinite := OMA.R_oeis_a384336_R1.main ⟨3,h3⟩ h
  constructor
  · intro h3 _ _ _
    exact Or.inl ⟨5,by decide,all h3 5 (by decide),by decide,by decide⟩
  · intro h3 _ _ s s3 _ _ sources
    obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (s.sup id+5)
    refine ⟨p,prime.pos,all h3 p (by omega),?_⟩
    intro v hv dvd
    have le : v ≤ s.sup id := Finset.le_sup (f:=id) hv
    rcases (Nat.dvd_prime prime).mp dvd with rfl|rfl
    · exact (sources 3 s3).2.2 1 (by decide) (by decide) (sources 1 hv).2.1
    · omega

end OMA.R_oeis_a384336_R1_H2_R1
