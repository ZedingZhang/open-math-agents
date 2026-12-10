import OMAReductions.R_oeis_a069056_R2

/-! Arithmetic restrictions on cycles in a putative finite prime support.
For odd prime exponents, a Mersenne factor of residue three modulo four
forces a second prime of prescribed order. When the exponent is three
modulo four, reciprocity rules out cycles of lengths one and two. At
exponent four the primes five modulo eight have prescribed successors;
reciprocal edges satisfy the quadratic equation obtained by Vieta descent.
The prior reduction on another branch uses exponents four and odd primes
and the small forced primes. Here the residual cases impose the cycle tests.
Source: https://github.com/lefttosolve2/open-math-agents/blob/104abdef4167c8a272bcd3a108909e3465e81782/reductions/oeis-a069056.R1.H2.R1.lean#L103-L155 (via LTS Wiki)
-/
-- Credit: @ZedingZhang
namespace OMA.R_oeis_a069056_R2_H1_R1

/-- Orders, cycle length and a lower bound for an odd prime divisor of the exponent. -/
def H1 : Prop := ∀ c l:ℕ,l.Prime → Odd l → l∣c → ∀ P : Finset ℕ, (∀ p∈P,p.Prime) → 2∈P →
  (∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) →
  (l∈P ∧ (∃ p∈P,∃ r∈P,p.Prime ∧ r.Prime ∧ p%4=3 ∧ l∣p-1 ∧ l∣r-1 ∧
      p∣(2:ℕ)^l-1 ∧ p≠r ∧ orderOf (p:ZMod r)=l) ∧
    (l%4=3 → ∃ n:ℕ,3≤n ∧ ∃ v:ℕ→ℕ,
      (∀ i,v i∈P ∧ (v i).Prime ∧ v i%4=3 ∧ l∣v i-1 ∧ orderOf (v i:ZMod (v (i+1)))=l) ∧
      (∀ i,v (n+i)=v i) ∧ (∀ i<n,∀ j<n,v i=v j → i=j))) ∧
    (l%4=3 → ∃ p∈P,p%4=3 ∧ l∣p-1 ∧ (if l=3 then 10*l+1 else 14*l+1)≤p)

/-- Every support closed at an exponent divisible by four satisfies these cycle
and successor constraints at primes congruent to five modulo eight. -/
def H2 : Prop := ∀ c:ℕ,4∣c → ∀ P : Finset ℕ, (∀ p∈P,p.Prime) → 3∈P →
  (∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) →
  (5∈P ∧ ∃ n:ℕ,2≤n ∧ ∃ v:ℕ→ℕ,
      (∀ i,v i∈P ∧ (v i).Prime ∧ v i%8=5 ∧ v (i+1)∣(v i)^2+1 ∧ orderOf (v i:ZMod (v (i+1)))=4) ∧
      (∀ i,v (n+i)=v i) ∧ (∀ i<n,∀ j<n,v i=v j → i=j)) ∧
    (∀ p∈P,p%8=5 → ∃ q∈P,q.Prime ∧ q%8=5 ∧ q≠p ∧ q∣p^2+1 ∧
      orderOf (p:ZMod q)=4 ∧ (p∣q^2+1 → p^2+q^2+1=3*p*q))

/-- Exclude fourth-power closure on the surviving supports. -/
def H3 : Prop := ∀ P : Finset ℕ, (∀ p∈P,p.Prime) → 2∈P → 3∈P → 13∈P → 17∈P →
  ((5∈P ∧ ∃ n:ℕ,2≤n ∧ ∃ v:ℕ→ℕ,
      (∀ i,v i∈P ∧ (v i).Prime ∧ v i%8=5 ∧ v (i+1)∣(v i)^2+1 ∧ orderOf (v i:ZMod (v (i+1)))=4) ∧
      (∀ i,v (n+i)=v i) ∧ (∀ i<n,∀ j<n,v i=v j → i=j)) ∧
    (∀ p∈P,p%8=5 → ∃ q∈P,q.Prime ∧ q%8=5 ∧ q≠p ∧ q∣p^2+1 ∧
      orderOf (p:ZMod q)=4 ∧ (p∣q^2+1 → p^2+q^2+1=3*p*q))) → ¬∀ p∈P,∀ r:ℕ,r.Prime → r∣p^4-1 → r∈P

/-- Exclude prime-exponent closure subject to the proved order and cycle constraints. -/
def H4 : Prop := ∀ l:ℕ,l.Prime → Odd l → ∀ P : Finset ℕ, (∀ p∈P,p.Prime) → 2∈P → 3∈P →
  ((l∈P ∧ (∃ p∈P,∃ r∈P,p.Prime ∧ r.Prime ∧ p%4=3 ∧ l∣p-1 ∧ l∣r-1 ∧
      p∣(2:ℕ)^l-1 ∧ p≠r ∧ orderOf (p:ZMod r)=l) ∧
    (l%4=3 → ∃ n:ℕ,3≤n ∧ ∃ v:ℕ→ℕ,
      (∀ i,v i∈P ∧ (v i).Prime ∧ v i%4=3 ∧ l∣v i-1 ∧ orderOf (v i:ZMod (v (i+1)))=l) ∧
      (∀ i,v (n+i)=v i) ∧ (∀ i<n,∀ j<n,v i=v j → i=j))) ∧
    (l%4=3 → ∃ p∈P,p%4=3 ∧ l∣p-1 ∧ (if l=3 then 10*l+1 else 14*l+1)≤p)) → ¬∀ p∈P,∀ r:ℕ,r.Prime → r∣p^l-1 → r∈P

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a069056_R2.H1 := by
  intro oddCase fourthCase noFour noPrime c hc P primes two three close
  have lower (d:ℕ) (hd:d∣c) : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^d-1 → r∈P := fun p pp r hr rd =>
    close p pp r hr (rd.trans (Nat.pow_sub_one_dvd_pow_sub_one p hd))
  rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt (by omega : 2<c) with h|⟨l,hl,lc,ho⟩
  · have C := lower 4 h
    have F := fourthCase c h P primes three close
    have p13 := C 5 F.1.1 13 (by decide) (by decide)
    have p17 := C 13 p13 17 (by decide) (by decide)
    exact noFour P primes two three p13 p17 F C
  · exact noPrime l hl ho P primes two three (oddCase c l hl ho lc P primes two close) (lower l lc)

end OMA.R_oeis_a069056_R2_H1_R1
