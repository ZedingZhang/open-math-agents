import OMAReductions.R_Erdos425_erdos_425_parts_ii_R1
import Mathlib.Tactic

/-!
# Sparse divisors and the remaining factor window in Erdős 425(ii)

Credit: @ZedingZhang. Write T=n^((r+1)/(2r)).

For H1 assign one divisor d>T that is prime or powerful whenever possible.
The number of distinct such divisors is at most pi(n)+3 sqrt(n): every
powerful number is b^2 c^3 with c squarefree. Within each d-fiber pair
labels du,dv and join u to v. A cycle of length j<=r balances disjoint
j-fold products, forbidden by common padding once |A|>=2r. Thus the
cofactor graph on at most n/T vertices has girth >r; the elementary
breadth-first bound controls the number of paired edges by O_r(T).
For the small-factor part, choose one factorization per integer. With
powerful left factors the rectangle bound gives at most T+choose(3 sqrt(T),2)
labels. For even r all balanced factorizations count: dyadically split
the larger factor at 2^j sqrt(n) and use Naor-Verstraete's even-cycle
bound (DOI 10.1017/S0963548305007029). The main terms decay as 2^(-j/r).

H2 estimates only the remaining smooth integers and has no prime-counting
term. This is also necessary up to the constants: no prime above T divides
these integers. All primes above T can be adjoined, retaining product
uniqueness by cancellation and common padding. At r=4 the remaining
integers are d*p*q*s with n^(1/4)<p<q<s<n^(3/8), pq>n^(5/8) and
d<n^(1/16). The general unrestricted smooth remainder is open.
-/
namespace OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R2

/-- The prime main term and the geometric estimates for the factor families. -/
def H1 : Prop := ∀ r : ℕ, 1≤r → ∃ K N : ℕ, ∀ n : ℕ, N≤n →
    let powerful := fun d : ℕ => ∀ p : ℕ, p.Prime → p∣d → p^2∣d
    let covered := fun a : ℕ =>
      (∃ d : ℕ, d∣a ∧ (d.Prime ∨ powerful d) ∧ n^(r+1)<d^(2*r)) ∨
      (∃ u v : ℕ, u*v=a ∧ u^(2*r)≤n^(r+1) ∧ v^(2*r)≤n^(r+1) ∧ (Even r ∨ powerful u))
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (∀ a∈A, covered a) →
      (A.card-Nat.primeCounting n)^(2*r) ≤ K*n^(r+1)

/-- Smooth integers outside the covered windows must themselves be sparse. -/
def H2 : Prop := ∀ r : ℕ, 1≤r → ∃ K N : ℕ, ∀ n : ℕ, N≤n →
    let powerful := fun d : ℕ => ∀ p : ℕ, p.Prime → p∣d → p^2∣d
    let covered := fun a : ℕ =>
      (∃ d : ℕ, d∣a ∧ (d.Prime ∨ powerful d) ∧ n^(r+1)<d^(2*r)) ∨
      (∃ u v : ℕ, u*v=a ∧ u^(2*r)≤n^(r+1) ∧ v^(2*r)≤n^(r+1) ∧ (Even r ∨ powerful u))
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (∀ a∈A, ¬covered a) → A.card^(2*r) ≤ K*n^(r+1)

private lemma inherit_distinct {A B : Finset ℕ} {r : ℕ} (h : Erdos425.RProductsDistinct r A)
    (sub : B⊆A) : Erdos425.RProductsDistinct r B := by
  intro S T hS hT hs ht eq
  exact h (hS.trans sub) (hT.trans sub) hs ht eq

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_ii_R1.H2 := by
  classical
  intro h₁ h₂ r hr
  obtain ⟨C,Nc,hc⟩ := h₁ r hr
  obtain ⟨D,Nd,hd⟩ := h₂ r hr
  refine ⟨2^(2*r)*max C D,max Nc Nd,?_⟩
  intro n hn A hA distinct
  let powerful := fun d : ℕ => ∀ p : ℕ, p.Prime → p∣d → p^2∣d
  let covered := fun a : ℕ =>
    (∃ d : ℕ, d∣a ∧ (d.Prime ∨ powerful d) ∧ n^(r+1)<d^(2*r)) ∨
    (∃ u v : ℕ, u*v=a ∧ u^(2*r)≤n^(r+1) ∧ v^(2*r)≤n^(r+1) ∧ (Even r ∨ powerful u))
  let B := A.filter covered
  let R := A.filter (fun a => ¬covered a)
  have bA : B⊆A := Finset.filter_subset _ _
  have rA : R⊆A := Finset.filter_subset _ _
  have left := hc n ((le_max_left _ _).trans hn) B (bA.trans hA)
    (inherit_distinct distinct bA) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have right := hd n ((le_max_right _ _).trans hn) R (rA.trans hA)
    (inherit_distinct distinct rA) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have cards : B.card+R.card=A.card := Finset.card_filter_add_card_filter_not covered
  let b := B.card - Nat.primeCounting n
  let z := max b R.card
  have part : A.card - Nat.primeCounting n ≤ 2*z := by
    dsimp only [z,b]
    omega
  have hz : z^(2*r) ≤ max C D * n^(r+1) := by
    rcases le_total b R.card with e|e
    · dsimp only [z]
      rw [max_eq_right e]
      exact right.trans (Nat.mul_le_mul_right _ (le_max_right C D))
    · dsimp only [z]
      rw [max_eq_left e]
      exact left.trans (Nat.mul_le_mul_right _ (le_max_left C D))
  calc
    (A.card-Nat.primeCounting n)^(2*r) ≤ (2*z)^(2*r) := Nat.pow_le_pow_left part _
    _ = 2^(2*r)*z^(2*r) := mul_pow _ _ _
    _ ≤ 2^(2*r)*(max C D*n^(r+1)) := Nat.mul_le_mul_left _ hz
    _ = _ := (Nat.mul_assoc _ _ _).symm

end OMA.R_Erdos425_erdos_425_parts_ii_R1_H2_R2
