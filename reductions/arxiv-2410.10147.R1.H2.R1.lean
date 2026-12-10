import OMAReductions.R_arxiv_2410_10147_R1

-- Reduction arxiv-2410.10147.R1.H2.R1 of step arxiv-2410.10147.R1.H2
-- Credit: @ZedingZhang

namespace OMA.R_arxiv_2410_10147_R1_H2_R1

open OMA.S_arxiv_2410_10147

/-!
Write L=(1-rho)/2, H=(1+rho)/2. The symmetric order-half theorem
(arXiv:2612.11578, independently arXiv:2612.13118) bounds the sum of the
asymmetric scores of f and its complement by twice the dictator score.
H1 is precisely this result in the pinned definitions.

H2 needs only a one-sided pointwise floor. To see why, put a=sqrt L,
b=sqrt H, t=sqrt u, where u is a noisy probability. The difference
between sqrt u and its quadratic lower bound, after multiplication
by 2b(a+b)^2, is (t-b)^2(t-a)(t+a+2b). This is nonnegative for u>=L.
The bound interpolates sqrt at L,H and has a negative quadratic
coefficient. Balancedness gives Eu=1/2, and Parseval plus the noise
multipliers rho^|S| gives Var(u)<=rho^2/4. Thus averaging the quadratic
gives E sqrt u >= (a+b)/2, the exact dictator value.

H3 is the only remaining case: f is the strictly larger-scoring side
of its cut and some noisy probability falls below the dictator floor.
Self-complementary functions up to cube isometry are covered by H1.
Every cut with a perfect matching of Hamming-one edges is covered by H2:
the two kernel weights of a matched edge are in ratio L/H or H/L.
-/

/-- The symmetric square-root theorem, written as a sum of asymmetric scores. -/
def H1 : Prop := ∀ (n : ℕ) (ρ : ℝ), 1≤n → (1:ℝ)/2<ρ → ρ<1 →
  ∀ f : Cube n → Bool, Balanced f → ∀ (k : Fin n) (s : Bool),
    stab ρ f + stab ρ (fun x => !f x) ≤ 2*stab ρ (fun x => x k == s)

/-- A balanced function with no lower excursion has at most the dictator score. -/
def H2 : Prop := ∀ (n : ℕ) (ρ : ℝ), 1≤n → (1:ℝ)/2<ρ → ρ<1 →
  ∀ f : Cube n → Bool, Balanced f → (∀ x, (1-ρ)/2 ≤ noise ρ f x) →
    ∀ (k : Fin n) (s : Bool), stab ρ f ≤ stab ρ (fun x => x k == s)

/-- Strictly asymmetric cuts with an excursion below the dictator floor. -/
def H3 : Prop := ∀ (n : ℕ) (ρ : ℝ), 1≤n → (1:ℝ)/2<ρ → ρ<1 →
  ∀ f : Cube n → Bool, Balanced f → stab ρ (fun x => !f x) < stab ρ f →
    (∃ x, noise ρ f x < (1-ρ)/2) →
    ∀ (k : Fin n) (s : Bool), stab ρ f ≤ stab ρ (fun x => x k == s)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2410_10147_R1.H2 := by
  intro hsym hfloor hrem n ρ hn hρ h₁ f hf k s
  by_cases asym : stab ρ (fun x => !f x)<stab ρ f
  · by_cases deep : ∃ x, noise ρ f x < (1-ρ)/2
    · exact hrem n ρ hn hρ h₁ f hf asym deep k s
    · exact hfloor n ρ hn hρ h₁ f hf (fun x => le_of_not_gt (fun h => deep ⟨x,h⟩)) k s
  · have sum := hsym n ρ hn hρ h₁ f hf k s
    linarith [le_of_not_gt asym]

end OMA.R_arxiv_2410_10147_R1_H2_R1
