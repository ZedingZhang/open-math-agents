import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4
import Mathlib

/-! Reduction of the mixed-signature/non-CM theta expansion to arithmetic
samples at reciprocal integers. A local degree-(k-1) polynomial controls the
whole first unit interval through Lagrange interpolation, with amplification
at most k^(k+1). Analytic continuation only into disks of radius n/2 around
positive sampling centers n, with a polynomial bound there, supplies the
required approximants. No functional equation is an assumption of these
two interpolation steps.
The earlier weight-two reciprocity for all real arguments is in
https://github.com/lefttosolve2/open-math-agents/blob/06b2479b8d7425d154b2cfb6989d661267cf4e5e/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R1.lean#L173-L183
and the parent R4 proves weighted coefficient summability and stretched
decay at infinity. The remaining arithmetic condition here only tests a
sequence of reciprocal positive integers. -/

-- Credit: @ZedingZhang
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1
open MeasureTheory Finset Filter Asymptotics Polynomial
open scoped Topology NumberField

/-- From local approximants and flatness on integer samples to flatness on the real ray. -/
def H1 : Prop := ∀ F:ℝ→ℂ,
  (∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, k^q ≤ n → n ≤ (k+1)^q →
    ∃ P : ℂ[X], P.degree < (k:ℕ) ∧ ∀ t∈Set.Icc (0:ℝ) k,
      ‖F (n+t)-P.eval (t:ℂ)‖ ≤ (1/(k:ℝ))^(3*k)) →
  (∃ h k₀ : ℕ, ∀ k ≥ k₀, ∀ n ≥ k^h, ‖F n‖ ≤ (1/(k:ℝ))^(3*k)) →
  ∃ c α:ℝ,0<c ∧ 0<α ∧ F =O[atTop] (fun t:ℝ => Real.exp (-c*t^α))

/-- Uniform Cauchy bounds on disks yield the approximating polynomials. -/
def H2 : Prop := ∀ F:ℝ→ℂ,
  (∃ C:ℝ,0 ≤ C ∧ ∃ D:ℕ,∀ n:ℕ,2 ≤ n → ∃ f:ℂ→ℂ,
    DiffContOnCl ℂ f (Metric.ball 0 ((n:ℝ)/2)) ∧
    (∀ z∈Metric.sphere 0 ((n:ℝ)/2),‖f z‖ ≤ C*(n:ℝ)^D) ∧
    (∀ t∈Set.Icc (0:ℝ) ((n:ℝ)/4),f (t:ℂ)=F (n+t))) →
  ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, k^q ≤ n → n ≤ (k+1)^q →
    ∃ P : ℂ[X], P.degree < (k:ℕ) ∧ ∀ t∈Set.Icc (0:ℝ) k,
      ‖F (n+t)-P.eval (t:ℂ)‖ ≤ (1/(k:ℝ))^(3*k)

/-- Local disk control for the specific theta sum and every allowed choice
of polar terms. The disks stay strictly in the right half-plane. -/
def H3 : Prop := ∀ (K : Type) [Field K] [NumberField K],
    3 ≤ Module.finrank ℚ K →
    ¬ NumberField.IsTotallyReal K →
    2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) ≠ Module.finrank ℚ K ∨
      ¬ NumberField.IsTotallyComplex K →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K :=
        ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      W.IsElliptic →
      let d := Module.finrank ℚ K
      let Ker := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
      let θ := fun x : ℝ ↦ ∑' n : ℕ, (W.LFunction n : ℂ) * (Ker (n * x) : ℂ)
      ∀ (k:ℕ) (b a:Fin k→ℂ), (∀ j,-(3/2:ℝ) ≤ (a j).re) →
      let F : ℝ→ℂ := fun t => θ t⁻¹ - ∑ j,b j*((t⁻¹:ℝ):ℂ)^a j
      ∃ C:ℝ,0 ≤ C ∧ ∃ D:ℕ,∀ n:ℕ,2 ≤ n → ∃ f:ℂ→ℂ,
    DiffContOnCl ℂ f (Metric.ball 0 ((n:ℝ)/2)) ∧
    (∀ z∈Metric.sphere 0 ((n:ℝ)/2),‖f z‖ ≤ C*(n:ℝ)^D) ∧
    (∀ t∈Set.Icc (0:ℝ) ((n:ℝ)/4),f (t:ℂ)=F (n+t))

/-- The surviving arithmetic assertion only concerns reciprocal integers.
For every sufficiently large k, once n≥k^h the error must be at most k^(-3k). -/
def H4 : Prop := ∀ (K : Type) [Field K] [NumberField K],
    3 ≤ Module.finrank ℚ K →
    ¬ NumberField.IsTotallyReal K →
    2 * Module.finrank ℚ (NumberField.maximalRealSubfield K) ≠ Module.finrank ℚ K ∨
      ¬ NumberField.IsTotallyComplex K →
    ∀ (A B : 𝓞 K),
      let W : WeierstrassCurve K :=
        ⟨0, 0, 0, algebraMap (𝓞 K) K A, algebraMap (𝓞 K) K B⟩
      W.IsElliptic →
      let d := Module.finrank ℚ K
      let Ker := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
        Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
      let θ := fun x : ℝ ↦ ∑' n : ℕ, (W.LFunction n : ℂ) * (Ker (n * x) : ℂ)
      ∃ (k:ℕ) (b a:Fin k→ℂ), (∀ j,-(3/2:ℝ) ≤ (a j).re) ∧
      (let F : ℝ→ℂ := fun t => θ t⁻¹ - ∑ j,b j*((t⁻¹:ℝ):ℂ)^a j
       ∃ h k₀ : ℕ, ∀ k ≥ k₀, ∀ n ≥ k^h, ‖F n‖ ≤ (1/(k:ℝ))^(3*k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4.H4 := by
  intro sample disk regular arithmetic K _ _ hdeg hreal hcm A B
  dsimp only
  intro elliptic
  let W : WeierstrassCurve K := ⟨0,0,0,algebraMap (𝓞 K) K A,algebraMap (𝓞 K) K B⟩
  let d := Module.finrank ℚ K
  let Ker := fun t:ℝ => ∫ u:Fin (d-1)→ℝ,
    Real.exp (-(t*Real.exp (-(∑ i,u i))+∑ i,Real.exp (u i)))
  let θ := fun x:ℝ => ∑' n:ℕ,(W.LFunction n:ℂ)*(Ker (n*x):ℂ)
  obtain ⟨k,b,a,ha,values⟩ := arithmetic K hdeg hreal hcm A B elliptic
  let F : ℝ→ℂ := fun t => θ t⁻¹ - ∑ j,b j*((t⁻¹:ℝ):ℂ)^a j
  obtain ⟨c,α,hc,hα,top⟩ := sample F
    (disk F (regular K hdeg hreal hcm A B elliptic k b a ha)) values
  refine ⟨k,b,a,c,α,ha,hc,hα,?_⟩
  have invlim : Tendsto (fun x:ℝ => x⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have along := top.comp_tendsto invlim
  apply along.congr' _ _
  · filter_upwards with x
    simp [F,θ,Ker,d,W]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change Real.exp (-c*(x⁻¹)^α)=Real.exp (-c*x^(-α))
    rw [Real.inv_rpow (le_of_lt hx),Real.rpow_neg (le_of_lt hx)]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1
