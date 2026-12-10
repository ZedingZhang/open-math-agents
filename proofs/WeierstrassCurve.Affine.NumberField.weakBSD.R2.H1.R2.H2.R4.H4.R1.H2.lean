import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1

-- Credit: @ZedingZhang

namespace BSDSampledPolynomials
open Polynomial

def BlockApprox (F:ℝ→ℂ) : Prop :=
  ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, k^q ≤ n → n ≤ (k+1)^q →
    ∃ P : ℂ[X], P.degree < (k:ℕ) ∧ ∀ t∈Set.Icc (0:ℝ) k,
      ‖F (n+t)-P.eval (t:ℂ)‖ ≤ (1/(k:ℝ))^(3*k)

end BSDSampledPolynomials

namespace BSDSampledPolynomials
open Finset Polynomial Complex Metric

def DiskBound (F:ℝ→ℂ) : Prop :=
  ∃ C:ℝ,0 ≤ C ∧ ∃ D:ℕ,∀ n:ℕ,2 ≤ n → ∃ f:ℂ→ℂ,
    DiffContOnCl ℂ f (Metric.ball 0 ((n:ℝ)/2)) ∧
    (∀ z∈Metric.sphere 0 ((n:ℝ)/2),‖f z‖ ≤ C*(n:ℝ)^D) ∧
    (∀ t∈Set.Icc (0:ℝ) ((n:ℝ)/4),f (t:ℂ)=F (n+t))

theorem disk_polynomial {f:ℂ→ℂ} {R M ρ:ℝ} (hR:0<R) (hM:0 ≤ M) (hr:0 ≤ ρ) (hhalf:ρ ≤ R/2)
    (hf : DiffContOnCl ℂ f (Metric.ball 0 R))
    (bound : ∀ z∈Metric.sphere 0 R,‖f z‖ ≤ M) (k:ℕ) (_hk:0<k) :
    ∃ P:ℂ[X],P.degree < (k:ℕ) ∧ ∀ z:ℂ, ‖z‖ ≤ ρ → ‖f z-P.eval z‖ ≤ 2*M*(ρ/R)^k := by
  let c (j:ℕ) := (j.factorial:ℂ)⁻¹ * iteratedDeriv j f 0
  let P : ℂ[X] := ∑ j∈range k,monomial j (c j)
  have coeff (j:ℕ) : ‖c j‖ ≤ M/R^j := by
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hf bound
    have jf : 0<(j.factorial:ℝ) := by positivity
    dsimp [c]
    rw [norm_mul,norm_inv,Complex.norm_natCast]
    calc (j.factorial:ℝ)⁻¹*‖iteratedDeriv j f 0‖
          ≤ (j.factorial:ℝ)⁻¹*((j.factorial:ℝ)*M/R^j) :=
            mul_le_mul_of_nonneg_left H (by positivity)
         _ = _ := by field_simp
  have degree : P.degree < (k:ℕ) := by
    apply (Polynomial.degree_sum_le _ _).trans_lt
    exact (Finset.sup_lt_iff (by simp : (⊥:WithBot ℕ)<(k:ℕ))).mpr
      (fun j hj => (degree_monomial_le _ _).trans_lt (by exact_mod_cast mem_range.mp hj))
  refine ⟨P,degree,?_⟩
  intro z hz
  have hzr : z∈Metric.ball (0:ℂ) R := by
    simpa only [Metric.mem_ball,dist_zero_right] using hz.trans_lt (by linarith only [hR,hhalf])
  let u (j:ℕ) := c j*z^j
  have H : HasSum u (f z) := by
    apply (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hzr).congr_fun
    intro j
    simp [u,c,smul_eq_mul,mul_left_comm,mul_comm]
  have part : P.eval z=∑ j∈range k,u j := by simp [P,u,eval_finsetSum,eval_monomial]
  have sum_tail : f z-P.eval z=∑' j:ℕ,u (j+k) := by
    have eq := H.summable.sum_add_tsum_nat_add k
    rw [H.tsum_eq,←part] at eq
    rw [←eq]
    abel
  let t := ρ/R
  have t0 : 0 ≤ t := div_nonneg hr hR.le
  have thalf : t ≤ 1/2 := (div_le_iff₀ hR).mpr (by linarith)
  have t1 : t<1 := by linarith
  have major (j:ℕ) : ‖u (j+k)‖ ≤ (M*t^k)*t^j := by
    calc ‖u (j+k)‖ = ‖c (j+k)‖*‖z‖^(j+k) := by simp [u]
         _ ≤ (M/R^(j+k))*ρ^(j+k) := mul_le_mul (coeff _) (pow_le_pow_left₀ (norm_nonneg _) hz _)
           (by positivity) (by positivity)
         _ = _ := by dsimp [t]; simp only [div_pow,pow_add]; field_simp
  have summable := (summable_geometric_of_lt_one t0 t1).mul_left (M*t^k)
  have sum_norm := summable.of_nonneg_of_le (fun j => norm_nonneg _) major
  rw [sum_tail]
  calc ‖∑' j:ℕ,u (j+k)‖ ≤ ∑' j:ℕ,‖u (j+k)‖ := norm_tsum_le_tsum_norm sum_norm
       _ ≤ ∑' j:ℕ,(M*t^k)*t^j := sum_norm.tsum_le_tsum major summable
       _ = (M*t^k)*(1-t)⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one t0 t1]
       _ ≤ 2*M*t^k := by
         have inv : (1-t)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith only [t1]) (by norm_num)).mpr
           (by linarith only [thalf])
         nlinarith only [mul_le_mul_of_nonneg_left inv (show 0 ≤ M*t^k by positivity)]

end BSDSampledPolynomials

namespace BSDSampledPolynomials
open Polynomial

theorem disk_blocks (F:ℝ→ℂ) (disk : DiskBound F) : BlockApprox F := by
  obtain ⟨C,hC,D,regular⟩ := disk
  obtain ⟨cut,hcut⟩ := exists_nat_ge (2*C)
  refine ⟨6,?_⟩
  intro q hq
  refine ⟨max 4 (max cut (2*q*D+1)),?_⟩
  intro k hk n low high
  have four : 4 ≤ k := by omega
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have k2 : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have kp : 0 < (k:ℝ) := by linarith
  have ks : k^6 ≤ n := (pow_le_pow_right₀ (by omega : 1 ≤ k) hq).trans low
  have six : (k:ℝ)^6 ≤ n := by exact_mod_cast ks
  have square : (k:ℝ)^2 ≤ n := (pow_le_pow_right₀ k1 (by decide : 2 ≤ 6)).trans six
  have k4 : 4 ≤ (k:ℝ) := by exact_mod_cast four
  have kn : (k:ℝ) ≤ (n:ℝ)/4 := by nlinarith [mul_le_mul_of_nonneg_right k4 kp.le]
  have n2 : 2 ≤ n := by
    have smallPow : k ≤ k^6 := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide : 1 ≤ 6))
    have : k ≤ n := smallPow.trans ks
    omega
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have nD : (n:ℝ)^D ≤ (k:ℝ)^(2*q*D) := by
    have h : (n:ℝ) ≤ ((k:ℝ)+1)^q := by exact_mod_cast high
    have h' : ((k:ℝ)+1)^q ≤ ((k:ℝ)^2)^q := pow_le_pow_left₀ (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_right k2 kp.le]) q
    simpa only [pow_mul] using pow_le_pow_left₀ np.le (h.trans h') D
  have kC : 2*C ≤ (k:ℝ) := hcut.trans (by exact_mod_cast (show cut ≤ k by omega))
  have poly : 2*(C*(n:ℝ)^D) ≤ (k:ℝ)^k := by
    calc 2*(C*(n:ℝ)^D) = ((n:ℝ)^D)*(2*C) := by ring
         _ ≤ ((k:ℝ)^(2*q*D))*(k:ℝ) := mul_le_mul nD kC (by positivity) (by positivity)
         _ = (k:ℝ)^(2*q*D+1) := (pow_succ _ _).symm
         _ ≤ _ := pow_le_pow_right₀ k1 (by omega)
  have ratio : (k:ℝ)/((n:ℝ)/2) ≤ 1/(k:ℝ)^4 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have step := mul_le_mul_of_nonneg_right k2 (pow_nonneg kp.le 5)
    nlinarith only [six,step]
  obtain ⟨f,hf,bound,agrees⟩ := regular n n2
  obtain ⟨P,degree,approx⟩ := disk_polynomial (by positivity : 0<(n:ℝ)/2) (by positivity)
    kp.le (by linarith only [kn]) hf bound k (by omega)
  refine ⟨P,degree,?_⟩
  intro t ht
  rw [←agrees t ⟨ht.1,ht.2.trans kn⟩]
  have tz : ‖(t:ℂ)‖ ≤ k := by simpa [abs_of_nonneg ht.1] using ht.2
  calc ‖f (t:ℂ)-P.eval (t:ℂ)‖ ≤ 2*(C*(n:ℝ)^D)*((k:ℝ)/((n:ℝ)/2))^k := approx _ tz
       _ ≤ (k:ℝ)^k*(1/(k:ℝ)^4)^k := mul_le_mul poly (pow_le_pow_left₀ (by positivity) ratio k)
         (by positivity) (by positivity)
       _ = (1/(k:ℝ))^(3*k) := by
         rw [one_div_pow,one_div_pow,←pow_mul,show 4*k=k+3*k by omega,pow_add]
         field_simp

end BSDSampledPolynomials

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1.H2 := by
  exact BSDSampledPolynomials.disk_blocks
