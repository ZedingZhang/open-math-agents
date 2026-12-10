import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1

-- Credit: @ZedingZhang

namespace BSDSampledPolynomials

def DiskBound (F:ℝ→ℂ) : Prop :=
  ∃ C:ℝ,0 ≤ C ∧ ∃ D:ℕ,∀ n:ℕ,2 ≤ n → ∃ f:ℂ→ℂ,
    DiffContOnCl ℂ f (Metric.ball 0 ((n:ℝ)/2)) ∧
    (∀ z∈Metric.sphere 0 ((n:ℝ)/2),‖f z‖ ≤ C*(n:ℝ)^D) ∧
    (∀ t∈Set.Icc (0:ℝ) ((n:ℝ)/4),f (t:ℂ)=F (n+t))

end BSDSampledPolynomials

namespace BSDComplexKernel
open MeasureTheory Filter Finset Complex
open scoped Topology

noncomputable def A {m:ℕ} (u:Fin m→ℝ) := Real.exp (-(∑ i,u i))
noncomputable def B {m:ℕ} (u:Fin m→ℝ) := ∑ i,Real.exp (u i)
noncomputable def W (m:ℕ) (u:Fin m→ℝ) := Real.exp (3*(∑ i,u i) - B u)
noncomputable def integrand {m:ℕ} (z:ℂ) (u:Fin m→ℝ) : ℂ :=
  Complex.exp (-z*(A u:ℂ) - (B u:ℂ))
noncomputable def ker (m:ℕ) (z:ℂ) := ∫ u:Fin m→ℝ,integrand z u

theorem nonneg_W (m:ℕ) (u:Fin m→ℝ) : 0 ≤ W m u := (Real.exp_pos _).le

theorem weight_eq {m:ℕ} (u:Fin m→ℝ) : (A u)^3 * W m u = Real.exp (-B u) := by
  unfold A W
  rw [←Real.exp_nat_mul,←Real.exp_add]
  congr 1
  push_cast
  ring

theorem power_major (p:ℕ) {r x:ℝ} (hr:0<r) (hx:0 ≤ x) :
    x^p * Real.exp (-r*x) ≤ (p.factorial:ℝ)/r^p := by
  have h := Real.pow_div_factorial_le_exp (r*x) (mul_nonneg hr.le hx) p
  have fp : (0:ℝ)<p.factorial := by positivity
  rw [show -r*x=-(r*x) by ring,Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hr _)).mpr
  rw [mul_pow] at h
  have hh := (div_le_iff₀ fp).mp h
  linarith only [hh]

theorem norm_formula {m:ℕ} (z:ℂ) (u:Fin m→ℝ) :
    ‖integrand z u‖ = Real.exp (-z.re*A u)*(A u)^3*W m u := by
  rw [mul_assoc,weight_eq,←Real.exp_add,integrand,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]
  ring

theorem expo_mono {m:ℕ} (u:Fin m→ℝ) {z:ℂ} {r:ℝ} (hz:r ≤ z.re) :
    Real.exp (-z.re*A u) ≤ Real.exp (-r*A u) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hz) (Real.exp_pos _).le)

theorem value_major {m:ℕ} (u:Fin m→ℝ) {z:ℂ} {r:ℝ} (hr:0<r) (hz:r ≤ z.re) :
    ‖integrand z u‖ ≤ (6/r^3)*W m u := by
  have hp := power_major 3 hr (Real.exp_pos (-(∑ i,u i))).le
  change (A u)^3*Real.exp (-r*A u) ≤ _ at hp
  rw [norm_formula]
  apply mul_le_mul_of_nonneg_right _ (nonneg_W m u)
  calc Real.exp (-z.re*A u)*(A u)^3 ≤ Real.exp (-r*A u)*(A u)^3 :=
         mul_le_mul_of_nonneg_right (expo_mono u hz) (pow_nonneg (Real.exp_pos _).le 3)
       _ ≤ _ := by simpa [Nat.factorial,mul_comm] using hp

theorem deriv_major {m:ℕ} (u:Fin m→ℝ) {z:ℂ} {r:ℝ} (hr:0<r) (hz:r ≤ z.re) :
    ‖integrand z u * (-(A u:ℂ))‖ ≤ (24/r^4)*W m u := by
  have hp := power_major 4 hr (Real.exp_pos (-(∑ i,u i))).le
  change (A u)^4*Real.exp (-r*A u) ≤ _ at hp
  rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<A u from Real.exp_pos _),norm_formula]
  calc Real.exp (-z.re*A u)*(A u)^3*W m u*A u = ((A u)^4*Real.exp (-z.re*A u))*W m u := by ring
       _ ≤ ((A u)^4*Real.exp (-r*A u))*W m u := mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_left (expo_mono u hz) (pow_nonneg (Real.exp_pos _).le 4)) (nonneg_W m u)
       _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa [Nat.factorial] using hp) (nonneg_W m u)

theorem integrand_meas {m:ℕ} (z:ℂ) : AEStronglyMeasurable (integrand (m:=m) z) :=
  (show Continuous (integrand (m:=m) z) by unfold integrand A B; fun_prop).aestronglyMeasurable

theorem ker_bound {m:ℕ} (hint:Integrable (W m)) {z:ℂ} {r:ℝ} (hr:0<r) (hz:r ≤ z.re) :
    ‖ker m z‖ ≤ (6/r^3)*(∫ u,W m u) := by
  have major := hint.const_mul (6/r^3)
  have intF : Integrable (integrand (m:=m) z) :=
    major.mono' (integrand_meas z) (.of_forall (fun u => value_major u hr hz))
  rw [←integral_const_mul,ker]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono intF.norm major (fun u => value_major u hr hz))

theorem ker_diff {m:ℕ} (hint:Integrable (W m)) {z:ℂ} (hz:0<z.re) :
    DifferentiableAt ℂ (ker m) z := by
  let r := z.re/2
  have hr : 0<r := half_pos hz
  let U := {v:ℂ | r<v.re}
  have nh : U∈𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz)
  have intF : Integrable (integrand (m:=m) z) := (hint.const_mul (6/r^3)).mono'
    (integrand_meas z) (.of_forall (fun u => value_major u hr (half_le_self hz.le)))
  let dF := fun (v:ℂ) (u:Fin m→ℝ) => integrand v u * (-(A u:ℂ))
  have dm : AEStronglyMeasurable (dF z) := (show Continuous (dF z) by
    dsimp [dF,integrand,A,B]; fun_prop).aestronglyMeasurable
  have pt (u:Fin m→ℝ) (v:ℂ) : HasDerivAt (fun b:ℂ => integrand b u) (dF v u) v := by
    dsimp only [dF, integrand]
    have h := (((hasDerivAt_id v).neg.mul_const (A u:ℂ)).sub_const (B u:ℂ)).cexp
    simpa using h
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=integrand (m:=m)) nh
    (.of_forall (fun v => integrand_meas v)) intF dm
    (.of_forall (fun u v hv => deriv_major u hr (le_of_lt hv))) (hint.const_mul (24/r^4))
    (.of_forall (fun u v _ => pt u v))
  exact result.2.differentiableAt

theorem ker_real (m:ℕ) (x:ℝ) : ker m (x:ℂ) =
    ((∫ u:Fin m→ℝ,Real.exp (-(x*Real.exp (-(∑ i,u i))+∑ i,Real.exp (u i)))):ℝ) := by
  rw [ker,←integral_complex_ofReal]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  simp only [integrand,A,B,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_mul]
  congr 1
  ring

end BSDComplexKernel

namespace BSDComplexKernel
open MeasureTheory Finset Filter Complex
open scoped Topology

noncomputable def theta (m:ℕ) (a:ℕ→ℂ) (z:ℂ) := ∑' n:ℕ, a n*ker m ((n:ℂ)*z)

theorem term_bound {m:ℕ} (hint:Integrable (W m)) (a:ℕ→ℂ) (ha:a 0=0)
    {z:ℂ} {r:ℝ} (hr:0<r) (hz:r ≤ z.re) (n:ℕ) :
    ‖a n*ker m ((n:ℂ)*z)‖ ≤ ((6*(∫ u,W m u))/r^3)*(‖a n‖/(n:ℝ)^3) := by
  rcases n with _ | j
  · simp [ha]
  let n:=j+1
  have np : 0<(n:ℝ) := by dsimp [n]; positivity
  have hnr : (n:ℝ)*r ≤ ((n:ℂ)*z).re := by simpa using mul_le_mul_of_nonneg_left hz np.le
  have h := ker_bound hint (mul_pos np hr) hnr
  change ‖a n*ker m ((n:ℂ)*z)‖ ≤ _
  rw [norm_mul]
  calc ‖a n‖*‖ker m ((n:ℂ)*z)‖ ≤ ‖a n‖*((6/((n:ℝ)*r)^3)*(∫ u,W m u)) :=
         mul_le_mul_of_nonneg_left h (norm_nonneg _)
       _ = _ := by change _=((6*(∫ u,W m u))/r^3)*(‖a n‖/(n:ℝ)^3); ring

theorem term_diff {m:ℕ} (hint:Integrable (W m)) (a:ℕ→ℂ) (ha:a 0=0) {z:ℂ} (hz:0<z.re) (n:ℕ) :
    DifferentiableAt ℂ (fun v:ℂ => a n*ker m ((n:ℂ)*v)) z := by
  rcases n with _ | j
  · simp [ha]
  have pos : 0<((↑(j+1):ℂ)*z).re := by simpa using mul_pos (show 0<((j+1:ℕ):ℝ) by positivity) hz
  exact (ker_diff hint pos |>.comp z (differentiableAt_id.const_mul (↑(j+1):ℂ))).const_mul _

theorem theta_diff {m:ℕ} (hint:Integrable (W m)) (a:ℕ→ℂ) (ha:a 0=0)
    (hs:Summable (fun n:ℕ => ‖a n‖/(n:ℝ)^3)) {z:ℂ} (hz:0<z.re) : DifferentiableAt ℂ (theta m a) z := by
  let r:=z.re/2
  let U: Set ℂ := {v:ℂ | r<v.re}
  have hr : 0<r := half_pos hz
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have diff : DifferentiableOn ℂ (theta m a) U :=
    Complex.differentiableOn_tsum_of_summable_norm (hs.mul_left ((6*(∫ u,W m u))/r^3))
      (fun n v hv => (term_diff hint a ha (hr.trans hv) n).differentiableWithinAt) op
      (fun n v hv => term_bound hint a ha hr hv.le n)
  exact diff.differentiableAt (op.mem_nhds (half_lt_self hz))

theorem theta_bound {m:ℕ} (hint:Integrable (W m)) (a:ℕ→ℂ) (ha:a 0=0)
    (hs:Summable (fun n:ℕ => ‖a n‖/(n:ℝ)^3)) :
    ∃ C:ℝ,0 ≤ C ∧ ∀ z:ℂ,0<z.re → ‖theta m a z‖ ≤ C/z.re^3 := by
  let s:=∑' n:ℕ,‖a n‖/(n:ℝ)^3
  let J:=∫ u,W m u
  have Js : 0 ≤ J := integral_nonneg (nonneg_W m)
  have ss : 0 ≤ s := tsum_nonneg (fun n => by positivity)
  refine ⟨6*J*s,by positivity,?_⟩
  intro z hz
  let V:ℝ := (6*J)/z.re^3
  have major := hs.mul_left V
  have h := term_bound hint a ha hz (le_refl _) (z:=z)
  have sumNorm := major.of_nonneg_of_le (fun n => norm_nonneg _) h
  calc ‖theta m a z‖ ≤ ∑' n:ℕ,‖a n*ker m ((n:ℂ)*z)‖ := norm_tsum_le_tsum_norm sumNorm
       _ ≤ ∑' n:ℕ,V*(‖a n‖/(n:ℝ)^3) := sumNorm.tsum_le_tsum h major
       _ = (6*J*s)/z.re^3 := by rw [tsum_mul_left]; dsimp [V,s]; ring

end BSDComplexKernel

namespace BSDReciprocalDisks
open Complex Finset Metric
open BSDSampledPolynomials

theorem geometry {n:ℕ} (hn:2 ≤ n) {z:ℂ} (hz:‖z‖ ≤ (n:ℝ)/2) :
    let w := (n:ℂ)+z
    0<w.re ∧ 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2*(n:ℝ) ∧ 1/(8*(n:ℝ)) ≤ w⁻¹.re := by
  let w := (n:ℂ)+z
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  have re : (n:ℝ)/2 ≤ w.re := by
    change (n:ℝ)/2 ≤ ((n:ℂ)+z).re
    simp only [Complex.add_re,Complex.natCast_re]
    have h := (abs_le.mp (Complex.abs_re_le_norm z)).1
    linarith only [hz,h]
  have re0 : 0<w.re := (half_pos np).trans_le re
  have norm1 : 1 ≤ ‖w‖ := by linarith only [Complex.re_le_norm w,hn',re]
  have norm2 : ‖w‖ ≤ 2*(n:ℝ) := by
    have h := norm_add_le (n:ℂ) z
    rw [Complex.norm_natCast] at h
    change ‖(n:ℂ)+z‖ ≤ _
    linarith only [hz,h,np]
  refine ⟨re0,norm1,norm2,?_⟩
  change 1/(8*(n:ℝ)) ≤ w⁻¹.re
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
  have wp : 0<‖w‖ := lt_of_lt_of_le zero_lt_one norm1
  apply (div_le_div_iff₀ (by positivity) (pow_pos wp 2)).mpr
  have hh := pow_le_pow_left₀ (norm_nonneg _) norm2 2
  have rr := mul_le_mul_of_nonneg_left re (show 0 ≤ 8*(n:ℝ) by positivity)
  nlinarith only [hh,rr]

theorem polar_bound {a w:ℂ} (ha:-(3/2:ℝ) ≤ a.re) (hw:1 ≤ ‖w‖) :
    ‖w⁻¹^a‖ ≤ ‖w‖^2*Real.exp (Real.pi*|a.im|) := by
  have hp : 0<‖w‖ := lt_of_lt_of_le zero_lt_one hw
  have ph : ‖w⁻¹‖^a.re ≤ ‖w‖^2 := by
    rw [norm_inv,Real.inv_rpow (norm_nonneg w),←Real.rpow_neg (norm_nonneg w),
      ←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hw
    norm_num
    linarith
  have mag : -(arg w⁻¹*a.im) ≤ Real.pi*|a.im| := by
    have b := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi w⁻¹) (abs_nonneg a.im)
    rw [←abs_mul] at b
    exact (neg_le_abs _).trans b
  calc ‖w⁻¹^a‖ ≤ ‖w⁻¹‖^a.re / Real.exp (arg w⁻¹*a.im) := Complex.norm_cpow_le _ _
       _ = ‖w⁻¹‖^a.re*Real.exp (-(arg w⁻¹*a.im)) := by rw [Real.exp_neg,div_eq_mul_inv]
       _ ≤ _ := mul_le_mul ph (Real.exp_le_exp.mpr mag) (Real.exp_pos _).le (sq_nonneg _)

theorem reciprocal_disk {G:ℂ→ℂ} (diff:∀z:ℂ,0<z.re → DifferentiableAt ℂ G z)
    {C:ℝ} (hC:0 ≤ C) (bound:∀z:ℂ,0<z.re → ‖G z‖ ≤ C/z.re^3)
    {k:ℕ} (b a:Fin k→ℂ) (ha:∀j,-(3/2:ℝ) ≤ (a j).re) :
    DiskBound (fun t:ℝ => G ((t:ℂ)⁻¹)-∑ j,b j*((t:ℂ)⁻¹)^a j) := by
  let P := ∑ j,‖b j‖*Real.exp (Real.pi*|(a j).im|)
  have pp : 0 ≤ P := sum_nonneg (fun j _ => by positivity)
  refine ⟨512*C+4*P,by positivity,3,?_⟩
  intro n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  let w := fun z:ℂ => (n:ℂ)+z
  let f := fun z:ℂ => G ((w z)⁻¹)-∑ j,b j*((w z)⁻¹)^a j
  refine ⟨f,?_,?_,?_⟩
  · let U := {z:ℂ | 0<(w z).re}
    apply DifferentiableOn.diffContOnCl_ball (U:=U)
    · intro z hz
      have rz : 0<(w z).re := hz
      have wz : w z ≠ 0 := by intro h; simp [h] at rz
      have wi : 0<(w z)⁻¹.re := by rw [Complex.inv_re]; exact div_pos rz (Complex.normSq_pos.mpr wz)
      have dz : DifferentiableAt ℂ (fun v:ℂ => (w v)⁻¹) z :=
        (differentiableAt_id.const_add (n:ℂ)).inv wz
      have dG := (diff _ wi).comp z dz
      exact (dG.sub (DifferentiableAt.fun_sum (fun j _ =>
        (dz.cpow_const (Complex.mem_slitPlane_iff.mpr (.inl wi)) (c:=a j)).const_mul (b j)))).differentiableWithinAt
    · intro z hz
      exact (geometry hn (by simpa [Metric.mem_closedBall] using hz)).1
  · intro z hz
    have zz : ‖z‖=(n:ℝ)/2 := by simpa [Metric.mem_sphere] using hz
    obtain ⟨_,lo,hi,recip⟩ := geometry hn zz.le
    change 1/(8*(n:ℝ)) ≤ (w z)⁻¹.re at recip
    have bp : 0<1/(8*(n:ℝ)) := by positivity
    have Gbound : ‖G ((w z)⁻¹)‖ ≤ (512*C)*(n:ℝ)^3 := by
      calc ‖G ((w z)⁻¹)‖ ≤ C/((w z)⁻¹.re)^3 := bound _ (bp.trans_le recip)
           _ ≤ C/(1/(8*(n:ℝ)))^3 := div_le_div_of_nonneg_left hC (pow_pos bp _) (pow_le_pow_left₀ bp.le recip _)
           _ = _ := by field_simp; ring
    have n3 : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 3)
    have w2 : ‖w z‖^2 ≤ 4*(n:ℝ)^3 := by
      have bnd := pow_le_pow_left₀ (norm_nonneg _) hi 2
      change ‖w z‖^2 ≤ (2*(n:ℝ))^2 at bnd
      nlinarith only [bnd,n3]
    have single (j:Fin k) : ‖b j*((w z)⁻¹)^a j‖ ≤ (‖b j‖*Real.exp (Real.pi*|(a j).im|))*(4*(n:ℝ)^3) := by
      rw [norm_mul]
      calc _ ≤ ‖b j‖*(‖w z‖^2*Real.exp (Real.pi*|(a j).im|)) := mul_le_mul_of_nonneg_left (polar_bound (ha j) lo) (norm_nonneg _)
           _ ≤ ‖b j‖*((4*(n:ℝ)^3)*Real.exp (Real.pi*|(a j).im|)) := mul_le_mul_of_nonneg_left
             (mul_le_mul_of_nonneg_right w2 (Real.exp_pos _).le) (norm_nonneg _)
           _ = _ := by ring
    have sumB := (norm_sum_le univ (fun j => b j*((w z)⁻¹)^a j)).trans (sum_le_sum (fun j _ => single j))
    rw [←Finset.sum_mul] at sumB
    change _ ≤ P*(4*(n:ℝ)^3) at sumB
    calc ‖f z‖ ≤ ‖G ((w z)⁻¹)‖+‖∑ j,b j*((w z)⁻¹)^a j‖ := norm_sub_le _ _
         _ ≤ (512*C)*(n:ℝ)^3 + P*(4*(n:ℝ)^3) := add_le_add Gbound sumB
         _ = _ := by ring
  · intro t _
    simp [f,w]

end BSDReciprocalDisks

namespace BSDThetaRegular
open MeasureTheory Finset BSDComplexKernel BSDSampledPolynomials
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4

theorem weight_integrable (m:ℕ) : Integrable (W m) := by
  let g:ℝ→ℝ := fun v => Real.exp (3*v)*Real.exp (-Real.exp v)
  have hg : Integrable g := integrable_rexp_mul_exp_neg_exp (by norm_num : 0<(3:ℝ))
  have heq (u:Fin m→ℝ) : (∏ i,g (u i))=W m u := by
    simp only [g,W,B,←Real.exp_add,←Real.exp_sum,sum_add_distrib,←Finset.mul_sum,sum_neg_distrib,sub_eq_add_neg]
  rw [←funext heq]
  exact Integrable.fintype_prod (f:=fun _ x => g x) (fun _ => hg)

theorem real_theta (m:ℕ) (a:ℕ→ℂ) (x:ℝ) : theta m a (x:ℂ)=
    ∑' n:ℕ,a n*((∫ u:Fin m→ℝ,Real.exp (-((n:ℝ)*x*Real.exp (-(∑ i,u i))+∑ i,Real.exp (u i)))):ℝ) := by
  unfold theta
  apply tsum_congr
  intro n
  have e : (n:ℂ)*(x:ℂ)=((n:ℝ)*x:ℝ) := by push_cast; rfl
  rw [e,ker_real]

theorem regular (K:Type) [Field K] [NumberField K] (E:WeierstrassCurve K) (m:ℕ)
    {k:ℕ} (b a:Fin k→ℂ) (ha:∀j,-(3/2:ℝ) ≤ (a j).re) :
    DiskBound (fun t:ℝ =>
      (∑' n:ℕ,(E.LFunction n:ℂ)*((∫ u:Fin m→ℝ,Real.exp (-((n:ℝ)*t⁻¹*
        Real.exp (-(∑ i,u i))+∑ i,Real.exp (u i)))):ℝ)) - ∑ j,b j*((t⁻¹:ℝ):ℂ)^a j) := by
  let coeff := fun n:ℕ => (E.LFunction n:ℂ)
  have zero : coeff 0=0 := by dsimp [coeff]; rw [ArithmeticFunction.map_zero,Int.cast_zero]
  have hs : Summable (fun n:ℕ => ‖coeff n‖/(n:ℝ)^3) := lFunction_summable_three K E
  have integrable := weight_integrable m
  obtain ⟨C,hC,bound⟩ := theta_bound integrable coeff zero hs
  have result := BSDReciprocalDisks.reciprocal_disk (fun _ hr => theta_diff integrable coeff zero hs hr)
    hC bound b a ha
  simpa only [←Complex.ofReal_inv,real_theta,coeff] using result

end BSDThetaRegular

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1.H3 := by
  intro K _ _ _ _ _ A B
  dsimp only
  intro _ k b a ha
  exact BSDThetaRegular.regular K _ _ b a ha
