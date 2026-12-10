import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1

-- Credit: @ZedingZhang

namespace BSDSampledPolynomials
open Finset Polynomial

/-- Extrapolation within the first interval from equally spaced samples.
The bound is deliberately elementary and continues to hold for complex
polynomials and complex sample values. -/
theorem polynomial_samples (P : ℂ[X]) (m : ℕ) (hm : 1 ≤ m) (deg : P.degree < (m:ℕ))
    {M x : ℝ} (hM : 0 ≤ M) (hx : x∈Set.Icc (0:ℝ) 1)
    (samples : ∀ j< m,‖P.eval (j:ℂ)‖ ≤ M) : ‖P.eval (x:ℂ)‖ ≤ (m:ℝ)^(m+1)*M := by
  classical
  let s := range m
  let v (j:ℕ) := (j:ℂ)
  have inj : Set.InjOn v (s:Set ℕ) := by
    intro i _ j _ h
    change (i:ℂ)=(j:ℂ) at h
    exact_mod_cast h
  have small : P.degree < s.card := by simpa [s] using deg
  have interp := Lagrange.eq_interpolate inj small
  have sep {i j:ℕ} (ne:i≠j) : 1 ≤ ‖v i-v j‖ := by
    change 1 ≤ ‖((i:ℝ):ℂ)-(j:ℝ)‖
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    rcases lt_or_gt_of_ne ne with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast e.le) : (i:ℝ)-j ≤ 0)]
      have : (i:ℝ)+1 ≤ j := by exact_mod_cast e
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast e.le))]
      have : (j:ℝ)+1 ≤ i := by exact_mod_cast e
      linarith
  have basis_bound (i:ℕ) (hi:i∈s) : ‖(Lagrange.basis s v i).eval (x:ℂ)‖ ≤ (m:ℝ)^m := by
    rw [Lagrange.basis,Polynomial.eval_prod,norm_prod]
    have bound (j:ℕ) (hj:j∈s.erase i) :
        ‖(Lagrange.basisDivisor (v i) (v j)).eval (x:ℂ)‖ ≤ m := by
      obtain ⟨ne,js⟩ := mem_erase.mp hj
      have jlt : j< m := mem_range.mp js
      have jle : (j:ℝ) ≤ m := by exact_mod_cast jlt.le
      have mle : (1:ℝ) ≤ m := by exact_mod_cast hm
      have dist : ‖(x:ℂ)-v j‖ ≤ m := by
        change ‖(x:ℂ)-(j:ℝ)‖ ≤ m
        rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
        exact ⟨by linarith [hx.1],by linarith [hx.2,show (0:ℝ) ≤ j by positivity]⟩
      simp only [Lagrange.basisDivisor,eval_mul,eval_sub,eval_X,eval_C,norm_mul,norm_inv]
      calc ‖v i-v j‖⁻¹*‖(x:ℂ)-v j‖ ≤ 1*‖(x:ℂ)-v j‖ :=
             mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (sep ne.symm)) (norm_nonneg _)
           _ ≤ _ := by simpa only [one_mul] using dist
    calc ∏ j∈s.erase i,‖(Lagrange.basisDivisor (v i) (v j)).eval (x:ℂ)‖
 ≤ ∏ _j∈s.erase i,(m:ℝ) := prod_le_prod (fun _ _ => norm_nonneg _) bound
         _ = (m:ℝ)^(s.erase i).card := prod_const _
         _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hm) (by simp [s,card_erase_of_mem hi])
  calc ‖P.eval (x:ℂ)‖ = ‖(Lagrange.interpolate s v (fun j => P.eval (v j))).eval (x:ℂ)‖ :=
         congrArg (fun Q:ℂ[X] => ‖Q.eval (x:ℂ)‖) interp
       _ ≤ ∑ j∈s,M*(m:ℝ)^m := by
         rw [Lagrange.interpolate_apply,eval_finsetSum]
         apply (norm_sum_le _ _).trans
         apply sum_le_sum
         intro j hj
         rw [eval_mul,eval_C,norm_mul]
         exact mul_le_mul (samples _ (mem_range.mp hj)) (basis_bound j hj) (norm_nonneg _) hM
       _ = _ := by simp [s,pow_succ]; ring

/-- If a polynomial approximates F on the sample nodes and the first
real interval, sample errors and polynomial errors combine explicitly. -/
theorem sample_transfer (F : ℝ→ℂ) (P : ℂ[X]) (m : ℕ) (hm : 1 ≤ m) (deg : P.degree < (m:ℕ))
    {B E x : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hx:x∈Set.Icc (0:ℝ) 1)
    (near : ‖F x-P.eval (x:ℂ)‖ ≤ E)
    (at_nodes : ∀ j< m, ‖F j-P.eval (j:ℂ)‖ ≤ E)
    (samples : ∀ j< m, ‖F j‖ ≤ B) : ‖F x‖ ≤ E+(m:ℝ)^(m+1)*(B+E) := by
  have c := polynomial_samples P m hm deg (add_nonneg hB hE) hx (fun j hj => by
    calc ‖P.eval (j:ℂ)‖ ≤ ‖F j‖+‖F j-P.eval (j:ℂ)‖ := by
           simpa using norm_sub_le (F j) (F j-P.eval (j:ℂ))
         _ ≤ _ := add_le_add (samples j hj) (at_nodes j hj))
  calc ‖F x‖ ≤ ‖F x-P.eval (x:ℂ)‖+‖P.eval (x:ℂ)‖ := by
         simpa using norm_add_le (F x-P.eval (x:ℂ)) (P.eval (x:ℂ))
       _ ≤ _ := add_le_add near c

end BSDSampledPolynomials

namespace BSDSampledPolynomials
open Filter Asymptotics Real Polynomial
open scoped Topology

/-- Polynomial approximation on unit-spaced nodes inside a much larger disk. -/
def BlockApprox (F:ℝ→ℂ) : Prop :=
  ∃ q₀ : ℕ, ∀ q ≥ q₀, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ n : ℕ, k^q ≤ n → n ≤ (k+1)^q →
    ∃ P : ℂ[X], P.degree < (k:ℕ) ∧ ∀ t∈Set.Icc (0:ℝ) k,
      ‖F (n+t)-P.eval (t:ℂ)‖ ≤ (1/(k:ℝ))^(3*k)

/-- A stretched-exponential bound expressed only at positive integer arguments. -/
def IntegerFlat (F:ℝ→ℂ) : Prop :=
  ∃ h k₀ : ℕ, ∀ k ≥ k₀, ∀ n ≥ k^h, ‖F n‖ ≤ (1/(k:ℝ))^(3*k)

theorem loss {k:ℕ} (hk : 2 ≤ k) :
    (1/(k:ℝ))^(3*k)+(k:ℝ)^(k+1)*((1/(k:ℝ))^(3*k)+(1/(k:ℝ))^(3*k))
    ≤ 3*(1/(2:ℝ))^k := by
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have kp : 0 < (k:ℝ) := by linarith
  have s : (k:ℝ)^(k+1)*(1/(k:ℝ))^(3*k) ≤ 1/(k:ℝ)^k := by
    rw [one_div_pow,mul_one_div]
    apply (div_le_div_iff₀ (pow_pos kp _) (pow_pos kp _)).mpr
    rw [one_mul,←pow_add]
    apply pow_le_pow_right₀ k1
    omega
  have t : 1/(k:ℝ)^k ≤ (1/(2:ℝ))^k := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) _)
  have sm := s.trans t
  have f : (1/(k:ℝ))^(3*k) ≤ (k:ℝ)^(k+1)*(1/(k:ℝ))^(3*k) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ k1)
  linarith only [sm,f]

theorem real_flat (F:ℝ→ℂ) (approx : BlockApprox F) (sample : IntegerFlat F) :
    ∃ c α:ℝ,0<c ∧ 0<α ∧ F =O[atTop] (fun t:ℝ => Real.exp (-c*t^α)) := by
  obtain ⟨q₀,block⟩ := approx
  obtain ⟨h,n₀,data⟩ := sample
  let q := max 1 (max q₀ h)
  have qpos : 0<q := by dsimp [q]; omega
  have hq : h ≤ q := by dsimp [q]; omega
  obtain ⟨k₀,poly⟩ := block q (by dsimp [q]; omega)
  let L := max 2 (max n₀ k₀)
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0<L by dsimp [L]; omega)
  have lg := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨Real.log 2,1/(q:ℝ),lg,by positivity,Asymptotics.IsBigO.of_bound 6 ?_⟩
  filter_upwards [eventually_ge_atTop ((L:ℝ)^q)] with t ht
  have tp : 0<t := lt_of_lt_of_le (pow_pos lp _) ht
  let s := t^(1/(q:ℝ))
  have sp : 0<s := Real.rpow_pos_of_pos tp _
  have sq : s^q=t := by
    dsimp [s]
    rw [←Real.rpow_natCast,←Real.rpow_mul tp.le,one_div_mul_cancel (by positivity),Real.rpow_one]
  have Ls : (L:ℝ) ≤ s := by
    by_contra! j
    have j' := pow_lt_pow_left₀ j sp.le qpos.ne'
    linarith only [sq,j',ht]
  let k := ⌊s⌋₊
  let n := ⌊t⌋₊
  have Lk : L ≤ k := Nat.le_floor Ls
  have k2 : 2 ≤ k := by dsimp [L] at Lk; omega
  have k1 : 1 ≤ k := by omega
  have kn : n₀ ≤ k := by dsimp [L] at Lk; omega
  have kk : k₀ ≤ k := by dsimp [L] at Lk; omega
  have ks : (k:ℝ) ≤ s := Nat.floor_le sp.le
  have sk : s<(k:ℝ)+1 := Nat.lt_floor_add_one s
  have nt : (n:ℝ) ≤ t := Nat.floor_le tp.le
  have tn : t<(n:ℝ)+1 := Nat.lt_floor_add_one t
  have kq : k^q ≤ n := Nat.le_floor (by
    rw [Nat.cast_pow,←sq]
    exact pow_le_pow_left₀ (by positivity) ks _)
  have nq : n ≤ (k+1)^q := by
    have hpow := pow_le_pow_left₀ sp.le sk.le q
    rw [sq] at hpow
    exact_mod_cast nt.trans hpow
  obtain ⟨P,deg,ap⟩ := poly k kk n kq nq
  have z : t-n∈Set.Icc (0:ℝ) 1 := ⟨by linarith only [nt],by linarith only [tn]⟩
  let E := (1/(k:ℝ))^(3*k)
  have Epos : 0 ≤ E := by dsimp [E]; positivity
  have near := ap (t-n) ⟨z.1,z.2.trans (by exact_mod_cast k1)⟩
  have node (j:ℕ) (hj:j<k) : ‖F ((n:ℝ)+j)-P.eval (j:ℂ)‖ ≤ E := by
    simpa [E] using ap (j:ℝ) ⟨by positivity,by exact_mod_cast hj.le⟩
  have samples (j:ℕ) (_hj:j<k) : ‖F ((n:ℝ)+j)‖ ≤ E := by
    have kh : k^h ≤ n+j := (pow_le_pow_right₀ k1 hq).trans (by omega)
    simpa only [Nat.cast_add] using data k kn (n+j) kh
  have flat := sample_transfer (fun u => F ((n:ℝ)+u)) P k k1 deg Epos Epos z near node samples
  rw [add_sub_cancel] at flat
  have small : ‖F t‖ ≤ 3*(1/(2:ℝ))^k := flat.trans (loss k2)
  have scalar : (1/(2:ℝ))^k ≤ 2*Real.exp (-Real.log 2*s) := by
    calc (1/(2:ℝ))^k = Real.exp ((k:ℝ)*(-Real.log 2)) := by
           rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num)]
           norm_num
         _ ≤ Real.exp (Real.log 2+ -Real.log 2*s) := by
           apply Real.exp_le_exp.mpr
           nlinarith only [mul_le_mul_of_nonneg_left sk.le lg.le]
         _ = _ := by rw [Real.exp_add,Real.exp_log (by norm_num)]
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  change ‖F t‖ ≤ 6*Real.exp (-Real.log 2*s)
  linarith only [small,scalar]

end BSDSampledPolynomials

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R4_H4_R1.H1 := by
  exact BSDSampledPolynomials.real_flat
