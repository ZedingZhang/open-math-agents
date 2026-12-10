import OMAReductions.R_OeisA117027_conjecture_R2

-- Credit: @ZedingZhang

namespace PrimeBlockDyadic
open Filter
open scoped Topology

/-- A sequence of counts with increments zero or one has density b precisely
when its density in every moving dyadic shell [n,2n) tends to b. -/
theorem shell_iff (f:ℕ→ℕ) (step:∀n,f n ≤ f (n+1) ∧ f (n+1) ≤ f n+1)
    (b:ℝ) (b0:0 ≤ b) (b1:b ≤ 1) :
    Tendsto (fun n:ℕ=>((f (2*n):ℝ)-f n)/n) atTop (𝓝 b) ↔
      Tendsto (fun n:ℕ=>(f n:ℝ)/n) atTop (𝓝 b) := by
  constructor
  · intro shell
    have growth (d:ℝ) (hd:0<d) : ∃M:ℝ,0 ≤ M ∧ ∀n:ℕ,|(f n:ℝ)-b*n| ≤ M+d*n := by
      obtain ⟨K,hK⟩ := (Metric.tendsto_atTop.mp shell) (d/2) (by positivity)
      obtain ⟨U,hU⟩ := exists_nat_gt (2/d)
      let T:=max 1 (max K U)
      let M:ℝ := ∑ i ∈ Finset.range (2*T+2), |(f i:ℝ)-b*i|
      have m0 : 0 ≤ M := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      refine ⟨M,m0,?_⟩
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        by_cases small:n<2*T+2
        · have v : |(f n:ℝ)-b*n| ≤ M :=
            Finset.single_le_sum (fun i (_:i∈Finset.range (2*T+2)) => abs_nonneg ((f i:ℝ)-b*i))
              (Finset.mem_range.mpr small)
          exact v.trans (le_add_of_nonneg_right (by positivity))
        · let k:=n/2
          have kn : k<n := by dsimp [k,T] at *; omega
          have kK : K ≤ k := by dsimp [k,T] at *; omega
          have kU : U ≤ k := by dsimp [k,T] at *; omega
          have kp : 0 < k := by dsimp [k,T] at *; omega
          have kp' : (0:ℝ)<k := by exact_mod_cast kp
          have ku : 2/d ≤ (k:ℝ) := hU.le.trans (by exact_mod_cast kU)
          have slack : 2 ≤ d*k := by have := (div_le_iff₀ hd).mp ku; linarith
          have close := hK k kK
          rw [Real.dist_eq] at close
          have err : |(f (2*k):ℝ)-f k-b*k| ≤ d/2*k := by
            rw [div_sub' kp'.ne',mul_comm (k:ℝ) b,abs_div,abs_of_pos kp'] at close
            exact ((div_lt_iff₀ kp').mp close).le
          have prev := ih k kn
          have even_bound : |(f (2*k):ℝ)-b*(2*k)| ≤ (M+d*k)+d/2*k := by
            calc
              _ = |((f k:ℝ)-b*k) + ((f (2*k):ℝ)-f k-b*k)| := by congr 1; ring
              _ ≤ _ := (abs_add_le _ _).trans (add_le_add prev err)
          rcases (show n=2*k ∨ n=2*k+1 by dsimp [k]; omega) with eq|eq
          · rw [eq,Nat.cast_mul,Nat.cast_ofNat]
            linarith [mul_nonneg hd.le kp'.le]
          · have jump := step (2*k)
            have lo : (f (2*k):ℝ) ≤ f (2*k+1) := by exact_mod_cast jump.1
            have hi : (f (2*k+1):ℝ) ≤ f (2*k)+1 := by exact_mod_cast jump.2
            have unit : |(f (2*k+1):ℝ)-f (2*k)-b| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
            rw [eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
            calc
              _ = |((f (2*k):ℝ)-b*(2*k))+((f (2*k+1):ℝ)-f (2*k)-b)| := by congr 1; ring
              _ ≤ ((M+d*k)+d/2*k)+1 := (abs_add_le _ _).trans (add_le_add even_bound unit)
              _ ≤ _ := by linarith
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M,_,bound⟩ := growth (ε/2) (by positivity)
    obtain ⟨k,hk⟩ := exists_nat_gt (2*M/ε)
    refine ⟨max 1 k,?_⟩
    intro n hn
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have mn : 2*M/ε < (n:ℝ) := hk.trans_le (by exact_mod_cast (show k ≤ n by omega))
    have sm := (div_lt_iff₀ hε).mp mn
    rw [Real.dist_eq,div_sub' np.ne',mul_comm (n:ℝ) b,abs_div,abs_of_pos np,div_lt_iff₀ np]
    linarith [bound n]
  · intro full
    have cofinal : Tendsto (fun n:ℕ=>2*n) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b,by intro n hn; omega⟩)
    have lim := ((tendsto_const_nhds (x:= (2:ℝ))).mul (full.comp cofinal)).sub full
    have bv : (2:ℝ)*b-b=b := by ring
    rw [bv] at lim
    apply lim.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    change 2*((f (2*n):ℝ)/(↑(2*n):ℝ))-f n/n=((f (2*n):ℝ)-f n)/n
    push_cast
    field_simp

end PrimeBlockDyadic

theorem OMA.solution : OMA.R_OeisA117027_conjecture_R2.H2 := by
  exact PrimeBlockDyadic.shell_iff
