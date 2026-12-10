import FormalConjectures.OEIS.«117027»
import Mathlib

/-!
# Moving dyadic shells of relative prime gaps in A117027

The two ratios p₄/p₃ and p₂/p₁ give the exact negative-sign comparison,
including the quartets where absolute outer-gap comparisons disagree.
Hypothesis H2 recovers a global sign density from windows [n,2n), with an
error of at most one count at the odd endpoint. The only arithmetic limit
left is the local excess of falling over rising relative gaps in the
prescribed rank phase. Its numerical interval and the original are equivalent.
-/
-- Credit: @ZedingZhang
namespace OMA.R_OeisA117027_conjecture_R2
open Filter OeisA117027
open scoped Topology

/-- Exact comparison and absence of zero determinants in prime quartets. -/
def H1 : Prop :=
  let q:=fun i:ℕ=>(Nat.nth Nat.Prime i:ℚ)
  ∀n:ℕ,negativeCount n=(List.range n).countP
    (fun j=>decide (q (4*j+3)/q (4*j+2)<q (4*j+1)/q (4*j))) ∧
    positiveCount n+negativeCount n=n

/-- Dyadic inversion for any count with increments zero or one. -/
def H2 : Prop := ∀f:ℕ→ℕ,(∀n,f n ≤ f (n+1) ∧ f (n+1) ≤ f n+1) →
  ∀b:ℝ,0 ≤ b → b ≤ 1 →
    (Tendsto (fun n:ℕ=>((f (2*n):ℝ)-f n)/n) atTop (𝓝 b) ↔
      Tendsto (fun n:ℕ=>(f n:ℝ)/n) atTop (𝓝 b))

/-- Excess of relative outer-gap descents over ascents on the moving
window of block ranks [n,2n). A descent uses the actual index phase. -/
def H3 : Prop :=
  let q:=fun i:ℕ=>(Nat.nth Nat.Prime i:ℚ)
  let B:=fun n:ℕ=>(List.range n).countP
    (fun j=>decide (q (4*j+3)/q (4*j+2)<q (4*j+1)/q (4*j)))
  ∃t:ℝ,1/19<t ∧ t<1/9 ∧
    Tendsto (fun n:ℕ=>2*(((B (2*n):ℝ)-B n)/n)-1) atTop (𝓝 t)

theorem count_step (n:ℕ) : negativeCount n ≤ negativeCount (n+1) ∧
    negativeCount (n+1) ≤ negativeCount n+1 := by
  unfold negativeCount
  rw [List.range_succ,List.countP_append]
  by_cases h:a (n+1)<0 <;> simp [h]

theorem count_pos (n:ℕ) (hn:1 ≤ n) : 0<negativeCount n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [negativeCount,List.range_succ,a_1]
  | succ n _ ih => exact ih.trans_le (count_step n).1

theorem ratio_forms (counts:H1) {n:ℕ} (hn:1 ≤ n) :
    (ratioSeq n=(1-(negativeCount n:ℝ)/n)/((negativeCount n:ℝ)/n)) ∧
      ((negativeCount n:ℝ)/n=1/(1+ratioSeq n)) := by
  have sub : (positiveCount n:ℝ)+negativeCount n=n := by exact_mod_cast (counts n).2
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have dn := count_pos n hn
  have dp : (0:ℝ)<negativeCount n := by exact_mod_cast dn
  rw [ratioSeq,if_neg dn.ne']
  have sumpos : 0<(negativeCount n:ℝ)+positiveCount n := by linarith
  constructor
  · field_simp
    nlinarith only [sub]
  · field_simp
    nlinarith only [sub]

theorem main : H1 → H2 → H3 → type_of% @OeisA117027.conjecture := by
  intro counts dyad window
  obtain ⟨t,lo,hi,localLimit⟩ := window
  let b:ℝ := (1+t)/2
  have lower : 10/19<b := by dsimp [b]; linarith
  have upper : b<5/9 := by dsimp [b]; linarith
  have bp : 0<b := by linarith
  have local' : Tendsto (fun n:ℕ=>((negativeCount (2*n):ℝ)-negativeCount n)/n) atTop (𝓝 b) := by
    have L := ((tendsto_const_nhds (x:=(1:ℝ))).add localLimit).div_const 2
    apply L.congr'
    filter_upwards with n
    rw [(counts (2*n)).1,(counts n).1]
    dsimp
    ring
  have density := (dyad negativeCount count_step b bp.le (by linarith)).mp local'
  refine ⟨(1-b)/b,?_,?_,?_⟩
  · apply (((tendsto_const_nhds (x:=(1:ℝ))).sub density).div density bp.ne').congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (ratio_forms counts hn).1.symm
  · apply (lt_div_iff₀ bp).mpr
    linarith
  · apply (div_lt_iff₀ bp).mpr
    linarith

/-- Conversely the proposed limit forces this same dyadic bias. -/
theorem converse (counts:H1) (dyad:H2) (h:type_of% @OeisA117027.conjecture) : H3 := by
  obtain ⟨L,limit,lo,hi⟩ := h
  have lp : 0<1+L := by linarith
  let b:ℝ := 1/(1+L)
  have lower : 10/19<b := (lt_div_iff₀ lp).mpr (by linarith)
  have upper : b<5/9 := (div_lt_iff₀ lp).mpr (by linarith)
  have density : Tendsto (fun n:ℕ=>(negativeCount n:ℝ)/n) atTop (𝓝 b) := by
    apply ((tendsto_const_nhds (x:=(1:ℝ))).div ((tendsto_const_nhds (x:=(1:ℝ))).add limit) lp.ne').congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (ratio_forms counts hn).2.symm
  have local' := (dyad negativeCount count_step b (by linarith) (by linarith)).mpr density
  refine ⟨2*b-1,by linarith,by linarith,?_⟩
  apply (((tendsto_const_nhds (x:=(2:ℝ))).mul local').sub (tendsto_const_nhds (x:=(1:ℝ)))).congr'
  filter_upwards with n
  rw [(counts (2*n)).1,(counts n).1]

end OMA.R_OeisA117027_conjecture_R2
