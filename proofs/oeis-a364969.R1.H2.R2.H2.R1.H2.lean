import OMAReductions.R_oeis_a364969_R1_H2_R2_H2_R1

-- Credit: @ZedingZhang

/-! A first late odd 2 requires a new odd index with a unique uncovered lookup value. -/
namespace LookupObstruction

open OMA.S_oeis_a364969 OMA.R_oeis_a364969_R1_H2_R2 OMA.R_oeis_a364969_R1_H2_R2_H2_R1

abbrev C (x m : ℕ) := (pre m).count x

theorem odd_ancestor {i : ℕ} (hi : 1 ≤ i) :
    ∃ u, 1 ≤ u ∧ u ≤ i ∧ u%2 ≠ 0 ∧ a u = a i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases ho : i%2 ≠ 0
    · exact ⟨i,hi,le_rfl,ho,rfl⟩
    obtain ⟨m,rfl⟩ : ∃ m, i=m+1 := ⟨i-1, by omega⟩
    obtain ⟨lo,hi'⟩ := bounds m (by omega)
    have hstep := even_step (m := m) (by omega) (by omega) lo hi'
    obtain ⟨u,h1,h2,h3,h4⟩ := ih (a m) (by omega) lo
    exact ⟨u,h1,by omega,h3,h4.trans hstep.symm⟩

theorem lookup_obstruction {t : ℕ} (ht : 1 ≤ t) (ho : t%2 ≠ 0)
    (hbad : a (t+2)=2) :
    (a t)%2 ≠ 0 ∧ (∀ i, 1 ≤ i → i < t → a i ≠ a t) ∧
      C (a (a t)) t = 1 ∧
      (∀ i, 1 ≤ i → i ≤ t → a i = a (a t) → i = a t) := by
  obtain ⟨jp,jt⟩ := bounds t ht
  have lookup := even_step ht (show (t+1)%2=0 by omega) jp jt
  have hr := odd_step (m := t+1) (by omega) (by omega)
  have hs := cnt_succ t (a (a t))
  rw [if_pos lookup] at hs
  rw [lookup] at hr
  have total : (pre (t+1)).count (a (a t)) = 2 := hr.symm.trans hbad
  rw [hs] at total
  have single : C (a (a t)) t = 1 := Nat.succ.inj total
  have unique : ∀ i, 1 ≤ i → i ≤ t → a i = a (a t) → i = a t := by
    intro i hip hit hv
    rcases lt_trichotomy i (a t) with h|h|h
    · have hh : 2 ≤ C (a (a t)) t := two_visits hip h jt hv rfl
      omega
    · exact h
    · have hh : 2 ≤ C (a (a t)) t := two_visits jp h hit rfl hv
      omega
  obtain ⟨u,up,uj,uo,uv⟩ := odd_ancestor jp
  have uj' := unique u up (uj.trans jt) uv
  refine ⟨by rwa [← uj'], ?_, single, unique⟩
  intro i hip hit hv
  obtain ⟨v,vp,vi,vo,vval⟩ := odd_ancestor hip
  obtain ⟨alo,ahi⟩ := bounds v vp
  have vx := even_step vp (show (v+1)%2=0 by omega) alo ahi
  have vj := vval.trans hv
  have jv : a t ≤ v := vj ▸ ahi
  rw [vj] at vx
  have := unique (v+1) (by omega) (by omega) vx
  omega

theorem rank_output {x y t : ℕ} (small : C x 31 < y) (reach : y ≤ C x t)
    (ho : t%2 ≠ 0)
    (no_odd : ∀ i, 31 < i → i ≤ t → i%2 ≠ 0 → a i ≠ x) :
    ∃ i, 1 ≤ i ∧ i < t ∧ a i = x ∧ a (i+1) = y := by
  classical
  let hex : ∃ i, y ≤ C x i := ⟨t,reach⟩
  let i := Nat.find hex
  have hit : i ≤ t := Nat.find_min' hex reach
  have hy : y ≤ C x i := Nat.find_spec hex
  have hil : 31 < i := by
    by_contra! hil
    have hm : C x i ≤ C x 31 := count_mono x hil
    omega
  obtain ⟨k,hk⟩ : ∃ k, i=k+1 := ⟨i-1,by omega⟩
  have hprev : C x k < y := Nat.lt_of_not_ge (Nat.find_min hex (show k < i by omega))
  have step : C x i = C x k + if a i = x then 1 else 0 := hk ▸ cnt_succ k x
  have vx : a i = x := by
    by_contra hv
    rw [if_neg hv] at step
    omega
  rw [if_pos vx] at step
  have hiy : C x i = y := by omega
  have hieven : i%2=0 := by
    by_contra he
    exact no_odd i hil hit he vx
  refine ⟨i,by omega,by omega,vx,?_⟩
  rw [odd_step (m := i) (by omega) (by omega),vx]
  exact hiy

set_option maxRecDepth 100000 in
private theorem ten_covered :
    ∀ x : Fin 11, 1 ≤ x.val → 2 ≤ C x.val 73 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem seed_counts : C 1 31 = 7 ∧ C 2 31 = 10 := by decide +kernel

theorem obstruction {t : ℕ} (ht : 73 ≤ t) (ho : t%2 ≠ 0)
    (before : ∀ i, 31 < i → i ≤ t → i%2 ≠ 0 → a i ≠ 2)
    (bad : a (t+2)=2) :
    (a t)%2 ≠ 0 ∧ (∀ i, 1 ≤ i → i < t → a i ≠ a t) ∧
      min (C 1 t) (C 2 t) < a (a t) := by
  obtain ⟨jodd,jnew,single,unique⟩ := lookup_obstruction (by omega) ho bad
  refine ⟨jodd,jnew,?_⟩
  let y := a (a t)
  have yp := (bounds (a t) (bounds t (by omega)).1).1
  have large : 10 < y := by
    by_contra! small
    have hsmall := ten_covered ⟨y,by omega⟩ yp
    change 2 ≤ C y 73 at hsmall
    have hm : C y 73 ≤ C y t := count_mono y ht
    change C y t = 1 at single
    omega
  by_contra! hy
  change y ≤ min (C 1 t) (C 2 t) at hy
  have hones : ∀ i, 31 < i → i ≤ t → i%2 ≠ 0 → a i ≠ 1 := by
    intro i hi _ oi
    have := odd_ge_two (by omega : 3 ≤ i) oi
    omega
  obtain ⟨i,ip,it,ix,iy⟩ := rank_output (x:=1) (by have := seed_counts.1; omega)
    (le_trans hy (min_le_left _ _)) ho hones
  obtain ⟨k,kp,kt,kx,ky⟩ := rank_output (x:=2) (by have := seed_counts.2; omega)
    (le_trans hy (min_le_right _ _)) ho before
  have ui := unique (i+1) (by omega) (by omega) iy
  have uk := unique (k+1) (by omega) (by omega) ky
  have eq : i=k := by omega
  rw [eq,kx] at ix
  contradiction

end LookupObstruction

theorem OMA.solution : OMA.R_oeis_a364969_R1_H2_R2_H2_R1.H2 := fun _ ht ho => LookupObstruction.obstruction ht ho
