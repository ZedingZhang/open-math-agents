import OMAReductions.R_oeis_a364969_R1_H2_R2

-- Credit: @ZedingZhang

/-!
A first odd 2 after 31 would require a new odd label j at the preceding odd
position t. Its lookup a(j) would have to exceed both sources' common
coverage min(C_1(t), C_2(t)). Each even occurrence of source 1 or 2 emits
its inclusive rank at the next position, yielding two distinct witnesses
for every covered rank above 10. Small ranks are twice present by index 73.
The unproved part is a count inequality at first discoveries of odd labels.
-/

namespace OMA.R_oeis_a364969_R1_H2_R2_H2_R1
open OMA.S_oeis_a364969 OMA.R_oeis_a364969_R1_H2_R2

theorem count_mono (x : ℕ) {i j : ℕ} (h : i ≤ j) :
    (pre i).count x ≤ (pre j).count x := by
  have mono : Monotone (fun n => (pre n).count x) :=
    monotone_nat_of_le_succ fun m => by
      change (pre m).count x ≤ (pre (m+1)).count x
      rw [cnt_succ]; omega
  exact mono h

theorem two_visits {x i j t : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t)
    (vi : a i = x) (vj : a j = x) : 2 ≤ (pre t).count x := by
  obtain ⟨m,rfl⟩ : ∃ m, j=m+1 := ⟨j-1, by omega⟩
  have hp : 0 < (pre m).count x := List.count_pos_iff.mpr (vi ▸ mem_pre hi (by omega))
  have h := count_mono x hjt
  have hs := cnt_succ m x
  rw [if_pos vj] at hs
  change (pre (m+1)).count x = (pre m).count x + 1 at hs
  omega

theorem odd_ge_two {n : ℕ} (hn : 3 ≤ n) (ho : n%2 ≠ 0) : 2 ≤ a n := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2, by omega⟩
  obtain ⟨lo,hi⟩ := bounds m (by omega)
  have he := even_step (m := m) (by omega) (by omega) lo hi
  rw [odd_step (m := m+1) (by omega) ho]
  exact two_visits lo (by omega) le_rfl he.symm rfl

set_option maxRecDepth 100000 in
private theorem prefix_certificate : ∀ i : Fin 75,
    31 < i.val → i.val%2 ≠ 0 → (pre 74).getD (i.val-1) 0 ≠ 2 := by decide +kernel

theorem finite_check {n : ℕ} (hn : 31 < n) (h74 : n ≤ 74) (ho : n%2 ≠ 0) :
    a n ≠ 2 := by
  have h := prefix_certificate ⟨n,by omega⟩ hn ho
  change (pre 74).getD (n-1) 0 ≠ 2 at h
  rwa [getD_pre (by omega), show n-1+1=n by omega] at h

/-- Every lookup label is at most half its position, rounded up. -/
def H1 : Prop := ∀ j : ℕ, a j ≤ (j+1)/2

/-- Before a first late odd return, two frequent sources exclude small lookup values. -/
def H2 : Prop := ∀ t : ℕ, 73 ≤ t → t%2 ≠ 0 →
    (∀ i, 31 < i → i ≤ t → i%2 ≠ 0 → a i ≠ 2) → a (t+2)=2 →
    (a t)%2 ≠ 0 ∧ (∀ i, 1 ≤ i → i < t → a i ≠ a t) ∧
      min ((pre t).count 1) ((pre t).count 2) < a (a t)

/-- At a first discovery of an odd label, both source counts have reached its half. -/
def H3 : Prop := ∀ t : ℕ, 73 ≤ t → t%2 ≠ 0 → (a t)%2 ≠ 0 →
    (∀ i, 1 ≤ i → i < t → a i ≠ a t) →
    (a t+1)/2 ≤ min ((pre t).count 1) ((pre t).count 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a364969_R1_H2_R2.H2 := by
  intro half block cover n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho bad
    by_cases early : n ≤ 74
    · exact finite_check hn early ho bad
    let t := n-2
    have back : t+2=n := by dsimp [t]; omega
    have ht : 73 ≤ t := by omega
    have to' : t%2 ≠ 0 := by omega
    have before : ∀ i, 31 < i → i ≤ t → i%2 ≠ 0 → a i ≠ 2 :=
      fun i lo hi odd => ih i (by omega) lo odd
    obtain ⟨jo,first,gap⟩ := block t ht to' before (back ▸ bad)
    exact (Nat.not_lt_of_ge ((half (a t)).trans (cover t ht to' jo first))) gap

end OMA.R_oeis_a364969_R1_H2_R2_H2_R1
