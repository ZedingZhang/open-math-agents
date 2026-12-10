import OMAReductions.R_oeis_a384336_R1_H2_R1

-- Credit: @ZedingZhang

/-! Recurrent sources with transient proper divisors and their simultaneous outputs. -/
namespace DivisorReturnSources
open Finset OMA.S_oeis_a384336 OMA.R_oeis_a384336_R1

abbrev C (v n:ℕ) := ((List.range n).map a).count v
def Rec (v:ℕ) : Prop := {i:ℕ | a i=v}.Infinite
def Source (v:ℕ) : Prop := 0<v ∧ Rec v ∧ ∀ d:ℕ,d∣v → d<v → ¬Rec d
def Terminal (r p:ℕ) : Prop := p.Prime ∧ 2<p ∧ (∃n,r ≤ C p n) ∧ ∀n,C p n ≤ r
def Emits (v:ℕ) : Prop := ∃ k:ℕ,∀ x ≥ k,∃ i:ℕ,a i=v ∧ a (i+1)=x

theorem count_mono (v:ℕ) {m n:ℕ} (h:m ≤ n) : C v m ≤ C v n := by
  induction n,h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => unfold C at *; rw [count_step]; omega

theorem count_as_card (v n:ℕ) : C v n=((range n).filter (fun i=>a i=v)).card := by
  induction n with
  | zero => simp [C]
  | succ n ih =>
    unfold C at *
    by_cases h:a n=v <;> simp [count_step,ih,range_add_one,filter_insert,h]

theorem transient_cut {d:ℕ} (hd:¬Rec d) : ∃ b:ℕ,∀i>b,a i≠d := by
  unfold Rec at hd
  rw [Set.infinite_iff_exists_gt] at hd
  push Not at hd
  obtain ⟨b,hb⟩ := hd
  exact ⟨b,fun i hi he => (not_le_of_gt hi) (hb i he)⟩

/-- The qth divisor visit of v, in the zero-based prefix convention of the parent. -/
theorem divisor_rank (v r n:ℕ) (hr:r<(((List.range n).map a).filter (fun t=>decide (t∣v))).length) :
    ∃ i, a i∣v ∧ (((List.range i).map a).filter (fun t=>decide (t∣v))).length=r := by
  -- This induction is the ranked_divisor argument of @thehalvo in parent R1.
  induction n with
  | zero => simp at hr
  | succ n ih =>
    by_cases he : r<(((List.range n).map a).filter (fun t=>decide (t∣v))).length
    · exact ih he
    · by_cases h:a n∣v
      · refine ⟨n,h,?_⟩
        simp [List.range_succ,h] at hr
        omega
      · simp [List.range_succ,h] at hr
        omega

theorem source_emits {v:ℕ} (hs:Source v) : Emits v := by
  obtain ⟨vp,hv,proper⟩ := hs
  have avoid (d:ℕ) (hd:d ≤ v) : ∃ N:ℕ,∀i>N,∀ j<d,j∣v → a i≠j := by
    induction d with
    | zero => exact ⟨0,by simp⟩
    | succ d ih =>
      obtain ⟨n,hn⟩ := ih (by omega)
      by_cases dvd:d∣v
      · obtain ⟨b,hb⟩ := transient_cut (proper d dvd (by omega))
        refine ⟨max n b,?_⟩
        intro i hi j hj hjv
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
        · exact hn i (by omega) j lt hjv
        · exact hb i (by omega)
      · refine ⟨n,?_⟩
        intro i hi j hj hjv
        have ne : j≠d := fun h => dvd (h ▸ hjv)
        exact hn i hi j (by omega) hjv
  obtain ⟨t,ht⟩ := avoid v le_rfl
  refine ⟨t+1,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := unbounded_count v hv (x+1)
  have total := List.count_le_length (a:=v) (l:=((List.range n).map a).filter (fun z=>decide (z∣v)))
  rw [List.count_filter (by simp)] at total
  obtain ⟨i,dvd,rank⟩ := divisor_rank v x n (by omega)
  have cap := List.length_filter_le (fun z=>decide (z∣v)) ((List.range i).map a)
  simp only [List.length_map,List.length_range,rank] at cap
  have eq : a i=v := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_dvd vp dvd) with lt|eq
    · exact False.elim (ht i (by omega) (a i) lt dvd rfl)
    · exact eq
  exact ⟨i,eq,by rw [successor_eq i (by omega),eq,rank]⟩

theorem simultaneous (s:Finset ℕ) {x:ℕ} (hit:∀v∈s,∃i,a i=v ∧ a (i+1)=x) :
    ∃ n,s.card ≤ C x n := by
  classical
  let f (v:ℕ) := if h:v∈s then (hit v h).choose else 0
  have before (v:ℕ) (hv:v∈s) : a (f v)=v := by simpa [f,hv] using (hit v hv).choose_spec.1
  have after (v:ℕ) (hv:v∈s) : a (f v+1)=x := by simpa [f,hv] using (hit v hv).choose_spec.2
  let n:=s.sup f+2
  refine ⟨n,?_⟩
  rw [count_as_card]
  apply Finset.card_le_card_of_injOn (fun v=>f v+1)
  · intro v hv
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [n]; have := Finset.le_sup (f:=f) hv; omega),after v hv⟩
  · intro i hi j hj eq
    change f i+1=f j+1 at eq
    have h : f i=f j := by omega
    exact (before i hi).symm.trans ((congrArg a h).trans (before j hj))

theorem capacity {r:ℕ} (bad:{p:ℕ | Terminal r p}.Infinite) (s:Finset ℕ)
    (hs:∀v∈s,Emits v) : s.card ≤ r := by
  classical
  let b (v:ℕ) := if h:v∈s then (hs v h).choose else 0
  obtain ⟨p,hp,large⟩ := bad.exists_gt (s.sup b)
  obtain ⟨n,hn⟩ := simultaneous s (x:=p) (by
    intro v hv
    have le := Finset.le_sup (f:=b) hv
    have beq : b v = (hs v hv).choose := by simp [b,hv]
    exact (hs v hv).choose_spec p (by omega))
  exact hn.trans (hp.2.2.2 n)

theorem source_subset_bound {r:ℕ} (bad:{p:ℕ | Terminal r p}.Infinite) (s:Finset ℕ)
    (hs:∀v∈s,Source v) : s.card ≤ r := capacity bad s (fun v hv => source_emits (hs v hv))

theorem source_finite {r:ℕ} (bad:{p:ℕ | Terminal r p}.Infinite) : {v:ℕ | Source v}.Finite := by
  by_contra inf
  obtain ⟨s,hs,hcard⟩ := Set.Infinite.exists_subset_card_eq inf (r+1)
  have bound := source_subset_bound bad s (fun v hv => hs hv)
  omega

theorem source_divides {x:ℕ} (hx:0<x) (rec:Rec x) : ∃d,Source d ∧ d∣x := by
  classical
  have ex : ∃d:ℕ,d∣x ∧ Rec d := ⟨x,dvd_refl _,rec⟩
  let d:=Nat.find ex
  have P : d∣x ∧ Rec d := Nat.find_spec ex
  have pos : 0<d := Nat.pos_of_dvd_of_pos P.1 hx
  exact ⟨d,⟨pos,P.2,fun t ht hd hr => Nat.find_min ex hd ⟨dvd_trans ht P.1,hr⟩⟩,P.1⟩

theorem early_transient {v:ℕ} (hv:v<3) : ¬Rec v := by
  intro rec
  obtain ⟨i,hv',large⟩ := rec.exists_gt 5
  have h : 3 ≤ C 1 (i-1) := (show 3 ≤ C 1 4 by decide).trans (count_mono 1 (by omega))
  have div := List.count_le_length (a:=1) (l:=((List.range (i-1)).map a).filter (fun t=>decide (t∣a (i-1))))
  rw [List.count_filter (by simp),←successor_eq _ (by omega),Nat.sub_add_cancel (by omega)] at div
  change a i=v at hv'
  change C 1 (i-1) ≤ a i at div
  omega

theorem small_recurrent {r:ℕ} (bad:{p:ℕ | Terminal r p}.Infinite) {m:ℕ} (lo:3 ≤ m) (hi:m ≤ r+2) : Rec m := by
  have enough : {p:ℕ | p.Prime ∧ 2<p ∧ ∃n,m-3<C p n}.Infinite := bad.mono (by
    intro p hp
    obtain ⟨pprime,podd,⟨n,hn⟩,_⟩ := hp
    exact ⟨pprime,podd,n,by omega⟩)
  have res := ranked_successor (m-3) enough
  rwa [Nat.sub_add_cancel lo] at res

theorem small_sources {r:ℕ} (hr:2 ≤ r) (bad:{p:ℕ | Terminal r p}.Infinite) : Source 3 ∧ Source 4 := by
  constructor
  · exact ⟨by decide,small_recurrent bad (by decide) (by omega),fun _ _ lt => early_transient lt⟩
  · refine ⟨by decide,small_recurrent bad (by decide) (by omega),?_⟩
    intro d hd lt
    interval_cases d <;> first | exact early_transient (by decide) | norm_num at hd

theorem cover {r:ℕ} (hr:2 ≤ r) (bad:{p:ℕ | Terminal r p}.Infinite) :
    ∃ s:Finset ℕ,s.card ≤ r ∧ 3∈s ∧ 4∈s ∧ (∀v,v∈s ↔ Source v) ∧
      (∀x,0<x → Rec x → ∃v∈s,v∣x) := by
  classical
  let s:Finset ℕ := (source_finite bad).toFinset
  have eq (v:ℕ) : v∈s ↔ Source v := Set.Finite.mem_toFinset _
  obtain ⟨h3,h4⟩ := small_sources hr bad
  refine ⟨s,source_subset_bound bad s (fun v hv => (eq v).mp hv),(eq 3).mpr h3,(eq 4).mpr h4,eq,?_⟩
  intro x hx hxr
  obtain ⟨v,hv,dvd⟩ := source_divides hx hxr
  exact ⟨v,(eq v).mpr hv,dvd⟩

theorem double_cover (bad:{p:ℕ | Terminal 2 p}.Infinite) {x:ℕ} (hx:0<x) (rec:Rec x) :
    3∣x ∨ 4∣x := by
  classical
  obtain ⟨s,size,h3,h4,_,cov⟩ := cover (by decide : 2 ≤ 2) bad
  have sub : ({3,4}:Finset ℕ)⊆s := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact h3
    · exact h4
  have eq : ({3,4}:Finset ℕ)=s := Finset.eq_of_subset_of_card_le sub (by simpa using size)
  obtain ⟨v,hv,dvd⟩ := cov x hx rec
  rw [←eq] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact Or.inl dvd
  · exact Or.inr dvd

end DivisorReturnSources

namespace DivisorReturnSources
theorem complete_cover {r:ℕ} (hr:2 ≤ r) (bad:{p:ℕ | Terminal r p}.Infinite) :
    ∃s:Finset ℕ,s.card ≤ r ∧ 3∈s ∧ 4∈s ∧ (3 ≤ r → 5∈s) ∧
      (∀v∈s,Source v) ∧ (∀x,0<x → Rec x → ∃v∈s,v∣x) := by
  obtain ⟨s,size,h3,h4,eq,cov⟩ := cover hr bad
  refine ⟨s,size,h3,h4,?_,fun v hv => (eq v).mp hv,cov⟩
  intro r3
  apply (eq 5).mpr
  refine ⟨by decide,small_recurrent bad (by decide) (by omega),?_⟩
  intro d dvd lt
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp dvd with rfl|rfl
  · exact early_transient (by decide)
  · omega

end DivisorReturnSources

theorem OMA.solution : OMA.R_oeis_a384336_R1_H2_R1.H1 := by
  intro r hr bad
  exact DivisorReturnSources.complete_cover hr bad
