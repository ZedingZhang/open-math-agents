import OMAReductions.R_oeis_a384336_R1_H2_R1

-- Credit: @ZedingZhang

/-! Recurrent sources with transient proper divisors and their simultaneous outputs. -/
namespace DivisorReturnSources
open Finset OMA.S_oeis_a384336 OMA.R_oeis_a384336_R1

abbrev C (v n:ℕ) := ((List.range n).map a).count v
def Rec (v:ℕ) : Prop := {i:ℕ | a i=v}.Infinite
def Terminal (r p:ℕ) : Prop := p.Prime ∧ 2<p ∧ (∃n,r ≤ C p n) ∧ ∀n,C p n ≤ r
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


end DivisorReturnSources

namespace DivisorReturnSources
open Finset OMA.S_oeis_a384336 OMA.R_oeis_a384336_R1

theorem late_ge_three {i:ℕ} (hi:5 ≤ i) : 3 ≤ a i := by
  have h : 3 ≤ C 1 (i-1) := (show 3 ≤ C 1 4 by decide).trans (count_mono 1 (by omega))
  have div := List.count_le_length (a:=1) (l:=((List.range (i-1)).map a).filter (fun t=>decide (t∣a (i-1))))
  rw [List.count_filter (by simp),←successor_eq _ (by omega),Nat.sub_add_cancel (by omega)] at div
  exact h.trans div

theorem small_counts (n:ℕ) (hn:5 ≤ n) : C 1 n=3 ∧ C 2 n=2 := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have l := late_ge_three hn
    simpa only [C,count_step,if_neg (show a n≠1 by omega),if_neg (show a n≠2 by omega),Nat.add_zero] using ih

theorem product_filter (L:List ℕ) {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (ne:p≠q) :
    (L.filter (fun t=>decide (t∣p*q))).length = L.count 1+L.count p+L.count q+L.count (p*q) := by
  have psmall : p<p*q := by nlinarith only [hp.two_le,hq.two_le,Nat.mul_le_mul_left p hq.two_le]
  have qsmall : q<p*q := by nlinarith only [hp.two_le,hq.two_le,Nat.mul_le_mul_right q hp.two_le]
  have one : 1≠p*q := by omega
  induction L with
  | nil => simp
  | cons t L ih =>
    by_cases t1:t=1
    · subst t; simp [one,hp.ne_one.symm,hq.ne_one.symm,ih]; omega
    by_cases tp:t=p
    · subst t; simp [t1,ne,psmall.ne,ih]; omega
    by_cases tq:t=q
    · subst t; simp [t1,ne.symm,qsmall.ne,ih]; omega
    by_cases tpq:t=p*q
    · subst t; simp [t1,tp,tq,ih]; omega
    have no : ¬t∣p*q := by
      intro dv
      obtain ⟨b,c,bp,cq,eq⟩ := exists_dvd_and_dvd_of_dvd_mul dv
      rcases (Nat.dvd_prime hp).mp bp with rfl|rfl <;> rcases (Nat.dvd_prime hq).mp cq with rfl|rfl <;> simp_all
    simp [t1,tp,tq,tpq,no,ih]

theorem product_next {i p q:ℕ} (hi:5 ≤ i) (hp:p.Prime) (hq:q.Prime) (ne:p≠q) (val:a i=p*q) :
    a (i+1)=3+C p i+C q i+C (p*q) i := by
  rw [successor_eq i (by omega),val,product_filter _ hp hq ne]
  change C 1 i+C p i+C q i+C (p*q) i=_
  rw [(small_counts i hi).1]

theorem count_stabilizes {r q:ℕ} (h:Terminal r q) : ∃k,∀i ≥ k,C q i=r := by
  obtain ⟨_,_,⟨k,hk⟩,bound⟩ := h
  exact ⟨k,fun i hi => le_antisymm (bound i) (hk.trans (count_mono q hi))⟩

theorem tail_from_three_four (three:Rec 3) (four:Rec 4) : ∃b:ℕ,∀x ≥ b,∃n,2 ≤ C x n := by
  have produces {v b x:ℕ} (rec:Rec v) (hx:b ≤ x)
      (law:∀i,a i=v → a (i+1)=b+C v i) : ∃i,a i=v ∧ a (i+1)=x := by
    obtain ⟨n,hn⟩ := unbounded_count v rec (x-b+1)
    obtain ⟨i,ai,ci⟩ := ranked_visit v (x-b) (n:=n) (by omega)
    change C v i=x-b at ci
    exact ⟨i,ai,by rw [law i ai,ci]; omega⟩
  refine ⟨5,?_⟩
  intro x hx
  have hits : ∀ z∈({3,4}:Finset ℕ),∃ i,a i=z ∧ a (i+1)=x := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact produces (b:=3) three (by omega) (fun _ hi => prime_successor Nat.prime_three (by decide) hi)
    · exact produces (b:=5) four hx (fun _ hi => four_successor hi)
  simpa using simultaneous _ hits

theorem late_alphabet (cov:∀{x:ℕ},0<x → Rec x → 3∣x ∨ 4∣x) (M:ℕ) :
    ∃ b:ℕ,∀i>b,a i ≤ M → 3∣a i ∨ 4∣a i := by
  induction M with
  | zero =>
    refine ⟨0,?_⟩
    intro i _ h
    simp [Nat.eq_zero_of_le_zero h]
  | succ m ih =>
    obtain ⟨t,ht⟩ := ih
    by_cases yes : 3∣m+1 ∨ 4∣m+1
    · refine ⟨t,?_⟩
      intro i hi small
      rcases Nat.lt_or_eq_of_le small with lt|eq
      · exact ht i hi (by omega)
      · rwa [eq]
    · obtain ⟨b,hb⟩ := transient_cut (fun rec:Rec (m+1) => yes (cov (by omega) rec))
      refine ⟨max t b,?_⟩
      intro i hi small
      have ne := hb i (by omega)
      exact ht i (by omega) (by omega)

/-- For a fixed prime q of final multiplicity s, the first two visits to qp for
large twice-only primes p must produce two distinct multiples of three or four
in the four consecutive integers s+3,...,s+6. -/
theorem two_products_with (three:Rec 3) (four:Rec 4) (cov:∀{x:ℕ},0<x → Rec x → 3∣x ∨ 4∣x)
    {q s:ℕ} (qprime:q.Prime)
    (sat:∃k,∀i ≥ k,C q i=s) :
    ∃ B:ℕ,∀p>B,Terminal 2 p → ∃ i j:ℕ,i<j ∧ a i=q*p ∧ a j=q*p ∧
      C (q*p) i=0 ∧ C (q*p) j=1 ∧
      a (i+1)=s+3+C p i ∧ a (j+1)=s+4+C p j ∧
      a (i+1)<a (j+1) ∧ (3∣a (i+1) ∨ 4∣a (i+1)) ∧ (3∣a (j+1) ∨ 4∣a (j+1)) := by
  obtain ⟨k,stable⟩ := sat
  obtain ⟨u,twice⟩ := tail_from_three_four three four
  obtain ⟨t,small⟩ := late_alphabet cov (s+6)
  let N:=max 5 (max t k)
  let A:ℕ := (range (N+1)).sup a
  refine ⟨max q (max A u),?_⟩
  intro p hp term
  have pp := term.1
  have ne : q≠p := by omega
  have p_le : p ≤ q*p := Nat.le_mul_of_pos_left p qprime.pos
  have past (i:ℕ) (ai:a i=q*p) : N < i := by
    by_contra! le
    have b : a i ≤ A := Finset.le_sup (f:=a) (mem_range.mpr (by omega))
    omega
  obtain ⟨n,hn⟩ := twice (q*p) (by omega)
  obtain ⟨i,ai,ci⟩ := ranked_visit (q*p) 0 (n:=n) (show 0<C (q*p) n by omega)
  obtain ⟨j,aj,cj⟩ := ranked_visit (q*p) 1 (n:=n) (show 1<C (q*p) n by omega)
  change C (q*p) i=0 at ci
  change C (q*p) j=1 at cj
  have ij : i<j := by by_contra! le; have := count_mono (q*p) le; omega
  have pi := past i ai
  have pj := past j aj
  dsimp [N] at pi pj
  have ei := product_next (by omega) qprime pp ne ai
  have ej := product_next (by omega) qprime pp ne aj
  rw [stable i (by omega),ci] at ei
  rw [stable j (by omega),cj] at ej
  have mono := count_mono p ij.le
  have b1 := term.2.2.2 i
  have b2 := term.2.2.2 j
  exact ⟨i,j,ij,ai,aj,ci,cj,by omega,by omega,by omega,small (i+1) (by omega) (by omega),
    small (j+1) (by omega) (by omega)⟩

theorem multiplicity_residues_with (bad:{p:ℕ | Terminal 2 p}.Infinite) (three:Rec 3) (four:Rec 4)
    (cov:∀{x:ℕ},0<x → Rec x → 3∣x ∨ 4∣x) {q s:ℕ} (qprime:q.Prime)
    (sat:∃k,∀i ≥ k,C q i=s) : s%12≠7 ∧ s%12≠8 := by
  obtain ⟨B,bh⟩ := two_products_with three four cov qprime sat
  obtain ⟨p,hp,pB⟩ := bad.exists_gt B
  obtain ⟨i,j,_,_,_,_,_,ei,ej,lt,ui,uj⟩ := bh p pB hp
  have bi := hp.2.2.2 i
  have bj := hp.2.2.2 j
  rcases ui with ui|ui <;> rcases uj with uj|uj <;> omega

theorem paired_interleave_with (three:Rec 3) (four:Rec 4) (cov:∀{x:ℕ},0<x → Rec x → 3∣x ∨ 4∣x)
    {q:ℕ} (qp:q.Prime)
    (sat:∃k,∀i ≥ k,C q i=2) :
    ∃ B:ℕ,∀p>B,Terminal 2 p → ∃i j:ℕ,i<j ∧ a i=q*p ∧ a j=q*p ∧
      a (i+1)=6 ∧ a (j+1)=8 ∧ C p i=1 ∧ C p j=2 := by
  obtain ⟨B,bh⟩ := two_products_with three four cov qp sat
  refine ⟨B,?_⟩
  intro p large hp
  obtain ⟨i,j,ij,ai,aj,_,_,ei,ej,lt,ui,uj⟩ := bh p large hp
  have bi := hp.2.2.2 i
  have bj := hp.2.2.2 j
  refine ⟨i,j,ij,ai,aj,?_⟩
  rcases ui with ui|ui <;> rcases uj with uj|uj <;> omega


end DivisorReturnSources

namespace DivisorReturnSources
open Finset OMA.S_oeis_a384336 OMA.R_oeis_a384336_R1

theorem recurring_pair_outputs (bad:{p:ℕ | Terminal 2 p}.Infinite) (three:Rec 3) (four:Rec 4)
    (cov:∀x:ℕ,0<x → Rec x → 3∣x ∨ 4∣x) : Rec 6 ∧ Rec 8 := by
  obtain ⟨B,bh⟩ := paired_interleave_with three four (fun hx hr => cov _ hx hr) Nat.prime_two ⟨5,fun i hi => (small_counts i hi).2⟩
  have late (n:ℕ) : ∃i j:ℕ,n < i ∧ n < j ∧ a (i+1)=6 ∧ a (j+1)=8 := by
    let top := (range (n+1)).sup a
    obtain ⟨p,hp,large⟩ := bad.exists_gt (max B top)
    obtain ⟨i,j,ij,ai,_,vi,vj,_,_⟩ := bh p (by omega) hp
    have ni : n < i := by
      by_contra! h
      have b : a i ≤ top := Finset.le_sup (f:=a) (mem_range.mpr (by omega))
      omega
    exact ⟨i,j,ni,by omega,vi,vj⟩
  constructor
  · rw [Rec,Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨i,j,ni,_,vi,_⟩ := late n
    exact ⟨i+1,vi,by omega⟩
  · rw [Rec,Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨i,j,_,nj,_,vj⟩ := late n
    exact ⟨j+1,vj,by omega⟩

end DivisorReturnSources

theorem OMA.solution : OMA.R_oeis_a384336_R1_H2_R1.H2 := by
  intro bad three four cov
  obtain ⟨six,eight⟩ := DivisorReturnSources.recurring_pair_outputs bad three four cov
  exact ⟨six,eight,fun _ _ qp sat => DivisorReturnSources.multiplicity_residues_with bad three four (fun hx hr => cov _ hx hr) qp sat⟩
