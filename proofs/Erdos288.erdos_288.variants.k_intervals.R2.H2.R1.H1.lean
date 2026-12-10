import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1

/-! If a top prime is the unique lower multiple
and the upper interval contains at most one multiple, that upper denominator
must be -p modulo p squared. Counting its multiplier gives a finite prime bound. -/

-- Credit: @ZedingZhang

namespace HarmonicPrimePairs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d737bc09c4a23e5456329cd850cfefa41f387d81/reductions/Erdos288.erdos_288.variants.k_intervals.R1.lean#L68-L78 (via LTS Wiki)
private lemma prime_free_sum {p : ℕ} (hp : p.Prime) {α : Type*} (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, ¬ p ∣ (f x).den) : ¬ p ∣ (∑ x ∈ s, f x).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    intro hd
    rcases hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd _ _)) with ha | hb
    · exact h x (Finset.mem_insert_self ..) ha
    · exact ih (fun y hy => h y (Finset.mem_insert_of_mem hy)) hb

private theorem divides_num {p a b : ℕ} (hp : p.Prime) (q : ℚ)
    (hfree : ¬p ∣ q.den) (h : (a:ℚ) = q*(p*b)) : p ∣ a := by
  have hd : (q.den:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have eqnum : q*(q.den:ℚ) = q.num := by
    calc q*(q.den:ℚ) = ((q.num:ℚ)/q.den)*q.den := by rw [q.num_div_den]
         _ = _ := div_mul_cancel₀ _ hd
  have eqQ : (a:ℚ)*q.den = (q.num:ℚ)*(p*b) := by
    rw [h,←eqnum]
    ring
  have eqZ : (a:ℤ)*(q.den:ℤ) = q.num*((p:ℤ)*(b:ℤ)) := by exact_mod_cast eqQ
  have dz : (p:ℤ) ∣ (a:ℤ)*(q.den:ℤ) := ⟨q.num*(b:ℤ),by rw [eqZ]; ring⟩
  have dn : p ∣ a*q.den := by exact_mod_cast dz
  exact (hp.dvd_mul.mp dn).resolve_right hfree

theorem free_remainder {α : Type*} {p : ℕ} (hp : p.Prime) (s : Finset α)
    (d : α → ℕ) (hfree : ∀ i∈s, ¬p ∣ d i) (n : ℕ) :
    ¬ p ∣ ((n:ℚ) - ∑ i∈s,(d i:ℚ)⁻¹).den := by
  rw [Rat.natCast_sub_den]
  apply prime_free_sum hp
  intro i hi
  have hzero : d i ≠ 0 := by
    intro e
    exact hfree i hi (e ▸ dvd_zero _)
  rw [Rat.den_inv_of_ne_zero (by exact_mod_cast hzero)]
  simpa using hfree i hi

theorem two_divisors {α : Type*} {p u v : ℕ} (hp : p.Prime) (hu : 0<u) (hv : 0<v)
    (s : Finset α) (d : α → ℕ) (hfree : ∀ i∈s, ¬p ∣ d i) (n : ℕ)
    (hn : ((p:ℚ)*u)⁻¹+((p:ℚ)*v)⁻¹+(∑ i∈s,(d i:ℚ)⁻¹)=n) : p ∣ u+v := by
  let q : ℚ := (n:ℚ) - ∑ i∈s,(d i:ℚ)⁻¹
  have hq : q = ((p:ℚ)*u)⁻¹+((p:ℚ)*v)⁻¹ := by dsimp [q]; linarith
  apply divides_num (b:=u*v) hp q (free_remainder hp s d hfree n)
  have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have hu0 : (u:ℚ)≠0 := by exact_mod_cast hu.ne'
  have hv0 : (v:ℚ)≠0 := by exact_mod_cast hv.ne'
  rw [hq]
  push_cast
  field_simp
  ring

end HarmonicPrimePairs

namespace HarmonicPrimePairs

private theorem needs_partner {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (d : α → ℕ) (n : ℕ) (hn : (∑ x∈s,(d x:ℚ)⁻¹)=n)
    {i : α} (hi : i∈s) (hval : d i=p) : ∃ j∈s.erase i,p∣d j := by
  classical
  by_contra! h
  let q : ℚ := (n:ℚ)-∑ x∈s.erase i,(d x:ℚ)⁻¹
  have hfree : ¬p ∣ q.den := free_remainder hp (s.erase i) d h n
  have he := Finset.add_sum_erase s (fun x => (d x:ℚ)⁻¹) hi
  rw [hn,hval] at he
  have hq : q=(p:ℚ)⁻¹ := by dsimp [q]; linarith
  rw [hq,Rat.den_inv_of_ne_zero (by exact_mod_cast hp.ne_zero)] at hfree
  simp at hfree

theorem partner_residue {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (d : α → ℕ) (pos : ∀ x∈s,0<d x) (n : ℕ)
    (hn : (∑ x∈s,(d x:ℚ)⁻¹)=n) {i : α} (hi : i∈s) (hval : d i=p)
    (unique : ∀ j∈s.erase i, p∣d j → ∀ k∈s.erase i, p∣d k → j=k) :
    ∃ j∈s.erase i, ∃ t : ℕ, 0<t ∧ d j+p=t*p^2 := by
  classical
  obtain ⟨j,hj,hdj⟩ := needs_partner hp s d n hn hi hval
  have free : ∀ x∈(s.erase i).erase j, ¬p∣d x := by
    intro x hx hxdiv
    exact (Finset.mem_erase.mp hx).1 (unique x (Finset.mem_erase.mp hx).2 hxdiv j hj hdj)
  obtain ⟨v,hv⟩ := hdj
  have hjpos := pos j (Finset.mem_erase.mp hj).2
  have vpos : 0<v := by
    by_contra! h
    have zv : v=0 := by omega
    simp [hv,zv] at hjpos
  let f (x : α) := (d x:ℚ)⁻¹
  have ei := Finset.add_sum_erase s f hi
  have ej := Finset.add_sum_erase (s.erase i) f hj
  have fi : f i = (p:ℚ)⁻¹ := by simp [f,hval]
  have fj : f j = ((p:ℚ)*v)⁻¹ := by simp [f,hv]
  have eqn : ((p:ℚ)*1)⁻¹+((p:ℚ)*v)⁻¹+(∑ x∈(s.erase i).erase j,(d x:ℚ)⁻¹)=n := by
    simp only [mul_one]
    change (p:ℚ)⁻¹+((p:ℚ)*v)⁻¹+(∑ x∈(s.erase i).erase j,f x)=n
    change (∑ x∈s,f x)=(n:ℚ) at hn
    linarith only [ei,ej,fi,fj,hn]
  obtain ⟨t,ht⟩ := two_divisors (u:=1) hp (by decide) vpos ((s.erase i).erase j) d free n eqn
  refine ⟨j,hj,t,?_,?_⟩
  · by_contra! h
    have z : t=0 := by omega
    simp [z] at ht
  · calc d j+p = p*(1+v) := by rw [hv]; ring
         _ = t*p^2 := by rw [ht]; ring

private theorem short_multiples {p c B x y : ℕ} (short : B<c+p)
    (hx : x∈Finset.Icc c B) (hy : y∈Finset.Icc c B) (hdx : p∣x) (hdy : p∣y) : x=y := by
  obtain ⟨u,rfl⟩ := hdx
  obtain ⟨v,rfl⟩ := hdy
  obtain ⟨hc,hB⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hc',hB'⟩ := Finset.mem_Icc.mp hy
  rcases lt_trichotomy u v with lo|eq|hi
  · have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt lo)
    rw [Nat.mul_succ] at h
    omega
  · rw [eq]
  · have h := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hi)
    rw [Nat.mul_succ] at h
    omega

/-- A prime p in the lower interval, with m<2p and upper interval length
at most p, forces an upper denominator y congruent to -p modulo p squared. -/
theorem interval_residue {a m c B p n : ℕ} (hp : p.Prime) (ha : 0<a) (hc : 0<c)
    (hap : a ≤ p) (hpm : p ≤ m) (hmp : m < 2*p) (short : B < c+p)
    (hn : (∑ x∈Finset.Icc a m,(x:ℚ)⁻¹)+(∑ x∈Finset.Icc c B,(x:ℚ)⁻¹)=n) :
    ∃ y∈Finset.Icc c B, ∃ t : ℕ, 0<t ∧ y+p=t*p^2 := by
  classical
  let s := (Finset.Icc a m).disjSum (Finset.Icc c B)
  let d : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  have hmem : Sum.inl p∈s := Finset.inl_mem_disjSum.mpr (Finset.mem_Icc.mpr ⟨hap,hpm⟩)
  have sum : (∑ x∈s,(d x:ℚ)⁻¹)=n := by simpa only [s,Finset.sum_disjSum,d,Sum.elim_inl,Sum.elim_inr,id_eq] using hn
  have hpos : ∀ x∈s,0<d x := by
    intro x hx
    rcases x with x|x
    · exact ha.trans_le (Finset.mem_Icc.mp (Finset.inl_mem_disjSum.mp hx)).1
    · exact hc.trans_le (Finset.mem_Icc.mp (Finset.inr_mem_disjSum.mp hx)).1
  have right : ∀ x∈s.erase (Sum.inl p),p∣d x → ∃ y∈Finset.Icc c B,x=Sum.inr y := by
    intro x hx hd
    obtain ⟨hne,hs⟩ := Finset.mem_erase.mp hx
    rcases x with x|x
    · have bounds := Finset.mem_Icc.mp (Finset.inl_mem_disjSum.mp hs)
      have xp : x=p := by
        change p∣x at hd
        obtain ⟨v,hv⟩ := hd
        have vle : v<2 := by
          by_contra! h
          have h' := Nat.mul_le_mul_left p h
          omega
        have xpos := ha.trans_le bounds.1
        interval_cases v <;> simp_all
      exact (hne (congrArg Sum.inl xp)).elim
    · exact ⟨x,Finset.inr_mem_disjSum.mp hs,rfl⟩
  have uni : ∀ j∈s.erase (Sum.inl p),p∣d j → ∀ k∈s.erase (Sum.inl p),p∣d k → j=k := by
    intro j hj hdj k hk hdk
    obtain ⟨x,hx,rfl⟩ := right j hj hdj
    obtain ⟨y,hy,rfl⟩ := right k hk hdk
    exact congrArg Sum.inr (short_multiples short hx hy hdj hdk)
  obtain ⟨j,hj,t,ht,eq⟩ := partner_residue hp s d hpos n sum hmem rfl uni
  have hd : p∣d j := by
    have h : p∣d j+p := by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 2≠0)) _
    exact (Nat.dvd_add_iff_left (dvd_refl p)).mpr h
  obtain ⟨y,hy,rfl⟩ := right j hj hd
  exact ⟨y,hy,t,ht,eq⟩

end HarmonicPrimePairs

namespace HarmonicPrimePairs

private theorem square_separation {p q t x y : ℕ} (hpq : p<q) (ht : 0<t)
    (hx : x+p=t*p^2) (hy : y+q=t*q^2) : x+p ≤ y := by
  have prod := Nat.mul_le_mul_right (p+q) (Nat.succ_le_of_lt hpq)
  have sq : p^2+(p+q) ≤ q^2 := by nlinarith only [prod]
  have mul := Nat.mul_le_mul_left t sq
  rw [Nat.mul_add] at mul
  have extra : p+q ≤ t*(p+q) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (p+q) (show 1 ≤ t from ht)
  omega

/-- Distinct top primes force distinct square multipliers in the short upper
block. This is the finite counting inequality used in the cubic height bound. -/
theorem interval_prime_count {a m c B l n : ℕ} (ha : 0<a) (hc : 0<c)
    (hal : a ≤ l) (hhalf : m < 2*l) (short : B < c+l)
    (hn : (∑ x∈Finset.Icc a m,(x:ℚ)⁻¹)+(∑ x∈Finset.Icc c B,(x:ℚ)⁻¹)=n) :
    ((Finset.Icc l m).filter Nat.Prime).card ≤ (B+m)/l^2 := by
  classical
  let s := (Finset.Icc l m).filter Nat.Prime
  have hl : 0<l := ha.trans_le hal
  have wit (p : ℕ) (hp : p∈s) : ∃ t : ℕ, 0<t ∧ ∃ y∈Finset.Icc c B, y+p=t*p^2 := by
    obtain ⟨hmem,hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hmem
    obtain ⟨y,hy,t,ht,eqn⟩ := interval_residue hprime ha hc (hal.trans hlo) hhi (by omega) (by omega) hn
    exact ⟨t,ht,y,hy,eqn⟩
  let term (p : ℕ) := if h : p∈s then (wit p h).choose else 0
  have spec (p : ℕ) (hp : p∈s) : 0<term p ∧ ∃ y∈Finset.Icc c B, y+p=term p*p^2 := by
    simpa only [term,dif_pos hp] using (wit p hp).choose_spec
  let target := Finset.Icc 1 ((B+m)/l^2)
  have maps : Set.MapsTo term (s : Set ℕ) (target : Set ℕ) := by
    intro p hp
    obtain ⟨ht,y,hy,eqn⟩ := spec p hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    have powbound := Nat.pow_le_pow_left hlo 2
    have low := Nat.mul_le_mul_left (term p) powbound
    have top := (Finset.mem_Icc.mp hy).2
    apply Finset.mem_Icc.mpr
    refine ⟨ht,(Nat.le_div_iff_mul_le (pow_pos hl 2)).mpr ?_⟩
    omega
  have separate {p q : ℕ} (hp : p∈s) (hq : q∈s) (hlt : p<q) (same : term p=term q) : False := by
    obtain ⟨ht,x,hx,eqx⟩ := spec p hp
    obtain ⟨_,y,hy,eqy⟩ := spec q hq
    rw [←same] at eqy
    have sep := square_separation hlt ht eqx eqy
    have pmin := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have lx := (Finset.mem_Icc.mp hx).1
    have ry := (Finset.mem_Icc.mp hy).2
    omega
  have inj : Set.InjOn term (s : Set ℕ) := by
    intro p hp q hq same
    rcases lt_trichotomy p q with lt|eq|gt
    · exact (separate hp hq lt same).elim
    · exact eq
    · exact (separate hq hp gt same.symm).elim
  have h := Finset.card_le_card_of_injOn term maps inj
  simpa only [s,target,Nat.card_Icc,Nat.add_sub_cancel] using h

end HarmonicPrimePairs

namespace HarmonicPrimePairs

private theorem pnat_sum (a b : ℕ+) :
    (∑ x∈Set.Icc a b,(x⁻¹:ℚ))=∑ x∈Finset.Icc (a:ℕ) (b:ℕ),(x:ℚ)⁻¹ := by
  classical
  apply Finset.sum_bij (fun (x : ℕ+) _ => (x:ℕ))
  · intro x hx
    have mem : x∈Set.Icc a b := Set.mem_toFinset.mp hx
    exact Finset.mem_Icc.mpr ⟨mem.1,mem.2⟩
  · intro x hx y hy h
    exact Subtype.ext h
  · intro x hx
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hx
    let z : ℕ+ := ⟨x,a.property.trans_le hl⟩
    exact ⟨z,Set.mem_toFinset.mpr (Set.mem_Icc.mpr ⟨hl,hu⟩),rfl⟩
  · intro x hx
    rfl

theorem pnat_interval_residue (a m c B n : ℕ+) (p : ℕ) (hp : p.Prime)
    (hap : (a:ℕ) ≤ p) (hpm : p ≤ (m:ℕ)) (hmp : (m:ℕ)<2*p) (short : (B:ℕ)<(c:ℕ)+p)
    (hn : (∑ x∈Set.Icc a m,(x⁻¹:ℚ))+(∑ x∈Set.Icc c B,(x⁻¹:ℚ))=n) :
    ∃ y∈Finset.Icc (c:ℕ) (B:ℕ), ∃ t : ℕ, 0<t ∧ y+p=t*p^2 := by
  apply interval_residue (n:=(n:ℕ)) hp a.property c.property hap hpm hmp short
  rw [pnat_sum a m,pnat_sum c B] at hn
  exact hn

theorem pnat_interval_count (a m c B n : ℕ+) (l : ℕ)
    (hal : (a:ℕ) ≤ l) (hhalf : (m:ℕ) < 2*l) (short : (B:ℕ) < (c:ℕ)+l)
    (hn : (∑ x∈Set.Icc a m,(x⁻¹:ℚ))+(∑ x∈Set.Icc c B,(x⁻¹:ℚ))=n) :
    ((Finset.Icc l (m:ℕ)).filter Nat.Prime).card ≤ ((B:ℕ)+(m:ℕ))/l^2 := by
  apply interval_prime_count (n:=(n:ℕ)) a.property c.property hal hhalf short
  rw [pnat_sum a m,pnat_sum c B] at hn
  exact hn

end HarmonicPrimePairs

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1.H1 := by
  intro u v n hn
  constructor
  · intro p hp ha hm hhalf hshort
    exact HarmonicPrimePairs.pnat_interval_residue u.1 u.2 v.1 v.2 n p hp ha hm hhalf hshort hn
  · intro l hal hhalf hshort
    exact HarmonicPrimePairs.pnat_interval_count u.1 u.2 v.1 v.2 n l hal hhalf hshort hn
