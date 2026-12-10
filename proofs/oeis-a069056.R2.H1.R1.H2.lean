import OMAReductions.R_oeis_a069056_R2_H1_R1

-- Credit: @ZedingZhang

namespace PrimeClosureOrbit
open Function

/-- Following one permitted successor at each point of a finite set produces
a periodic sequence whose first period has pairwise distinct entries. -/
theorem orbit {P : Finset ℕ} {good : ℕ → Prop} {edge : ℕ → ℕ → Prop}
    (start : ∃ p∈P,good p) (step : ∀ p∈P,good p → ∃ q∈P,good q ∧ edge p q) :
    ∃ n:ℕ,0<n ∧ ∃ v:ℕ→ℕ,
      (∀ i,v i∈P ∧ good (v i) ∧ edge (v i) (v (i+1))) ∧
      (∀ i,v (n+i)=v i) ∧ (∀ i<n,∀ j<n,v i=v j → i=j) := by
  classical
  let Q := P.filter good
  let X := ↥Q
  have move (x:X) : ∃ y:X,edge x.val y.val := by
    obtain ⟨xp,xg⟩ := Finset.mem_filter.mp x.property
    obtain ⟨q,qp,qg,e⟩ := step x xp xg
    exact ⟨⟨q,Finset.mem_filter.mpr ⟨qp,qg⟩⟩,e⟩
  let f : X → X := fun x => Classical.choose (move x)
  have link (x:X) : edge x.val (f x).val := Classical.choose_spec (move x)
  obtain ⟨p,pp,pg⟩ := start
  let x : X := ⟨p,Finset.mem_filter.mpr ⟨pp,pg⟩⟩
  obtain ⟨a,b,diff,same⟩ := Finite.exists_ne_map_eq_of_infinite (fun i:ℕ => f^[i] x)
  obtain ⟨a,b,lt,same⟩ : ∃ a b:ℕ,a<b ∧ f^[a] x=f^[b] x := by
    rcases lt_or_gt_of_ne diff with lt|gt
    · exact ⟨a,b,lt,same⟩
    · exact ⟨b,a,gt,same.symm⟩
  let y := f^[a] x
  have period : IsPeriodicPt f (b-a) y := by
    change f^[b-a] (f^[a] x)=f^[a] x
    rw [←Function.iterate_add_apply, Nat.sub_add_cancel lt.le,same]
  let n := minimalPeriod f y
  let v (i:ℕ) : ℕ := (f^[i] y).val
  have per : f^[n] y=y := isPeriodicPt_minimalPeriod f y
  refine ⟨n,period.minimalPeriod_pos (by omega),v,?_,?_,?_⟩
  · intro i
    obtain ⟨hp,hg⟩ := Finset.mem_filter.mp (f^[i] y).property
    exact ⟨hp,hg,by simpa only [v,Function.iterate_succ_apply'] using link (f^[i] y)⟩
  · intro i
    dsimp [v]
    rw [Nat.add_comm n i,Function.iterate_add_apply,per]
  · intro i hi j hj eq
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp (Subtype.ext eq)

end PrimeClosureOrbit

namespace PrimeClosureFourth
open Finset

theorem factor_five (n : ℕ) : n%8=5 → (∀ r:ℕ,r.Prime → r∣n → r%4=1) →
    ∃ r:ℕ,r.Prime ∧ r%8=5 ∧ r∣n := by
  refine induction_on_primes (motive := fun n => n%8=5 →
    (∀ r:ℕ,r.Prime → r∣n → r%4=1) → ∃ r:ℕ,r.Prime ∧ r%8=5 ∧ r∣n)
    (by norm_num) (by norm_num) ?_ n
  intro p a hp ih h all
  have p4 := all p hp (dvd_mul_right _ _)
  by_cases p5 : p%8=5
  · exact ⟨p,hp,p5,dvd_mul_right _ _⟩
  have p1 : p%8=1 := by omega
  rw [Nat.mul_mod,p1,one_mul,Nat.mod_mod] at h
  obtain ⟨r,hr,hr5,rd⟩ := ih h (fun r hr rd => all r hr (dvd_mul_of_dvd_right rd _))
  exact ⟨r,hr,hr5,dvd_mul_of_dvd_right rd _⟩

theorem fourth_order {p r : ℕ} (hr : r.Prime) (hr2 : r≠2) (d : r∣p^2+1) :
    orderOf (p:ZMod r)=4 ∧ r%4=1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact (2<r) := ⟨lt_of_le_of_ne hr.two_le hr2.symm⟩
  have h := (ZMod.natCast_eq_zero_iff ..).mpr d
  push_cast at h
  have h2 : (p:ZMod r)^2= -1 := eq_neg_of_add_eq_zero_left h
  have o : orderOf (p:ZMod r) = 2^(1+1) := by
    apply orderOf_eq_prime_pow
    · change (p:ZMod r)^2≠1
      rw [h2]
      exact ZMod.neg_one_ne_one
    · change (p:ZMod r)^(2*2)=1
      rw [pow_mul,h2,neg_one_sq]
  have d4 := ZMod.orderOf_dvd_card_sub_one (a:=(p:ZMod r)) (by
    intro z
    simp [z] at h2)
  rw [o] at d4
  change 4∣r-1 at d4
  exact ⟨o,by have := hr.two_le; omega⟩

theorem successor {P : Finset ℕ} {p c : ℕ} (hc : 4∣c) (pp : p∈P) (p5 : p%8=5)
    (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) :
    ∃ r∈P,r.Prime ∧ r%8=5 ∧ r≠p ∧ r∣p^2+1 ∧ orderOf (p:ZMod r)=4 := by
  let t := p/8
  have pt : p=8*t+5 := by dsimp [t]; omega
  let u := 32*t^2+40*t+13
  have hu : p^2+1=2*u := by dsimp [u]; rw [pt]; ring
  have u5 : u%8=5 := by dsimp [u]; omega
  have divs (r : ℕ) (hr : r.Prime) (rd : r∣u) :
      orderOf (p:ZMod r)=4 ∧ r%4=1 := by
    have r2 : r≠2 := by rintro rfl; omega
    exact fourth_order hr r2 (hu ▸ dvd_mul_of_dvd_right rd _)
  obtain ⟨r,hr,hr5,rd⟩ := factor_five u u5 (fun r hr rd => (divs r hr rd).2)
  have dd : r∣p^2+1 := hu ▸ dvd_mul_of_dvd_right rd _
  have fac : p^4-1=(p^2+1)*(p^2-1) := by
    have hpos : 1≤p^2 := Nat.one_le_pow _ _ (by omega)
    have hpos4 : 1≤p^4 := Nat.one_le_pow _ _ (by omega)
    zify [hpos,hpos4]
    ring
  have rp : r≠p := by
    rintro rfl
    have z : r∣r^2 := dvd_pow_self _ (by decide)
    exact hr.not_dvd_one ((Nat.dvd_add_right z).mp dd)
  refine ⟨r,close p pp r hr ?_,hr,hr5,rp,dd,(divs r hr rd).1⟩
  apply Dvd.dvd.trans _ (Nat.pow_sub_one_dvd_pow_sub_one p hc)
  rw [fac]
  exact dvd_mul_of_dvd_left dd _

theorem seed {c:ℕ} {P : Finset ℕ} (hc : 4∣c) (three : 3∈P)
    (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) : 5∈P := by
  exact close 3 three 5 (by decide) ((by decide : 5∣3^4-1).trans (Nat.pow_sub_one_dvd_pow_sub_one 3 hc))

end PrimeClosureFourth

namespace PrimeClosureVieta

/-- Descending by the other root of the quadratic in the larger variable. -/
theorem quotient_three {a b k : ℕ} (ha : 0<a) (hb : 0<b)
    (eq : a^2+b^2+1=k*a*b) : k=3 := by
  have desc (m:ℕ) : ∀ x y:ℕ,x+y=m → 0<x → x≤y → x^2+y^2+1=k*x*y → k=3 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y total xpos hxy e
      by_cases x1 : x=1
      · subst x
        have d : y∣2 := by
          have h : y∣y^2+2 := ⟨k,by nlinarith⟩
          exact (Nat.dvd_add_right (dvd_pow_self y (by decide : 2≠0))).mp h
        rcases (Nat.dvd_prime Nat.prime_two).mp d with hy|hy <;> rw [hy] at e <;> nlinarith
      have xy : x<y := by
        by_contra! l
        obtain rfl := le_antisymm hxy l
        have d : x∣x^2+x^2+1 := ⟨k*x,by nlinarith⟩
        have ds : x∣x^2 := dvd_pow_self _ (by decide)
        have := (Nat.dvd_add_right (dvd_add ds ds)).mp d
        exact x1 (Nat.dvd_one.mp this)
      have yk : y<k*x := by
        by_contra! le
        have bound := Nat.mul_le_mul_right y le
        nlinarith
      let z := k*x-y
      have s : z+y=k*x := Nat.sub_add_cancel yk.le
      have prod : z*y=x^2+1 := by nlinarith [congrArg (fun t:ℕ=>t*y) s]
      have zx : z<x := by
        by_contra! le
        have upper := Nat.mul_le_mul_right y le
        have lower := Nat.mul_le_mul_left x (show x+1≤y by omega)
        nlinarith [show 1<x by omega]
      have zp : 0<z := Nat.sub_pos_of_lt yk
      have neweq : z^2+x^2+1=k*z*x := by nlinarith [congrArg (fun t:ℕ=>t*z) s]
      exact ih (z+x) (by omega) z x rfl zp zx.le neweq
  rcases le_total a b with ab|ba
  · exact desc _ a b rfl ha ab eq
  · exact desc _ b a rfl hb ba (by nlinarith)

theorem reciprocal {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (pq : p∣q^2+1) (qp : q∣p^2+1) : p^2+q^2+1=3*p*q := by
  have d1 : p∣p^2+q^2+1 := by
    rw [add_assoc]
    exact dvd_add (dvd_pow_self _ (by decide)) pq
  have d2 : q∣p^2+q^2+1 := by
    rw [add_comm (p^2) (q^2),add_assoc]
    exact dvd_add (dvd_pow_self _ (by decide)) qp
  obtain ⟨k,e⟩ := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd d1 d2
  have ek : p^2+q^2+1=k*p*q := by nlinarith
  exact (quotient_three hp.pos hq.pos ek) ▸ ek

/-- At an odd prime the reciprocal odd-prime edges form a matching. -/
theorem reciprocal_unique {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (po : Odd p) (qo : Odd q) (ro : Odd r) (pq : p≠q) (pr : p≠r)
    (pq1 : p∣q^2+1) (qp1 : q∣p^2+1) (pr1 : p∣r^2+1) (rp1 : r∣p^2+1) : q=r := by
  have eq1 := reciprocal hp hq pq pq1 qp1
  have eq2 := reciprocal hp hr pr pr1 rp1
  by_contra ne
  have eq : ((q:ℤ)-r)*((q:ℤ)+r-3*p)=0 := by
    zify at eq1 eq2
    nlinarith
  rcases mul_eq_zero.mp eq with e|e
  · exact ne (by omega)
  · obtain ⟨i,hi⟩ := po
    obtain ⟨j,hj⟩ := qo
    obtain ⟨k,hk⟩ := ro
    omega

end PrimeClosureVieta

namespace PrimeClosureFourth

theorem fourth_profile {P : Finset ℕ} {c : ℕ} (hc : 4∣c) (three : 3∈P)
    (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) :
    5∈P ∧ ∃ n:ℕ,2≤n ∧ ∃ v:ℕ→ℕ,
      (∀ i,v i∈P ∧ (v i).Prime ∧ v i%8=5 ∧ v (i+1)∣(v i)^2+1 ∧ orderOf (v i:ZMod (v (i+1)))=4) ∧
      (∀ i,v (n+i)=v i) ∧ (∀ i<n,∀ j<n,v i=v j → i=j) := by
  have h5 := seed hc three close
  let good (p:ℕ) := p.Prime ∧ p%8=5
  let edge (a b:ℕ) := b≠a ∧ b∣a^2+1 ∧ orderOf (a:ZMod b)=4
  have next (a:ℕ) (ap:a∈P) (ag:good a) : ∃ b∈P,good b ∧ edge a b := by
    obtain ⟨b,bp,hb,b5,ba,dd,o⟩ := successor hc ap ag.2 close
    exact ⟨b,bp,⟨hb,b5⟩,ba,dd,o⟩
  obtain ⟨n,hn,v,all,period,inj⟩ := PrimeClosureOrbit.orbit
    (show ∃ a∈P,good a from ⟨5,h5,by decide,by decide⟩) next
  have h10 : v 1≠v 0 := (all 0).2.2.1
  have wrap : v n=v 0 := by simpa using period 0
  have n1 : n≠1 := fun e => h10 (e ▸ wrap)
  exact ⟨h5,n,by omega,v,fun i => ⟨(all i).1,(all i).2.1.1,(all i).2.1.2,
    (all i).2.2.2⟩,period,inj⟩

end PrimeClosureFourth

theorem OMA.solution : OMA.R_oeis_a069056_R2_H1_R1.H2 := by
  intro c hc P primes three close
  refine ⟨PrimeClosureFourth.fourth_profile hc three close,?_⟩
  intro p pp h5
  obtain ⟨q,qp,hq,q5,ne,d,o⟩ := PrimeClosureFourth.successor hc pp h5 close
  exact ⟨q,qp,hq,q5,ne,d,o,fun d' => PrimeClosureVieta.reciprocal (primes p pp) hq ne.symm d' d⟩
