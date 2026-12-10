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

namespace PrimeClosureCycle
open Finset

theorem factor_three (n : ℕ) : n%4=3 → ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p∣n := by
  refine induction_on_primes (motive := fun n => n%4=3 → ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p∣n)
    (by norm_num) (by norm_num) ?_ n
  intro p a hp ih h
  by_cases hp3 : p%4=3
  · exact ⟨p,hp,hp3,dvd_mul_right _ _⟩
  have ha : a%4=3 := by
    rw [Nat.mul_mod] at h
    have pp := Nat.mod_lt p (by decide : 0<4)
    have aa := Nat.mod_lt a (by decide : 0<4)
    interval_cases p%4 <;> interval_cases a%4 <;> norm_num at *
  obtain ⟨r,hr,h3,hd⟩ := ih ha
  exact ⟨r,hr,h3,dvd_mul_of_dvd_right hd _⟩

theorem quotient {p l : ℕ} (hp : 1<p) (hl : l.Prime) (hp3 : p%4=3) (ho : Odd l)
    (hd : l∣p-1) : ∃ u : ℕ, (∑ i∈range l,p^i)=l*u ∧ 1<u ∧ u%4=l%4 ∧ ¬l∣u := by
  obtain ⟨t,ht⟩ := hd
  have pt : p=1+l*t := by omega
  let S := ∑ i∈range l,p^i
  have ltS : l<S := by
    calc l = ∑ _i∈range l,1 := by simp
         _ < S := sum_lt_sum (fun i _ => Nat.one_le_pow _ _ (by omega))
           ⟨1,mem_range.mpr hl.one_lt,by simpa using hp⟩
  have leS := ltS.le
  have H := odd_sq_dvd_geom_sum₂_sub (R:=ℤ) (1:ℤ) (t:ℤ) ho
  have hi : (l:ℤ)^2 ∣ (S:ℤ)-l := by
    dsimp [S]
    push_cast
    rw [pt]
    push_cast
    simpa only [one_pow,mul_one] using H
  have hn : l^2∣S-l := by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Nat.cast_pow,Nat.cast_sub leS] using hi
  obtain ⟨k,hk⟩ := hn
  have eq : S=l*(1+l*k) := by
    rw [show l*(1+l*k)=l^2*k+l by ring]
    omega
  have pz : (p:ZMod 4) = -1 := by
    calc (p:ZMod 4) = ((3:ℕ):ZMod 4) := (ZMod.natCast_eq_natCast_iff ..).mpr (by exact hp3)
         _ = -1 := by decide
  have S4 : S%4=1 := by
    have hz : (S:ZMod 4)=((1:ℕ):ZMod 4) := by
      dsimp [S]
      push_cast
      simp [pz,neg_one_geom_sum,(Nat.not_even_iff_odd.mpr ho)]
    exact (ZMod.natCast_eq_natCast_iff ..).mp hz
  rw [eq,Nat.mul_mod] at S4
  refine ⟨_,eq,?_,?_,?_⟩
  · by_contra! h
    have h' := Nat.mul_le_mul_left l h
    rw [←eq,mul_one] at h'
    omega
  · have oddl := Nat.odd_iff.mp ho
    have hl4 : l%4=1 ∨ l%4=3 := by omega
    rcases hl4 with h|h <;> rw [h] at S4 ⊢ <;> omega
  intro d
  have bad : l∣1 := (Nat.dvd_add_left (dvd_mul_right l k)).mp d
  exact hl.not_dvd_one bad

theorem power_one {a e r : ℕ} (ha : 0<a) (hr : r ∣ a^e-1) : (a:ZMod r)^e=1 := by
  have h : ((a^e-1:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff ..).mpr hr
  rw [Nat.cast_sub (Nat.one_le_pow _ _ ha),Nat.cast_pow,Nat.cast_one,sub_eq_zero] at h
  exact h

theorem prime_order {a e r : ℕ} (he : e.Prime) (hr : r.Prime) (ha : 0<a)
    (hd : r∣a^e-1) (ha1 : (a:ZMod r)≠1) :
    orderOf (a:ZMod r)=e ∧ e∣r-1 := by
  let _ : Fact e.Prime := ⟨he⟩
  let _ : Fact r.Prime := ⟨hr⟩
  have h := power_one ha hd
  have o := orderOf_eq_prime h ha1
  refine ⟨o,o ▸ ZMod.orderOf_dvd_card_sub_one ?_⟩
  intro z
  rw [z,zero_pow he.ne_zero] at h
  exact zero_ne_one h

theorem order_square {r a l : ℕ} (ho : Odd l) (h : (a:ZMod r)^l=1) :
    IsSquare (a:ZMod r) := by
  obtain ⟨t,ht⟩ := ho
  refine ⟨(a:ZMod r)^(t+1),?_⟩
  rw [←pow_add,show t+1+(t+1)=l+1 by omega,pow_succ,h,one_mul]

theorem seed {c l : ℕ} {P : Finset ℕ} (hl : l.Prime) (hlc : l∣c)
    (two : 2∈P) (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) :
    ∃ p∈P, p.Prime ∧ p%4=3 ∧ l∣p-1 ∧ p∣(2:ℕ)^l-1 := by
  have el : 2≤l := hl.two_le
  have h4 : 4∣2^l := by
    change 2^2∣2^l
    exact pow_dvd_pow 2 el
  have pos : 0<(2:ℕ)^l := by positivity
  have mod4 := Nat.mod_eq_zero_of_dvd h4
  obtain ⟨p,hp,hp3,dh⟩ := factor_three ((2:ℕ)^l-1) (by omega)
  have pp : p∈P := close 2 two p hp (dh.trans (Nat.pow_sub_one_dvd_pow_sub_one _ hlc))
  have ne : (2:ZMod p)≠1 := by
    intro eq
    have : ((2:ℕ):ZMod p)=((1:ℕ):ZMod p) := by simpa using eq
    have z := (ZMod.natCast_eq_natCast_iff ..).mp this
    change 2%p=1%p at z
    have : 2<p := by omega
    rw [Nat.mod_eq_of_lt this,Nat.mod_eq_of_lt (by omega)] at z
    omega
  exact ⟨p,pp,hp,hp3,(prime_order hl hp (by decide : 0<2) dh (by simpa using ne)).2,dh⟩

theorem advance {c l p : ℕ} {P : Finset ℕ} (hl : l.Prime) (ho : Odd l) (hlc : l∣c)
    (hp : p.Prime) (hp3 : p%4=3) (hlp : l∣p-1) (pp : p∈P)
    (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) :
    ∃ r∈P, r.Prime ∧ (l%4=3 → r%4=3) ∧ l∣r-1 ∧ r≠p ∧ orderOf (p:ZMod r)=l ∧ IsSquare (p:ZMod r) := by
  obtain ⟨u,hu,hu1,hu4,hlu⟩ := quotient hp.one_lt hl hp3 ho hlp
  obtain ⟨r,hr,hr3,ru⟩ : ∃ r : ℕ,r.Prime ∧ (l%4=3 → r%4=3) ∧ r∣u := by
    by_cases h : l%4=3
    · obtain ⟨r,hr,hr3,ru⟩ := factor_three u (hu4.trans h)
      exact ⟨r,hr,fun _ => hr3,ru⟩
    · exact ⟨u.minFac,Nat.minFac_prime (by omega),fun t => (h t).elim,Nat.minFac_dvd _⟩
  have rs : r∣∑ i∈range l,p^i := hu ▸ dvd_mul_of_dvd_right ru l
  have rd : r∣p^l-1 := by
    rw [←geom_sum_mul_of_one_le hp.one_le l]
    exact dvd_mul_of_dvd_left rs _
  have rp : r≠p := by
    rintro rfl
    have eq := power_one hp.pos rd
    let _ : Fact r.Prime := ⟨hr⟩
    simp [zero_pow hl.ne_zero] at eq
  have pn : (p:ZMod r)≠1 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff ..).mpr rs
    push_cast at h
    simp only [hz,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h
    have dr : r∣l := (ZMod.natCast_eq_zero_iff ..).mp h
    rcases (Nat.dvd_prime hl).mp dr with one|eq
    · exact hr.ne_one one
    · exact hlu (eq ▸ ru)
  obtain ⟨o,ld⟩ := prime_order hl hr hp.pos rd pn
  exact ⟨r,close p pp r hr (rd.trans (Nat.pow_sub_one_dvd_pow_sub_one _ hlc)),
    hr,hr3,ld,rp,o,order_square ho (power_one hp.pos rd)⟩

theorem successor {c l p : ℕ} {P : Finset ℕ} (hl : l.Prime) (hl3 : l%4=3) (hlc : l∣c)
    (hp : p.Prime) (hp3 : p%4=3) (hlp : l∣p-1) (pp : p∈P)
    (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) :
    ∃ r∈P, r.Prime ∧ r%4=3 ∧ l∣r-1 ∧ r≠p ∧ orderOf (p:ZMod r)=l ∧ IsSquare (p:ZMod r) := by
  obtain ⟨r,pr,hr,hr3,ld,rp,o,sq⟩ := advance hl (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hl3))
    hlc hp hp3 hlp pp close
  exact ⟨r,pr,hr,hr3 hl3,ld,rp,o,sq⟩

theorem triple {c l : ℕ} {P : Finset ℕ} (hl : l.Prime) (hl3 : l%4=3) (hlc : l∣c)
    (two : 2∈P) (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) :
    ∃ p∈P,∃ r∈P,∃ s∈P, p≠r ∧ r≠s ∧ p≠s ∧
      p%4=3 ∧ r%4=3 ∧ s%4=3 ∧ l∣p-1 ∧ l∣r-1 ∧ l∣s-1 := by
  obtain ⟨p,pp,hp,hp3,ldp,_⟩ := seed hl hlc two close
  obtain ⟨r,pr,hr,hr3,ldr,rp,_,psq⟩ := successor hl hl3 hlc hp hp3 ldp pp close
  obtain ⟨s,ps,_,hs3,lds,sr,_,rsq⟩ := successor hl hl3 hlc hr hr3 ldr pr close
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact r.Prime := ⟨hr⟩
  refine ⟨p,pp,r,pr,s,ps,rp.symm,sr.symm,?_,hp3,hr3,hs3,ldp,ldr,lds⟩
  rintro rfl
  exact ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 hr3 rp.symm).mp rsq) psq

end PrimeClosureCycle

namespace PrimeClosureCycle

theorem odd_profile {P : Finset ℕ} {c l : ℕ} (hl : l.Prime) (ho : Odd l) (hc : l∣c)
    (two : 2∈P) (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) :
    l∈P ∧ (∃ p∈P,∃ r∈P,p.Prime ∧ r.Prime ∧ p%4=3 ∧ l∣p-1 ∧ l∣r-1 ∧
      p∣(2:ℕ)^l-1 ∧ p≠r ∧ orderOf (p:ZMod r)=l) ∧
    (l%4=3 → ∃ n:ℕ,3≤n ∧ ∃ v:ℕ→ℕ,
      (∀ i,v i∈P ∧ (v i).Prime ∧ v i%4=3 ∧ l∣v i-1 ∧ orderOf (v i:ZMod (v (i+1)))=l) ∧
      (∀ i,v (n+i)=v i) ∧ (∀ i<n,∀ j<n,v i=v j → i=j)) := by
  obtain ⟨p,pp,hp,h3,ld,d2⟩ := seed hl hc two close
  obtain ⟨r,pr,hr,_,lr,rp,o,_⟩ := advance hl ho hc hp h3 ld pp close
  refine ⟨close p pp l hl (ld.trans (Nat.sub_one_dvd_pow_sub_one p c)),
    ⟨p,pp,r,pr,hp,hr,h3,ld,lr,d2,rp.symm,o⟩,?_⟩
  intro hl3
  let good (p:ℕ) := p.Prime ∧ p%4=3 ∧ l∣p-1
  let edge (a b:ℕ) := b≠a ∧ orderOf (a:ZMod b)=l ∧ IsSquare (a:ZMod b)
  have next (a:ℕ) (ap:a∈P) (ag:good a) : ∃ b∈P,good b ∧ edge a b := by
    obtain ⟨b,bp,bg,b3,lb,ba,bo,sq⟩ := successor hl hl3 hc ag.1 ag.2.1 ag.2.2 ap close
    exact ⟨b,bp,⟨bg,b3,lb⟩,ba,bo,sq⟩
  obtain ⟨n,hn,v,all,period,inj⟩ := PrimeClosureOrbit.orbit
    (show ∃ a∈P,good a from ⟨p,pp,hp,h3,ld⟩) next
  have v0 := all 0
  have v1 := all 1
  have h10 : v 1≠v 0 := v0.2.2.1
  have wrap : v n=v 0 := by simpa using period 0
  have n1 : n≠1 := fun e => h10 (e ▸ wrap)
  have n2 : n≠2 := by
    rintro rfl
    have h21 : IsSquare (v 1:ZMod (v 2)) := v1.2.2.2.2
    rw [wrap] at h21
    let _ : Fact (v 0).Prime := ⟨v0.2.1.1⟩
    let _ : Fact (v 1).Prime := ⟨v1.2.1.1⟩
    exact ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      v0.2.1.2.1 v1.2.1.2.1 h10.symm).mp h21) v0.2.2.2.2
  exact ⟨n,by omega,v,fun i => ⟨(all i).1,(all i).2.1.1,(all i).2.1.2.1,
    (all i).2.1.2.2,(all i).2.2.2.1⟩,period,inj⟩

end PrimeClosureCycle

namespace PrimeClosureCycle

private theorem cannot_use_two {p q r a b:ℕ} (pq:p≠q) (qr:q≠r) (pr:p≠r)
    (h1:p=a ∨ p=b) (h2:q=a ∨ q=b) (h3:r=a ∨ r=b) : False := by
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;> omega

private theorem omit_first {x a b d:ℕ} (h:x=a ∨ x=b ∨ x=d) (no:x≠a) :
    x=b ∨ x=d := h.resolve_left no

private theorem omit_last {x a b d:ℕ} (h:x=a ∨ x=b ∨ x=d) (no:x≠d) :
    x=a ∨ x=b := h.imp_right (fun e => e.resolve_right no)

set_option maxHeartbeats 700000 in
theorem large_prime {c l : ℕ} {P : Finset ℕ} (hl : l.Prime) (hl3 : l%4=3) (hc : l∣c)
    (primes : ∀ p∈P,p.Prime) (two : 2∈P) (close : ∀ p∈P,∀ r:ℕ,r.Prime → r∣p^c-1 → r∈P) :
    ∃ p∈P,p%4=3 ∧ l∣p-1 ∧ (if l=3 then 10*l+1 else 14*l+1)≤p := by
  obtain ⟨p,pp,q,qp,r,rp,pq,qr,pr,p3,q3,r3,lp,lq,lr⟩ := triple hl hl3 hc two close
  let B := if l=3 then 10*l+1 else 14*l+1
  by_contra! no
  have small (a:ℕ) (ap:a∈P) (a3:a%4=3) (la:l∣a-1) :
      (a=2*l+1 ∨ a=6*l+1 ∨ a=10*l+1) ∧
      (l=3 → a≠10*l+1) ∧ (l%3=1 → a≠2*l+1) ∧ (l%3=2 → a≠10*l+1) := by
    have less : a<B := no a ap a3 la
    have a14 : a<14*l+1 := by dsimp [B] at less; split at less <;> omega
    obtain ⟨t,ht⟩ := la
    have eq : a=l*t+1 := by omega
    have mod4 : (l*t)%4=2 := by omega
    rw [Nat.mul_mod,hl3] at mod4
    have t4 : t%4=2 := by omega
    have t14 : t<14 := by
      by_contra! h
      have := Nat.mul_le_mul_left l h
      omega
    have composite (d:3∣a) : False := by
      have lpos := hl.two_le
      have aBig : 3<a := by
        have gt : 2≤t := by omega
        have := Nat.mul_le_mul_left l gt
        omega
      rcases (Nat.dvd_prime (primes a ap)).mp d with one|same <;> omega
    refine ⟨?_,?_,?_,?_⟩
    · have : t=2 ∨ t=6 ∨ t=10 := by omega
      rcases this with h|h|h <;> rw [h] at eq <;> omega
    · intro e
      simp only [B,if_pos e] at less
      omega
    · intro h e
      exact composite (by omega)
    · intro h e
      exact composite (by omega)
  have h1 := small p pp p3 lp
  have h2 := small q qp q3 lq
  have h3 := small r rp r3 lr
  have cases : l=3 ∨ l%3=1 ∨ l%3=2 := by
    by_cases d : 3∣l
    · rcases (Nat.dvd_prime hl).mp d with h|h <;> omega
    · omega
  rcases cases with e|e|e
  · exact cannot_use_two pq qr pr (omit_last h1.1 (h1.2.1 e))
      (omit_last h2.1 (h2.2.1 e)) (omit_last h3.1 (h3.2.1 e))
  · exact cannot_use_two pq qr pr (omit_first h1.1 (h1.2.2.1 e))
      (omit_first h2.1 (h2.2.2.1 e)) (omit_first h3.1 (h3.2.2.1 e))
  · exact cannot_use_two pq qr pr (omit_last h1.1 (h1.2.2.2 e))
      (omit_last h2.1 (h2.2.2.2 e)) (omit_last h3.1 (h3.2.2.2 e))

end PrimeClosureCycle

theorem OMA.solution : OMA.R_oeis_a069056_R2_H1_R1.H1 := by
  intro c l hl ho hd P primes two close
  exact ⟨PrimeClosureCycle.odd_profile hl ho hd two close,
    fun h3 => PrimeClosureCycle.large_prime hl h3 hd primes two close⟩
