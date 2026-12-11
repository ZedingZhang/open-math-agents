import OMAReductions.R_oeis_a132794_R1_H2_R3

namespace ChowlaConstructible

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1

theorem divisorTotient {d m v : ℕ} (hd : d ∣ m) (hφ : m.totient = 2^v) :
    ∃ w, d.totient = 2^w := by
  have h := Nat.totient_dvd_of_dvd hd
  rw [hφ] at h
  obtain ⟨w, _, hw⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  exact ⟨w, hw⟩

theorem coprimeRest {p k v : ℕ} (hp : p.Prime) (ho : Odd (p*k))
    (hφ : (p*k).totient = 2^v) : p.Coprime k := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hs : p^2 ∣ p*k := by rw [pow_two]; exact Nat.mul_dvd_mul_left p hd
  have h := Nat.totient_dvd_of_dvd hs
  rw [Nat.totient_prime_pow_succ hp, pow_one, hφ] at h
  have h2 := hp.dvd_of_dvd_pow ((dvd_mul_right p (p-1)).trans h)
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  exact ho.not_two_dvd_nat (eq ▸ dvd_mul_right p k)

theorem evenSigma {m v : ℕ} (hodd : Odd m) (hm : 1 < m) (hφ : m.totient = 2^v) :
    Even (sig m) := by
  obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd (n:=m) (by omega)
  have hcop := coprimeRest hp hodd hφ
  rw [sigmaMul hcop, sigmaPrime hp]
  have oddP := Nat.odd_iff.mp (Nat.Odd.of_mul_left hodd)
  exact Even.mul_right (Nat.even_iff.mpr (show (p+1)%2=0 by omega)) _

theorem largePrimeResidues {p v : ℕ} (hp : p.Prime) (pOdd : Odd p) (p3 : p≠3)
    (hφ : p.totient = 2^v) : p%4=1 ∧ p%3=2 := by
  rw [Nat.totient_prime hp] at hφ
  have p2 := hp.two_le
  have oddP := Nat.odd_iff.mp pOdd
  have v2 : 2 ≤ v := by
    by_contra! h
    interval_cases v <;> norm_num at hφ <;> omega
  have four : 4 ∣ (2:ℕ)^v := by
    exact pow_dvd_pow 2 v2
  have twoMod : (2:ℕ)^v%3≠0 := by
    intro h
    have h3 := (show Nat.Prime 3 by decide).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    norm_num at h3
  have three : ¬ 3 ∣ p := fun h => p3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
  omega

theorem productOneModFour {m v : ℕ} (hodd : Odd m) (h3 : ¬ 3 ∣ m)
    (hφ : m.totient = 2^v) : m%4=1 := by
  have primeResidue (p : ℕ) (hp : p∈m.primeFactorsList) : p%4=1 := by
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    obtain ⟨w, hw⟩ := divisorTotient hd hφ
    have ho : Odd p := by obtain ⟨k, hk⟩ := hd; rw [hk] at hodd; exact Nat.Odd.of_mul_left hodd
    exact (largePrimeResidues (Nat.prime_of_mem_primeFactorsList hp) ho (fun eq => h3 (eq ▸ hd)) hw).1
  have prod (l : List ℕ) (h : ∀ p ∈ l, p%4=1) : l.prod%4=1 := by
    induction l with
    | nil => decide
    | cons x xs ih =>
      have hx := h x (by simp)
      have hxs := ih (fun p hp => h p (by simp [hp]))
      rw [List.prod_cons, Nat.mul_mod, hx, hxs]
  have zero : m ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
  simpa only [Nat.prod_primeFactorsList zero] using prod m.primeFactorsList primeResidue

theorem oddPrimePower {d : ℕ} (hodd : Odd d) (hφ : d.totient%4=2) :
    ∃ q j, q.Prime ∧ q%4=3 ∧ d=q^(j+1) ∧ 2*d≤3*d.totient := by
  have ho := Nat.odd_iff.mp hodd
  rcases (totient_mod_four_iff d).mp hφ with h | ⟨q,j,hq,hres,h | h⟩
  · omega
  · refine ⟨q,j,hq,hres,h,?_⟩
    rw [h,Nat.totient_prime_pow_succ hq,pow_succ]
    have le : 2*q≤3*(q-1) := by omega
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (q^j) le
  · omega

end ChowlaConstructible


namespace ChowlaConstructible

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1

theorem pureState {t m v : ℕ} (odd : Odd m) (large : 1 < m) (power : m.totient=2^v)
    (h : T (2^(t+1)*m)) : ∃ d q j : ℕ, q.Prime ∧ q%4=3 ∧ d=q^(j+1) ∧
    2*d≤3*d.totient ∧ d.totient+2=2^t*m.totient ∧
    d+(2^t*2)*m+1=sig (2^(t+1))*sig m := by
  let n := 2^(t+1)*m
  let d := sig n-n-1
  have hc := (Nat.coprime_two_left.mpr odd).pow_left (t+1)
  have phi : n.totient=2^(t+v) := by
    dsimp [n]; rw [Nat.totient_mul hc, phi2, power, pow_add]
  have sigma : sig n=sig (2^(t+1))*sig m := sigmaMul hc
  have big : 4 < d := sigmaArgumentLarge (by omega) large odd
  obtain ⟨strict, eq⟩ := h
  change n+1 < sig n at strict
  change sig n.totient=n.totient+1+d.totient at eq
  have total : d+n+1=sig n := by dsimp [d]; omega
  have hs := sig2 (t+v)
  rw [phi] at eq
  rw [pow_succ] at hs
  have phid : d.totient+2=2^(t+v) := by omega
  have positive := Nat.totient_pos.mpr (show 0 < d by omega)
  have exponent : 2≤t+v := by
    by_contra! small
    have cases : t+v=0 ∨ t+v=1 := by omega
    rcases cases with a | b <;> simp [*] at phid <;> omega
  have four : 4∣(2:ℕ)^(t+v) := pow_dvd_pow 2 exponent
  have residue : d.totient%4=2 := by omega
  have ss := evenSigma odd large power
  have sn : Even (sig n) := sigma ▸ ss.mul_left _
  have ne : Even n := by exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : t+1≠0)) m)
  have sd : Odd d := by
    have e := Nat.even_iff.mp sn
    have e' := Nat.even_iff.mp ne
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨q,j,hq,qr,shape,le⟩ := oddPrimePower sd residue
  refine ⟨d,q,j,hq,qr,shape,le,?_,?_⟩
  · rwa [power,←pow_add]
  · rw [sigma] at total
    simpa only [n,pow_succ] using total

theorem highExponent {t m v : ℕ} (ht : 1≤t) (odd : Odd m) (large : 1 < m)
    (power : m.totient=2^v) : ¬ T (2^(t+1)*m) := by
  intro h
  obtain ⟨d,q,j,hq,qr,shape,le,phid,total⟩ := pureState odd large power h
  have u : 2≤(2:ℕ)^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have s : sig (2^(t+1))+1=2^t*4 := calc
    _ = 2^((t+1)+1) := sig2 (t+1)
    _ = _ := by ring
  have bound := Nat.mul_le_mul_left (sig (2^(t+1))) (sigmaLarge large)
  have scale := congrArg (fun z : ℕ => z*(m+1)) s
  have tot := Nat.mul_le_mul_left (2^t) (Nat.totient_le m)
  have uprod := Nat.mul_le_mul_right m u
  nlinarith only [le,phid,total,s,bound,scale,tot,uprod,u]

theorem twicePrime {m v : ℕ} (odd : Odd m) (hp : m.Prime) (power : m.totient=2^v) :
    ¬ T (2^(0+1)*m) := by
  intro h
  obtain ⟨d,q,j,hq,qr,shape,le,phid,total⟩ := pureState odd hp.one_lt power h
  rw [sigmaPrime hp] at total
  have s2 := sig2 1
  norm_num at s2 total phid
  have hsTwo : sig 2 = 3 := by omega
  rw [hsTwo] at total
  rw [Nat.totient_prime hp] at phid
  have m2 := hp.two_le
  have dval : d=m+2 := by omega
  have primePhi : d.totient=q^j*(q-1) := by rw [shape,Nat.totient_prime_pow_succ hq]
  have defect : d=d.totient+q^j := by
    rw [primePhi,shape,pow_succ]
    have e : q-1+1=q := by have := hq.two_le; omega
    simpa only [Nat.mul_add,Nat.mul_one] using (congrArg (fun z : ℕ => q^j*z) e).symm
  have pow5 : q^j=5 := by omega
  have jpos : j≠0 := by rintro rfl; norm_num at pow5
  have div5 : q∣5 := pow5 ▸ dvd_pow_self q jpos
  have eq := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp div5
  omega

end ChowlaConstructible


namespace ChowlaConstructible

open OMA.S_oeis_a132794

theorem evenPowOne {p j M : ℕ} (base : p^2 ≡ 1 [MOD M]) (even : Even j) :
    p^j ≡ 1 [MOD M] := by
  obtain ⟨r, hr⟩ := even
  rw [show j=2*r by omega,pow_mul]
  simpa only [one_pow] using base.pow r

theorem oddPowBase {p j M : ℕ} (base : p^2 ≡ 1 [MOD M]) (odd : Odd j) :
    p^j ≡ p [MOD M] := by
  obtain ⟨r, rfl⟩ := odd
  rw [pow_succ,pow_mul]
  simpa only [one_pow,one_mul] using (base.pow r).mul (Nat.ModEq.refl p)

theorem twiceObstruction {m d q j : ℕ} (odd : Odd m) (hq : q.Prime) (qr : q%4=3)
    (shape : d=q^(j+1)) (phid : d.totient+2=m.totient)
    (total : d+2*m+1=3*sig m) (sig4 : 4∣sig m) :
    ¬ 3∣m ∧ ¬ (m%3=1 ∧ 16∣m.totient) ∧ ¬ (8∣sig m ∧ m%4=1) := by
  have om := Nat.odd_iff.mp odd
  have d4 : d%4=1 := by omega
  have four : q^2 ≡ 1 [MOD 4] := by
    change q^2%4=1%4
    rw [pow_two,Nat.mul_mod,qr]
  have exp : Even (j+1) := by
    rcases Nat.even_or_odd (j+1) with he | ho
    · exact he
    · have e := oddPowBase four ho
      change q^(j+1)%4=q%4 at e
      rw [←shape] at e
      omega
  have jOdd : Odd j := Nat.odd_iff.mpr (by have := Nat.even_iff.mp exp; omega)
  have eight : q^2 ≡ 1 [MOD 8] := by
    change q^2%8=1%8
    rw [pow_two,Nat.mul_mod]
    rcases (show q%8=3 ∨ q%8=7 by omega) with h | h <;> rw [h] <;> decide
  have sq8 := evenPowOne eight exp
  change q^(j+1)%8=1%8 at sq8
  rw [←shape] at sq8
  refine ⟨?_,?_,by omega⟩
  · intro hm
    have bad : d%3=2 := by omega
    by_cases zero : q%3=0
    · have dv := (Nat.dvd_of_mod_eq_zero zero).trans (dvd_pow_self q (by omega : j+1≠0))
      rw [←shape] at dv
      omega
    · have base : q^2 ≡ 1 [MOD 3] := by
        change q^2%3=1%3
        rw [pow_two,Nat.mul_mod]
        rcases (show q%3=1 ∨ q%3=2 by omega) with h | h <;> rw [h] <;> decide
      have e := evenPowOne base exp
      change q^(j+1)%3=1%3 at e
      rw [←shape] at e
      omega
  · rintro ⟨hm,h16⟩
    have div : 3∣d := by omega
    rw [shape] at div
    have pq := (show Nat.Prime 3 by decide).dvd_of_dvd_pow div
    have q3 := (Nat.prime_dvd_prime_iff_eq (by decide) hq).mp pq
    subst q
    have cube := oddPowBase (show (3:ℕ)^2 ≡ 1 [MOD 8] by decide) jOdd
    change 3^j%8=3%8 at cube
    rw [shape,Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)] at phid
    omega

end ChowlaConstructible


namespace ChowlaConstructible

open OMA.S_oeis_a132794 OMA.R_oeis_a132794_R1

theorem twiceComposite {m v : ℕ} (odd : Odd m) (large : 1 < m) (comp : ¬ m.Prime)
    (power : m.totient=2^v) : ¬ T (2^(0+1)*m) := by
  intro h
  obtain ⟨d,q,j,hq,qr,shape,le,phid,total⟩ := pureState odd large power h
  have two : sig 2=3 := by have h2 := sig2 1; norm_num at h2; omega
  norm_num [two] at phid total
  obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (n:=m) (by omega)
  have kbig : 1 < k := by
    by_contra! hsmall
    interval_cases k <;> simp_all
  have kop := Nat.Odd.of_mul_right odd
  have pop := Nat.Odd.of_mul_left odd
  have hc := coprimeRest hp odd power
  have sm : sig (p*k)=(p+1)*sig k := by rw [sigmaMul hc,sigmaPrime hp]
  obtain ⟨w,kw⟩ := divisorTotient (dvd_mul_left k p) power
  have sk2 := even_iff_two_dvd.mp (evenSigma kop kbig kw)
  have p2 : 2∣p+1 := by have := Nat.odd_iff.mp pop; omega
  have sig4 : 4∣sig (p*k) := by rw [sm]; exact Nat.mul_dvd_mul p2 sk2
  obtain ⟨no3,noPair,noTriple⟩ := twiceObstruction odd hq qr shape phid total sig4
  have m4 := productOneModFour odd no3 power
  by_cases pk : k.Prime
  · obtain ⟨u,pu⟩ := divisorTotient (dvd_mul_right p k) power
    have p3 : p≠3 := fun he => no3 (he ▸ dvd_mul_right p k)
    have k3 : k≠3 := fun he => no3 (he ▸ dvd_mul_left k p)
    obtain ⟨p4,pr⟩ := largePrimeResidues hp pop p3 pu
    obtain ⟨k4,kr⟩ := largePrimeResidues pk kop k3 kw
    apply noPair
    constructor
    · rw [Nat.mul_mod,pr,kr]
    · rw [Nat.totient_mul hc,Nat.totient_prime hp,Nat.totient_prime pk]
      exact Nat.mul_dvd_mul (show 4∣p-1 by omega) (show 4∣k-1 by omega)
  · obtain ⟨s,sp,r,rfl⟩ := Nat.exists_prime_and_dvd (n:=k) (by omega)
    have rbig : 1 < r := by
      by_contra! hsmall
      interval_cases r <;> simp_all
    have hc2 := coprimeRest sp kop kw
    have s2 : 2∣s+1 := by have := Nat.odd_iff.mp (Nat.Odd.of_mul_left kop); omega
    obtain ⟨u,ru⟩ := divisorTotient (dvd_mul_left r s) kw
    have r2 := even_iff_two_dvd.mp (evenSigma (Nat.Odd.of_mul_right kop) rbig ru)
    apply noTriple ⟨?_,m4⟩
    rw [sm,sigmaMul hc2,sigmaPrime sp]
    exact Nat.mul_dvd_mul p2 (Nat.mul_dvd_mul s2 r2)

theorem noPureTotient {a m v : ℕ} (ha : 1≤a) (odd : Odd m) (large : 1 < m)
    (power : m.totient=2^v) : ¬ T (2^a*m) := by
  obtain ⟨t,rfl⟩ : ∃ t, a=t+1 := ⟨a-1, by omega⟩
  by_cases ht : t=0
  · subst t
    by_cases hp : m.Prime
    · exact twicePrime odd hp power
    · exact twiceComposite odd large hp power
  · exact highExponent (by omega) odd large power

end ChowlaConstructible

theorem OMA.solution : OMA.R_oeis_a132794_R1_H2_R3.H1 := by
  intro a m v ha ho hm hv
  exact ChowlaConstructible.noPureTotient ha ho hm hv
