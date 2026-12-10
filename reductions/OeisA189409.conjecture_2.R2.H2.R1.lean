import OMAReductions.R_OeisA189409_conjecture_2_R2
import Mathlib

/-!
# Squarefree Euler passes and repeated Wieferich divisors

Write P for the primorial and F=P/2. The Euler congruence on any prime
power r^e dividing P²+1 has the equivalent exponent 2 gcd(F²,(r-1)/4).
If e≥2 the prime r is Wieferich to base 2. A fixed r can occur only at
indices n≤r. Thus the original finiteness is equivalent to two questions,
one about squarefree terms and the other about a set of repeated primes.
The odd-order certificate implication and the fourth-order observation
are imported from the merged reduction by perturbedmuffin, PR 142578.
-/

namespace OMA.R_OeisA189409_conjecture_2_R2_H2_R1

open OeisA189409
open OMA.R_OeisA189409_conjecture_2_R2

/-- In a prime field every divisor F of the multiplicative group order has
a principal F-th root. In particular the converse to the merged primality
certificate does not need the base-two Euler test. -/
theorem witness_of_prime {N F : ℕ} (hp : N.Prime) (hf : 0<F) (div : F∣N-1) :
    ∃ w : ZMod N, w^F=1 ∧ ∀ q : ℕ, q.Prime → q∣F → IsUnit (w^(F/q)-1) := by
  let _ : Fact N.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod N)ˣ)
  have card : Nat.card (ZMod N)ˣ=N-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
  rw [card] at hg
  let w := g^(orderOf g/F)
  have ow : orderOf w=F := orderOf_pow_orderOf_div (orderOf_pos g).ne' (hg ▸ div)
  refine ⟨(w : ZMod N),?_,?_⟩
  · have e : w^F=1 := by rw [←ow,pow_orderOf_eq_one]
    exact congrArg (fun b : (ZMod N)ˣ => (b : ZMod N)) e
  · intro q hq _
    apply isUnit_iff_ne_zero.mpr
    intro zero
    have e : (w : ZMod N)^(F/q)=1 := sub_eq_zero.mp zero
    have eq : w^(F/q)=1 := Units.ext (by simpa using e)
    have small := Nat.div_lt_self hf hq.one_lt
    have posq : 0<F/q := Nat.div_pos (Nat.le_of_dvd hf ‹q∣F›) hq.pos
    have d := orderOf_dvd_of_pow_eq_one eq
    rw [ow] at d
    exact (Nat.not_le_of_lt small) (Nat.le_of_dvd posq d)

theorem certificate_iff {F : ℕ} (oddF : Odd F) :
    (∃ w : ZMod ((2*F)^2+1), w^F=1 ∧
        ∀ q : ℕ, q.Prime → q∣F → IsUnit (w^(F/q)-1)) ↔ ((2*F)^2+1).Prime := by
  constructor
  · rintro ⟨w,hw,ht⟩
    exact prime_of_odd_certificate oddF w hw ht
  · intro h
    have hf : 0<F := by obtain ⟨j,hj⟩ := oddF; omega
    apply witness_of_prime h hf
    simpa only [Nat.add_sub_cancel] using
      (show F ∣ (2*F)^2 from ⟨4*F,by ring⟩)

theorem euler_as_dvd (N E : ℕ) :
    (2:ZMod N)^E = -1 ↔ N ∣ 2^E+1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact ⟨fun h => by rw [h]; simp,eq_neg_of_add_eq_zero_left⟩

/-- If the Euler congruence holds on a prime power dividing 4F²+1,
the order of 2 on that entire prime power already divides r-1. In
particular a repeated prime must be a Wieferich prime to base 2. -/
theorem order_dvd_prime_sub_one {F r j : ℕ} (hr : r.Prime)
    (hd : r^(j+1)∣(2*F)^2+1)
    (good : (2:ZMod (r^(j+1)))^(2*F^2) = -1) :
    orderOf (2:ZMod (r^(j+1))) ∣ r-1 := by
  have rdiv : r∣(2*F)^2+1 := (dvd_pow_self r (by omega : j+1≠0)).trans hd
  have excluded : ¬r ∣ 4*F^2 := by
    intro h
    have v : r∣4*F^2+1 := by convert rdiv using 1; ring
    exact hr.not_dvd_one ((Nat.dvd_add_right h).mp v)
  have ne2 : r≠2 := by
    intro e
    apply excluded
    rw [e]
    exact dvd_mul_of_dvd_left (by decide : 2∣4) _
  have cp : Nat.Coprime 2 (r^(j+1)) :=
    ((Nat.coprime_primes Nat.prime_two hr).mpr ne2.symm).pow_right _
  have eu := Nat.ModEq.pow_totient cp
  have powtot : (2 : ZMod (r^(j+1)))^((r^(j+1)).totient) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr eu
  have dy := orderOf_dvd_of_pow_eq_one powtot
  rw [Nat.totient_prime_pow_succ hr] at dy
  let x : ZMod (r^(j+1)) := 2
  have full : x^(4*F^2)=1 := by
    rw [show 4*F^2=2*F^2*2 by ring,pow_mul,show x^(2*F^2)=-1 from good]; norm_num
  have od := orderOf_dvd_of_pow_eq_one full
  have cop : (orderOf x).Coprime r :=
    (hr.coprime_iff_not_dvd.mpr (fun h => excluded (h.trans od))).symm
  exact (cop.pow_right j).dvd_of_dvd_mul_left dy

/-- The local Euler exponent is 2 gcd(F²,(r-1)/4), even at r^k. -/
theorem shortened {F r j : ℕ} (oddF : Odd F) (hr : r.Prime)
    (hd : r^(j+1)∣(2*F)^2+1) :
    (2:ZMod (r^(j+1)))^(2*F^2)=-1 ↔
    (2:ZMod (r^(j+1)))^(2*Nat.gcd (F^2) ((r-1)/4))=-1 := by
  let x : ZMod (r^(j+1)) := 2
  let d := Nat.gcd (F^2) ((r-1)/4)
  have four := four_dvd_sub_one_of_even_sq_add_one (even_two_mul F) hr
    ((dvd_pow_self r (by omega : j+1≠0)).trans hd)
  have dj : d∣F^2 := Nat.gcd_dvd_left _ _
  obtain ⟨k,hk⟩ := dj
  have oddk : Odd k := by
    have h := oddF.pow (n := 2)
    rw [hk] at h
    exact (Nat.odd_mul.mp h).2
  have fac : 2*F^2=(2*d)*k := by rw [hk,Nat.mul_assoc]
  constructor
  · intro pass
    have d1 := order_dvd_prime_sub_one hr hd pass
    have pw : x^(4*F^2)=1 := by
      rw [show 4*F^2=2*F^2*2 by ring,pow_mul,show x^(2*F^2)=-1 from pass]; norm_num
    have g := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one pw) d1
    have dg : orderOf x∣4*d := by
      rw [show r-1=4*((r-1)/4) from (Nat.mul_div_cancel' four).symm,Nat.gcd_mul_left] at g
      exact g
    have hroot : (x^(2*d))^2=1 := by
      rw [←pow_mul,show 2*d*2=4*d by ring]
      exact orderOf_dvd_iff_pow_eq_one.mp dg
    obtain ⟨v,hv⟩ := oddk
    change x^(2*d)=-1
    calc x^(2*d) = (x^(2*d))^k := by
           simp only [hv,pow_succ (x^(2*d)) (2*v),pow_mul (x^(2*d)) 2 v,hroot,one_pow,one_mul]
         _ = -1 := by rw [←pow_mul,←fac]; exact pass
  · intro pass
    rw [fac,pow_mul,pass,oddk.neg_one_pow]

/-- The test for the full number is equivalent to the shortened congruences
at all its prime powers, including possible repeated prime factors. -/
theorem all_prime_powers {F : ℕ} (oddF : Odd F) :
    (2 : ZMod ((2*F)^2+1))^(2*F^2)=-1 ↔
    ∀ r j : ℕ, r.Prime → r^(j+1)∣(2*F)^2+1 →
      (2:ZMod (r^(j+1)))^(2*Nat.gcd (F^2) ((r-1)/4))=-1 := by
  constructor
  · intro pass r j hr hd
    apply (shortened oddF hr hd).mp
    exact (euler_as_dvd _ _).mpr (hd.trans ((euler_as_dvd _ _).mp pass))
  · intro localTests
    apply (euler_as_dvd _ _).mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r j hr hd
    cases j with
    | zero => simp
    | succ j => exact (euler_as_dvd _ _).mp ((shortened oddF hr hd).mpr (localTests r j hr hd))


theorem index_bound {r n : ℕ} (hr : r.Prime) (hd : r∣a n) : n≤r := by
  by_contra! large
  have idx : Nat.count Nat.Prime r<n := lt_of_le_of_lt (Nat.count_le Nat.Prime) large
  have d : r∣Nat.kthPrimorial n := by
    unfold Nat.kthPrimorial
    simpa only [Nat.nth_count hr] using Finset.dvd_prod_of_mem
      (Nat.nth Nat.Prime) (Finset.mem_range.mpr idx)
  have d2 : r∣(Nat.kthPrimorial n)^2 := d.trans (dvd_pow_self _ (by decide))
  exact hr.not_dvd_one ((Nat.dvd_add_right d2).mp hd)

theorem index_form {n : ℕ} (hn : 1≤n) :
    let F := Nat.kthPrimorial n/2
    Odd F ∧ a n=(2*F)^2+1 ∧ (Nat.kthPrimorial n)^2/2=2*F^2 := by
  obtain ⟨F,oddF,h⟩ := odd_half hn
  have half : Nat.kthPrimorial n / 2 = F := by omega
  dsimp only
  rw [half,a,h,show (2*F)^2=2*(2*F^2) by ring]
  exact ⟨oddF,rfl,by omega⟩

theorem index_certificate {n : ℕ} (hn : 1≤n) :
    (∃ w : ZMod (a n), w^(Nat.kthPrimorial n/2)=1 ∧
        ∀ q : ℕ, q.Prime → q∣Nat.kthPrimorial n/2 →
          IsUnit (w^((Nat.kthPrimorial n/2)/q)-1)) ↔ (a n).Prime := by
  obtain ⟨o,eq,_⟩ := index_form hn
  rw [eq]
  exact certificate_iff o

theorem index_tests {n : ℕ} (hn : 1≤n) :
    (2:ZMod (a n))^((Nat.kthPrimorial n)^2/2)=-1 ↔
    ∀ r j : ℕ, r.Prime → r^(j+1)∣a n →
      (2:ZMod (r^(j+1)))^(2*Nat.gcd ((Nat.kthPrimorial n/2)^2) ((r-1)/4))=-1 := by
  obtain ⟨o,eq,e⟩ := index_form hn
  rw [eq,e]
  exact all_prime_powers o

theorem repeated_wieferich {n r : ℕ} (hn : 1≤n) (hr : r.Prime) (hd : r^2∣a n)
    (pass : (2:ZMod (a n))^((Nat.kthPrimorial n)^2/2)=-1) :
    (2:ZMod (r^2))^(r-1)=1 := by
  obtain ⟨o,eq,e⟩ := index_form hn
  rw [eq,e] at pass
  rw [eq] at hd
  have localPass := (euler_as_dvd (r^2) _).mpr (hd.trans ((euler_as_dvd _ _).mp pass))
  exact orderOf_dvd_iff_pow_eq_one.mp (order_dvd_prime_sub_one (j:=1) hr hd localPass)

/-- At squarefree terms only the distinct prime divisors must be checked.
The exponent at r is at most (r-1)/2. -/
def H1 : Prop := Set.Finite {n : ℕ | 1≤n ∧ ¬(a n).Prime ∧ Squarefree (a n) ∧
    ∀ r : ℕ, r.Prime → r∣a n →
      (2:ZMod r)^(2*Nat.gcd ((Nat.kthPrimorial n/2)^2) ((r-1)/4))=-1}

/-- The repeated factors occurring in exceptional terms form a finite
set of base-two Wieferich primes. This is a finiteness claim on the primes
themselves. The occurrence test uses shortened exponents at prime powers. -/
def H2 : Prop := Set.Finite {r : ℕ | r.Prime ∧ (2:ZMod (r^2))^(r-1)=1 ∧
    ∃ n : ℕ, 1≤n ∧ r^2∣a n ∧ ∀ s j : ℕ, s.Prime → s^(j+1)∣a n →
      (2:ZMod (s^(j+1)))^(2*Nat.gcd ((Nat.kthPrimorial n/2)^2) ((s-1)/4))=-1}

theorem main : H1 → H2 → OMA.R_OeisA189409_conjecture_2_R2.H2 := by
  intro square repeated
  obtain ⟨R,bound⟩ := repeated.bddAbove
  apply (square.union (Set.finite_Iic R)).subset
  rintro n ⟨hn,pass,absent⟩
  have loc := (index_tests hn).mp pass
  by_cases sf : Squarefree (a n)
  · left
    refine ⟨hn,fun prime => absent ((index_certificate hn).mpr prime),sf,?_⟩
    intro r hr hd
    apply (euler_as_dvd _ _).mpr
    simpa only [Nat.zero_add,pow_one] using (euler_as_dvd _ _).mp (loc r 0 hr (by simpa using hd))
  · right
    rw [Nat.squarefree_iff_prime_squarefree] at sf
    push Not at sf
    obtain ⟨r,hr,div⟩ := sf
    have d2 : r^2∣a n := by simpa only [pow_two] using div
    have upper : r≤R := bound ⟨hr,repeated_wieferich hn hr d2 pass,n,hn,d2,loc⟩
    exact (index_bound hr ((dvd_pow_self r (by decide : 2≠0)).trans d2)).trans upper

theorem equivalence : OMA.R_OeisA189409_conjecture_2_R2.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro bad
    constructor
    · apply bad.subset
      rintro n ⟨hn,comp,sf,loc⟩
      refine ⟨hn,(index_tests hn).mpr ?_,fun hw => comp ((index_certificate hn).mp hw)⟩
      intro r j hr hd
      cases j with
      | zero =>
        apply (euler_as_dvd _ _).mpr
        simpa only [Nat.zero_add,pow_one] using (euler_as_dvd _ _).mp (loc r hr (by simpa using hd))
      | succ j =>
        have squareDiv : r^2∣a n := (pow_dvd_pow r (by omega : 2≤j+1+1)).trans hd
        exact ((Nat.squarefree_iff_prime_squarefree.mp sf) r hr (by simpa [pow_two] using squareDiv)).elim
    · obtain ⟨C,bound⟩ := (bad.image a).bddAbove
      apply (Set.finite_Iic C).subset
      rintro r ⟨hr,_,n,hn,d2,tests⟩
      have rdiv : r∣a n := (dvd_pow_self r (by decide : 2≠0)).trans d2
      have pos : 0<a n := by unfold a; omega
      have notprime : ¬(a n).Prime := by
        intro prime
        have same := (Nat.prime_dvd_prime_iff_eq hr prime).mp rdiv
        have le := Nat.le_of_dvd pos d2
        have two := hr.two_le
        rw [← same] at le
        nlinarith
      apply (Nat.le_of_dvd pos rdiv).trans
      apply bound
      exact Set.mem_image_of_mem a ⟨hn,(index_tests hn).mpr tests,
        fun w => notprime ((index_certificate hn).mp w)⟩
  · rintro ⟨s,r⟩
    exact main s r

end OMA.R_OeisA189409_conjecture_2_R2_H2_R1
