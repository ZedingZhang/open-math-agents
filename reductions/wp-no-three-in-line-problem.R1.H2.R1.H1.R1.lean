import OMAReductions.R_wp_no_three_in_line_problem_R1_H2_R1
import Mathlib

/-!
# Quarter-turn symmetry in a connected grid with two points per row and column

The parent splits the no-three-in-line conjecture by the cycle structure of the
relative permutation. For a single cycle, we classify all quarter-turn symmetric
configurations, without any collinearity hypothesis, by one cyclic ordering.
If the side is 4h+2, the matchings are its h and h+1 powers, up to interchange.
Symmetry terminology follows Achim Flammenkamp, The No-Three-in-Line Problem,
https://wwwhomes.uni-bielefeld.de/achim/no3in/readme.html .
-/

namespace OMA.R_wp_no_three_in_line_problem_R1_H2_R1_H1_R1

open Equiv Equiv.Perm

variable {α : Type*} [Fintype α]

omit [Fintype α] in
private theorem moved {p q : Perm α} (disjoint : ∀ i, p i ≠ q i) (x : α) :
    (p⁻¹*q) x ≠ x := by
  intro h
  exact disjoint x (by simpa using (congrArg p h).symm)

/-- A single alternating cycle admits exactly its original two perfect matchings. -/
theorem only_matchings {p q t : Perm α} (disjoint : ∀ i, p i ≠ q i)
    (cyc : IsCycle (q.trans p.symm)) (selects : ∀ i, t i = p i ∨ t i = q i) :
    t=p ∨ t=q := by
  classical
  change (p⁻¹*q).IsCycle at cyc
  by_cases e : t=p
  · exact Or.inl e
  right
  obtain ⟨x,hx⟩ : ∃ x, t x ≠ p x := by
    by_contra! h
    exact e (Equiv.ext h)
  let s := p⁻¹*q
  have step (i) (h : t i = q i) : t (s i) = q (s i) := by
    refine (selects _).resolve_left (fun bad => ?_)
    have : t (s i) = t i := by simpa [s,h] using bad
    exact moved disjoint i (t.injective this)
  have forward (k : ℕ) : t ((s^k) x) = q ((s^k) x) := by
    induction k with
    | zero => simpa using (selects x).resolve_left hx
    | succ k ih => simpa only [pow_succ',mul_apply] using step _ ih
  ext y
  obtain ⟨k,h⟩ := cyc.exists_pow_eq (moved disjoint x) (moved disjoint y)
  exact h ▸ forward k

private theorem central_power [Nonempty α] {s u : Perm α} (cyc : s.IsCycle)
    (mov : ∀ i, s i ≠ i) (comm : Commute u s) : ∃ k < orderOf s, u=s^k := by
  classical
  let a : α := Classical.choice inferInstance
  obtain ⟨k,lt,hk⟩ := (cyc.sameCycle (mov a) (mov (u a))).exists_pow_eq'
  refine ⟨k,lt,Equiv.ext (fun x => ?_)⟩
  obtain ⟨j,hj⟩ := cyc.exists_pow_eq (mov a) (mov x)
  rw [← hj]
  calc u ((s^j) a) = (s^j) (u a) := Equiv.congr_fun (comm.pow_right j).eq a
       _ = (s^j) ((s^k) a) := by rw [hk]
       _ = (s^k) ((s^j) a) := Equiv.congr_fun (Commute.pow_pow_self s j k).eq a

private theorem reverser_sq {s u : Perm α} (cyc : s.IsCycle)
    (mov : ∀ x, s x ≠ x) (reverses : SemiconjBy u s s⁻¹) : u*u=1 := by
  ext x
  obtain ⟨i,hi⟩ := cyc.exists_pow_eq (mov x) (mov (u x))
  calc u (u x) = u ((s^i) x) := by rw [hi]
       _ = (s⁻¹^i) (u x) := Equiv.congr_fun (reverses.pow_right i).eq x
       _ = x := by rw [← hi, inv_pow]; exact (s^i).symm_apply_apply x

/-- Classify a connected pair of matchings invariant under the quarter
turn (i,j) ↦ (j,r i), for any nonidentity involution r. Both matchings
are consecutive powers of one full cycle; its half power must equal r. -/
theorem quarter_turn_normal_form [Nonempty α] {p q r : Perm α}
    (disjoint : ∀ i, p i ≠ q i) (cyc : IsCycle (q.trans p.symm))
    (invol : r*r=1) (nontriv : r≠1)
    (rp : ∀ i, r i=p (p i) ∨ r i=q (p i))
    (rq : ∀ i, r i=p (q i) ∨ r i=q (q i)) :
    let n := Fintype.card α
    let h := (n-2)/4
    n % 4 = 2 ∧ ∃ t : Perm α, t.IsCycle ∧ (∀ i, t i≠i) ∧
      r=t^(n/2) ∧ ((p=t^h ∧ q=t^(h+1)) ∨ (q=t^h ∧ p=t^(h+1))) := by
  classical
  let s := p⁻¹*q
  change s.IsCycle at cyc
  have mov (x) : s x≠x := moved disjoint x
  have turn (t : Perm α) (h : ∀ i, r i=p (t i) ∨ r i=q (t i)) :
      r=p*t ∨ r=q*t := by
    have h' : ∀ i, (r*t⁻¹) i=p i ∨ (r*t⁻¹) i=q i := by
      intro i
      simpa [mul_apply] using h (t⁻¹ i)
    rcases only_matchings disjoint cyc h' with hp|hq
    · left; rw [← hp]; group
    · right; rw [← hq]; group
  have pq : p≠q := fun h => disjoint (Classical.choice inferInstance) (h ▸ rfl)
  have sq : p*s=q := by dsimp [s]; group
  rcases turn p rp with hp|hp <;> rcases turn q rq with hq|hq
  · exact (pq (mul_left_cancel (hp.symm.trans hq))).elim
  · have rev : SemiconjBy p s s⁻¹ := by
      have hsq : p*p=(p*s)*(p*s) := by rw [sq,← hp,← hq]
      have k : p=s*p*s := by apply mul_left_cancel (a := p); simpa only [mul_assoc] using hsq
      change p*s=s⁻¹*p
      calc p*s = s⁻¹*(s*p*s) := by group
           _ = s⁻¹*p := by rw [← k]
    exact (nontriv (hp.trans (reverser_sq cyc mov rev))).elim
  · have comm : Commute p s := by
      change p*s=s*p
      apply mul_left_cancel (a := p)
      rw [← mul_assoc p s p, sq]
      exact hq.symm.trans hp
    obtain ⟨k,small,hk⟩ := central_power cyc mov comm
    have hr : r=s^(2*k+1) := by
      rw [hq,← sq,hk,← mul_assoc,← pow_add,← pow_succ]
      congr 1
      omega
    have support : s.support=Finset.univ := by ext x; simp [mov x]
    have ord : orderOf s=Fintype.card α := by rw [cyc.orderOf,support,Finset.card_univ]
    have hd : Fintype.card α ∣ 2*(2*k+1) := by
      rw [← ord,orderOf_dvd_iff_pow_eq_one]
      rw [two_mul (2*k+1),pow_add,← hr]
      exact invol
    have nd : ¬ Fintype.card α ∣ 2*k+1 := by
      rw [← ord,orderOf_dvd_iff_pow_eq_one,← hr]
      exact nontriv
    have even : 2 ∣ Fintype.card α := by
      by_contra h
      have hc : Nat.Coprime (Fintype.card α) 2 :=
        Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
      exact nd (hc.dvd_of_dvd_mul_left hd)
    have notfour : ¬ 4 ∣ Fintype.card α := by
      intro h
      have := h.trans hd
      omega
    let n := Fintype.card α
    let h := (n-2)/4
    have mod4 : n%4=2 := by dsimp [n]; omega
    have size : n=4*h+2 := by dsimp [h]; omega
    have small' : k<n := by simpa [ord,n] using small
    have ordpow : s^n=1 := by rw [←show orderOf s=n from ord,pow_orderOf_eq_one]
    have poss : k=h ∨ k=h+n/2 := by
      change n ∣ 2*(2*k+1) at hd
      obtain ⟨m,hm⟩ := hd
      have bound : m<4 := by
        by_contra! bad
        have := Nat.mul_le_mul_left n bad
        omega
      interval_cases m <;> simp only [Nat.mul_zero,Nat.mul_succ] at hm
      all_goals omega
    have qk : q=s^(k+1) := by rw [←sq,hk,pow_succ]
    have invpow {a b : ℕ} (hab : a+b=n) : (s⁻¹)^a=s^b := by
      have eq : s^a*s^b=1 := by rw [←pow_add,hab,ordpow]
      rw [inv_pow]
      calc (s^a)⁻¹ = (s^a)⁻¹*1 := (mul_one _).symm
           _ = s^b := by rw [←eq]; group
    refine ⟨mod4,?_⟩
    rcases poss with hk₁ | hk₂
    · have half : 2*k+1=n/2 := by omega
      exact ⟨s,cyc,mov,half ▸ hr,Or.inl ⟨hk.trans (congrArg (fun j : ℕ => s^j) hk₁),
        qk.trans (congrArg (fun j : ℕ => s^(j+1)) hk₁)⟩⟩
    · have half : 2*k+1=n/2+n := by omega
      have rr : r=s^(n/2) := by rw [hr,half,pow_add,ordpow,mul_one]
      have imov (i : α) : s⁻¹ i≠i := by
        intro eq
        exact mov i (by simpa using (congrArg s eq).symm)
      refine ⟨s⁻¹,cyc.inv,imov,rr.trans (invpow (a := n/2) (b := n/2) (by omega)).symm,
        Or.inr ⟨qk.trans (invpow (by omega : h+(k+1)=n)).symm,
                hk.trans (invpow (by omega : h+1+k=n)).symm⟩⟩
  · exact (pq (mul_left_cancel (hp.symm.trans hq))).elim


open OMA.S_wp_no_three_in_line_problem

theorem row_membership {n : ℕ} (p q : Perm (Fin n)) (i j : Fin n) :
    (i,j) ∈ ((Finset.univ.image fun a => (a,p a)) ∪
      (Finset.univ.image fun a => (a,q a))) ↔ j=p i ∨ j=q i := by
  constructor
  · intro mem
    rcases Finset.mem_union.mp mem with h|h
    · obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
      cases e
      exact Or.inl rfl
    · obtain ⟨a,_,e⟩ := Finset.mem_image.mp h
      cases e
      exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- The configurations for which a quarter turn moves at least one point
outside the set still have to be excluded for large side lengths. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p q : Equiv.Perm (Fin n),
    (∀ i, p i ≠ q i) → Equiv.Perm.IsCycle (q.trans p.symm) →
    let S := (Finset.univ.image fun i => (i,p i)) ∪ (Finset.univ.image fun i => (i,q i))
    (∃ z ∈ S, (z.2,z.1.rev) ∉ S) → NoThreeInLine S → False

/-- In the remaining branch there is just one permutation. It traverses
the whole grid index set, its half power is reversal, and the two required
shifts along the cycle are fixed functions of the side length. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n%4=2 → ∀ t : Equiv.Perm (Fin n),
    Equiv.Perm.IsCycle t → (∀ i, t i ≠ i) → Fin.revPerm=t^(n/2) →
    let h := (n-2)/4
    NoThreeInLine ((Finset.univ.image fun i => (i,(t^h) i)) ∪
      (Finset.univ.image fun i => (i,(t^(h+1)) i))) → False

theorem main : H1 → H2 → OMA.R_wp_no_three_in_line_problem_R1_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 2 (max A B),?_⟩
  intro n hn p q distinct cycle free
  let S := (Finset.univ.image fun i => (i,p i)) ∪ (Finset.univ.image fun i => (i,q i))
  by_cases asymmetric : ∃ z ∈ S, (z.2,z.1.rev) ∉ S
  · exact hA n (by omega) p q distinct cycle asymmetric free
  have closed (z : Fin n × Fin n) (mem : z∈S) : (z.2,z.1.rev)∈S :=
    Classical.byContradiction fun outside => asymmetric ⟨z,mem,outside⟩
  let _ : NeZero n := ⟨by omega⟩
  have invol : (@Fin.revPerm n)*Fin.revPerm=1 := Equiv.ext (fun i => Fin.rev_rev i)
  have nontriv : (@Fin.revPerm n)≠1 := by
    intro bad
    have e := congrArg Fin.val (Equiv.congr_fun bad (0 : Fin n))
    change n-(0+1)=0 at e
    omega
  have rp (i : Fin n) := (row_membership p q _ _).mp
    (closed _ ((row_membership p q i (p i)).mpr (Or.inl rfl)))
  have rq (i : Fin n) := (row_membership p q _ _).mp
    (closed _ ((row_membership p q i (q i)).mpr (Or.inr rfl)))
  obtain ⟨mod4,t,cyc,mov,half,shifts⟩ :=
    quarter_turn_normal_form distinct cycle invol nontriv rp rq
  simp only [Fintype.card_fin] at mod4 half shifts
  have ruled := hB n (by omega) mod4 t cyc mov half
  rcases shifts with ⟨hp,hq⟩|⟨hq,hp⟩
  · rw [hp,hq] at free
    exact ruled free
  · rw [hp,hq] at free
    apply ruled
    rw [Finset.union_comm]
    exact free

/-- Both residual statements are necessary as well. Consecutive powers
of a fixed-point-free cycle always give disjoint permutation matchings
whose relative permutation is that same cycle. -/
theorem equivalence : OMA.R_wp_no_three_in_line_problem_R1_H2_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · rintro ⟨N,original⟩
    constructor
    · exact ⟨N,fun n hn p q d cyc _ free => original n hn p q d cyc free⟩
    · refine ⟨N,?_⟩
      intro n hn _ t cyc mov _ h free
      apply original n hn (t^h) (t^(h+1)) _ _ free
      · intro i e
        rw [pow_succ] at e
        exact mov i ((t^h).injective e).symm
      · change Equiv.Perm.IsCycle ((t^h)⁻¹*t^(h+1))
        simpa only [pow_succ,inv_mul_cancel_left] using cyc
  · rintro ⟨ha,hb⟩
    exact main ha hb

end OMA.R_wp_no_three_in_line_problem_R1_H2_R1_H1_R1
