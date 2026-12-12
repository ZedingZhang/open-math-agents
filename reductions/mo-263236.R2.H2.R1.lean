import OMAReductions.R_mo_263236_R2

/-!
# Dyadic blocks and arithmetic filters for elementary harmonic sums

-- Credit: @ZedingZhang

Given a positive prefix a and t further binary digits, consider the integers
a * 2^t ≤ n < (a+1) * 2^t. For t ≥ 1, H1 constructs a set of exactly
∑_{i < d} choose(t,i) positions covering every 2-integral H(n,k) for
ALL a ≤ k ≤ a+d at once. On the complement each of these coefficients has
2-adic norm at least 2^(t*a+v₂(a!)). In particular for a=1, k=2 there is
only one candidate per binary length. Sparsity alone does not give finiteness.

The one-step identity H(n+1,j+1)-H(n,j+1)=H(n,j)/(n+1) is the key.
Start at the constant norm given by the vertex formula of R2.H1. The jump
across the middle has greater norm than every jump within either half.
The half chosen by the endpoint of larger norm therefore gains another
degree of constant large norm. Recurse on both halves and use Pascal.

The degree-two case is related to MathOverflow answer 263718 and to
Leonetti and Sanna, arXiv:1605.07424 (in particular their prefix k-1).
Here the construction works from every prefix through a range of degrees.

Two further filters remove possible indices without evaluating H. First,
the unsigned Stirling numerator is at most choose(n,k) * n^(n-k), excluding
a strip at the diagonal. Second, divide the factors of ∏ (i + 2^j X) by
their common powers of two. Modulo 2 the product is X^u (1+X)^b with
u=floor(n/2^(j+1)) and b=floor(n/2^j)-u. For integrality every such
coefficient of degree k must be even, even when the leading terms tie.

H1 and H2 are the block and parity lemmas, with proofs prepared separately.
H3 concerns just one position per binary length. H4 is the remaining
divisibility problem in higher degrees, subject to all these filters.
-/

namespace OMA.R_mo_263236_R2_H2_R1

open Finset OMA.S_mo_263236

/-- Block localization. P t m j d is the list of possible exceptions in the
interval of length 2^t starting at m, starting the comparison in degree j
and taking d further degrees. The endpoint comparisons fix P uniquely. -/
def H1 : Prop :=
  ∃ P : ℕ → ℕ → ℕ → ℕ → Finset ℕ,
    (∀ m j d, P 0 m j d = if d = 0 then ∅ else {m}) ∧
    (∀ t m j d,
      let p := if padicNorm 2 (H (m+2^t) (j+1)) ≤ padicNorm 2 (H (m+2^t-1) (j+1))
        then (m,m+2^t) else (m+2^t,m)
      P (t+1) m j d = if d = 0 then ∅ else
        P t p.1 (j+1) (d-1) ∪ P t p.2 j d) ∧
    (∀ t m j d, (P t m j d).card = ∑ i ∈ range d, t.choose i) ∧
    (∀ a t d n : ℕ, 1 ≤ a → 1 ≤ t → a*2^t ≤ n → n < (a+1)*2^t →
      n ∉ P t (a*2^t) a d → ∀ i : ℕ, i ≤ d →
        (2:ℚ)^(t*a + padicValNat 2 a.factorial) ≤ padicNorm 2 (H n (a+i)))

/-- When the Stirling numerator is divisible by the full 2-part of n!,
the leading terms at every dyadic scale occur an even number of times. -/
def H2 : Prop :=
  ∀ n k j : ℕ, 2 ≤ n → 0 < k →
    2^padicValNat 2 n.factorial ∣ (n+1).stirlingFirst (k+1) →
    let u := n / 2^(j+1)
    u ≤ k → 2 ∣ (n / 2^j - u).choose (k-u)

/-- The degree-two question along a single explicitly chosen position
per binary length. The recurrence keeps the half with the smaller
endpoint norm, breaking ties in favour of the right half. -/
def H3 : Prop :=
  ∀ F : ℕ → ℕ → Finset ℕ,
    (∀ m, F 0 m = {m}) →
    (∀ t m, F (t+1) m =
      if padicNorm 2 (H (m+2^t) 2) ≤ padicNorm 2 (H (m+2^t-1) 2)
      then F t (m+2^t) else F t m) →
    ∃ R : ℕ, ∀ t : ℕ, R ≤ t → ∀ n ∈ F t (2^t),
      ¬ 2^padicValNat 2 n.factorial ∣ (n+1).stirlingFirst 3

/-- Higher-degree divisibility after the size, parity and block tests. -/
def H4 : Prop :=
  ∀ P : ℕ → ℕ → ℕ → ℕ → Finset ℕ,
    (∀ m j d, P 0 m j d = if d = 0 then ∅ else {m}) →
    (∀ t m j d,
      let p := if padicNorm 2 (H (m+2^t) (j+1)) ≤ padicNorm 2 (H (m+2^t-1) (j+1))
        then (m,m+2^t) else (m+2^t,m)
      P (t+1) m j d = if d = 0 then ∅ else
        P t p.1 (j+1) (d-1) ∪ P t p.2 j d) →
    {p : ℕ × ℕ | 3 ≤ p.2 ∧ p.2 < p.1 ∧
      2^padicValNat 2 p.1.factorial ≤ p.1.choose p.2 * p.1^(p.1-p.2) ∧
      (∀ j : ℕ, let u := p.1 / 2^(j+1)
        u ≤ p.2 → 2 ∣ (p.1 / 2^j - u).choose (p.2-u)) ∧
      (∀ a t : ℕ, 1 ≤ a → 1 ≤ t → a*2^t ≤ p.1 → p.1 < (a+1)*2^t →
        a ≤ p.2 → p.1 ∈ P t (a*2^t) a (p.2-a)) ∧
      2^padicValNat 2 p.1.factorial ∣ (p.1+1).stirlingFirst (p.2+1)}.Finite

-- Adapted to rational values.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos394.erdos_394.variants.hall_bound.lean#L1462-L1496 (via LTS Wiki)
theorem elementarySum_insert_succ {α : Type} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∉ s) (x : α → ℚ) (j : ℕ) :
    (∑ u ∈ (insert a s).powersetCard (j+1), ∏ y ∈ u, x y) =
      (∑ u ∈ s.powersetCard (j+1), ∏ y ∈ u, x y) +
        x a * (∑ u ∈ s.powersetCard j, ∏ y ∈ u, x y) := by
  rw [Finset.powersetCard_succ_insert ha]
  have hd : Disjoint (s.powersetCard (j + 1))
      ((s.powersetCard j).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro t ht htimg
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp htimg
    have hsub : insert a u ⊆ s := (Finset.mem_powersetCard.mp ht).1
    exact ha (hsub (Finset.mem_insert_self a u))
  rw [Finset.sum_union hd]
  have hinj : Set.InjOn (insert a)
      (↑(s.powersetCard j) : Set (Finset α)) := by
    intro u hu v hv huv
    have hua : a ∉ u := by
      intro hau
      exact ha ((Finset.mem_powersetCard.mp hu).1 hau)
    have hva : a ∉ v := by
      intro hav
      exact ha ((Finset.mem_powersetCard.mp hv).1 hav)
    calc
      u = (insert a u).erase a := (Finset.erase_insert hua).symm
      _ = (insert a v).erase a := by rw [huv]
      _ = v := Finset.erase_insert hva
  rw [Finset.sum_image hinj, mul_sum]
  apply congrArg ((∑ u ∈ s.powersetCard (j+1), ∏ y ∈ u, x y) + ·)
  apply Finset.sum_congr rfl
  intro u hu
  have hua : a ∉ u := by
    intro hau
    exact ha ((Finset.mem_powersetCard.mp hu).1 hau)
  rw [Finset.prod_insert hua]

lemma stepH (n k : ℕ) : H (n+1) (k+1) = H n (k+1) + H n k / (↑(n+1) : ℚ) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc,mem_insert]
    omega
  have ha : n+1 ∉ Icc 1 n := by simp
  unfold H
  rw [h]
  simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using
    (elementarySum_insert_succ ha (fun i => 1 / (i : ℚ)) k)

lemma norm_small {q : ℚ} (v : 0 ≤ padicValRat 2 q) : padicNorm 2 q ≤ 1 := by
  by_cases h : q = 0
  · simp [h]
  rw [padicNorm.eq_zpow_of_nonzero h]
  exact zpow_le_one_of_nonpos₀ (by norm_num) (neg_nonpos.mpr v)

lemma stirling (n k : ℕ) :
    H n k * (n.factorial : ℚ) = ((n+1).stirlingFirst (k+1) : ℚ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [H,Nat.stirlingFirst_self]
    | succ k =>
      have e : (Icc 1 0 : Finset ℕ).powersetCard (k+1) = ∅ := by
        rw [← not_nonempty_iff_eq_empty, powersetCard_nonempty]
        simp
      unfold H
      rw [e, sum_empty,Nat.stirlingFirst_eq_zero_of_lt (by omega)]
      simp
  | succ n ih =>
    cases k with
    | zero => rw [Nat.stirlingFirst_one_right]; simp [H]
    | succ k =>
      rw [stepH,Nat.factorial_succ,Nat.stirlingFirst_succ_succ (n+1) (k+1)]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← ih (k+1), ← ih k]
      have nz : ((n+1:ℕ) : ℚ) ≠ 0 := by positivity
      field_simp

lemma stirling_pos (n k : ℕ) (hk : k ≤ n) : 0 < (n+1).stirlingFirst (k+1) := by
  induction n generalizing k with
  | zero =>
    have t : k = 0 := by omega
    simp [t,Nat.stirlingFirst_self]
  | succ n ih =>
    cases k with
    | zero => rw [Nat.stirlingFirst_one_right]; exact Nat.factorial_pos _
    | succ k =>
      rw [Nat.stirlingFirst_succ_succ (n+1) (k+1)]
      exact Nat.add_pos_right _ (ih k (by omega))

lemma stirling_le (n k : ℕ) (hk : k ≤ n) :
    (n+1).stirlingFirst (k+1) ≤ n.choose k * n^(n-k) := by
  induction n generalizing k with
  | zero =>
    have t : k = 0 := by omega
    simp [t,Nat.stirlingFirst_self]
  | succ n ih =>
    cases k with
    | zero => simpa [Nat.stirlingFirst_one_right] using Nat.factorial_le_pow (n+1)
    | succ k =>
      rcases (Nat.le_of_succ_le_succ hk).eq_or_lt with eq | lt
      · subst k
        simp [Nat.stirlingFirst_self]
      rw [Nat.stirlingFirst_succ_succ (n+1) (k+1),
        Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,
        add_mul (n.choose k) (n.choose k.succ),add_comm (n.choose k * _)]
      apply Nat.add_le_add
      · calc
          (n+1) * n.succ.stirlingFirst (k+1+1)
              ≤ (n+1) * (n.choose (k+1) * (n+1)^(n-(k+1))) := by
                apply Nat.mul_le_mul_left
                exact (ih _ lt).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
          _ = n.choose (k+1) * (n+1)^(n-k) := by
                rw [show n-k = n-(k+1)+1 by omega, pow_succ]
                ring
      · exact (ih k lt.le).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

lemma necessary (n k : ℕ) (hk : k ≤ n) (hv : 0 ≤ padicValRat 2 (H n k)) :
    2 ^ padicValNat 2 n.factorial ∣ (n+1).stirlingFirst (k+1) ∧
    2 ^ padicValNat 2 n.factorial ≤ n.choose k * n^(n-k) := by
  have pos := stirling_pos n k hk
  have fact : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : ((n+1).stirlingFirst (k+1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
  have h : H n k = ((n+1).stirlingFirst (k+1) : ℚ) / (n.factorial : ℚ) :=
    (eq_div_iff fact).mpr (stirling n k)
  rw [h,padicValRat.div hn fact,padicValRat.of_nat,padicValRat.of_nat] at hv
  have dv : 2 ^ padicValNat 2 n.factorial ∣ (n+1).stirlingFirst (k+1) :=
    (padicValNat_dvd_iff_le pos.ne').mpr (by omega)
  exact ⟨dv,(Nat.le_of_dvd pos dv).trans (stirling_le n k hk)⟩

theorem strip (n k : ℕ) (hk : k ≤ n) (hc : n^(2*(n-k)) < 2^(n/2)) :
    padicValRat 2 (H n k) < 0 := by
  by_contra! h
  have f : n/2 ≤ padicValNat 2 n.factorial := by
    have a : n/2 ≤ padicValNat 2 (2*(n/2)).factorial := by
      rw [padicValNat_factorial_mul]
      omega
    exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
      (((padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mpr a).trans
        (Nat.factorial_dvd_factorial (Nat.mul_div_le _ _)))
  have c := Nat.choose_le_pow n (n-k)
  rw [Nat.choose_symm hk] at c
  apply hc.not_ge
  calc
    (2:ℕ)^(n/2) ≤ 2 ^ padicValNat 2 n.factorial := Nat.pow_le_pow_right (by decide) f
    _ ≤ n.choose k * n^(n-k) := (necessary n k hk h).2
    _ ≤ n^(n-k) * n^(n-k) := Nat.mul_le_mul_right _ c
    _ = n^(2*(n-k)) := by rw [two_mul,pow_add]

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_263236_R2.H2 := by
  rintro ⟨P,base,step,count,control⟩ parity two large
  have nil (t m j : ℕ) : P t m j 0 = ∅ := by
    apply card_eq_zero.mp
    rw [count]
    simp
  have f0 (m : ℕ) : P 0 m 1 1 = {m} := by simp [base]
  have fs (t m : ℕ) : P (t+1) m 1 1 =
      if padicNorm 2 (H (m+2^t) 2) ≤ padicNorm 2 (H (m+2^t-1) 2)
      then P t (m+2^t) 1 1 else P t m 1 1 := by
    rw [step]
    simp only [one_ne_zero, if_false, Nat.sub_self, nil, empty_union,
      show (1:ℕ)+1 = 2 by rfl]
    split <;> rfl
  obtain ⟨R,singles⟩ := two (fun t m => P t m 1 1) f0 fs
  apply ((large P base step).union ((Set.finite_Iic ((2:ℕ)^R)).prod
    (Set.finite_singleton (2:ℕ)))).subset
  rintro ⟨n,k⟩ ⟨hk,lt,_,hv⟩
  change 2 ≤ k at hk
  change k < n at lt
  change 0 ≤ padicValRat 2 (H n k) at hv
  obtain ⟨dv,sz⟩ := necessary n k lt.le hv
  have route (a t : ℕ) (ha : 1 ≤ a) (ht : 1 ≤ t)
      (lo : a*2^t ≤ n) (hi : n < (a+1)*2^t) (ak : a ≤ k) :
      n ∈ P t (a*2^t) a (k-a) := by
    by_contra ex
    have b := control a t (k-a) n ha ht lo hi ex (k-a) le_rfl
    rw [Nat.add_sub_of_le ak] at b
    have : 1 ≤ t*a := Nat.mul_pos ht ha
    exact (one_lt_pow₀ (by norm_num : (1:ℚ) < 2)
      (show t*a + padicValNat 2 a.factorial ≠ 0 by omega)).not_ge (b.trans (norm_small hv))
  by_cases three : 3 ≤ k
  · exact Or.inl ⟨three,lt,sz,fun j => parity n k j (by omega) (by omega) dv,route,dv⟩
  have kk : k = 2 := by omega
  subst k
  right
  refine ⟨Set.mem_Iic.mpr ?_, rfl⟩
  let t := Nat.log 2 n
  have lo : 2^t ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hi : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  by_cases ge : R ≤ t
  · have ht : 1 ≤ t := Nat.log_pos (by decide) (by omega)
    have q := route 1 t (by decide) ht (by simpa using lo)
      (by rw [show (1+1:ℕ) = 2 by rfl,← pow_succ']; exact hi) (by decide)
    rw [one_mul] at q
    exact (singles t ge n q dv).elim
  · exact hi.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

end OMA.R_mo_263236_R2_H2_R1
