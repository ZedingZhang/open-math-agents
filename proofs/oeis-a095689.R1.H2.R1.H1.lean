import OMAReductions.R_oeis_a095689_R1_H2_R1

-- Step oeis-a095689.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a095689.R1.H2.R1
-- Credit: @ZedingZhang
-- Surjectivity of the greedy 3-AP-avoiding permutation A094870, following the proof of
-- Theorem 3.1 in P. Hegarty, "Permutations avoiding arithmetic patterns",
-- Electron. J. Combin. 11 (2004) #R39: first `2 b(N) < 3 N`, then `n` occurs among
-- `b 1, …, b (4n)` by an injective counting argument.

namespace OMA.A094870Surj

open OMA.S_oeis_a095689

theorem terms_succ (m : ℕ) : ∃ x, terms (m + 1) = terms m ++ [x] := by
  cases m with
  | zero => exact ⟨1, rfl⟩
  | succ n => exact ⟨_, rfl⟩

theorem length_terms (m : ℕ) : (terms m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨x, hx⟩ := terms_succ m
    simp [hx, ih]

theorem terms_succ' (m : ℕ) : terms (m + 1) = terms m ++ [A094870 (m + 1)] := by
  obtain ⟨x, hx⟩ := terms_succ m
  have : A094870 (m + 1) = x := by simp [A094870, hx]
  rw [this, hx]

theorem getD_terms : ∀ m j : ℕ, j < m → (terms m).getD j 0 = A094870 (j + 1) := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    rw [terms_succ' m]
    rcases Nat.lt_or_ge j m with h | h
    · rw [List.getD_append _ _ _ _ (by rw [length_terms]; exact h)]
      exact ih j h
    · have hj' : j = m := by omega
      subst hj'
      rw [List.getD_append_right _ _ _ _ (by rw [length_terms])]
      simp [length_terms]

theorem mem_terms {m t : ℕ} : t ∈ terms m ↔ ∃ j, j < m ∧ A094870 (j + 1) = t := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [length_terms] at hj
    refine ⟨j, hj, ?_⟩
    rw [← getD_terms m j hj]
    simp [List.getD_eq_getElem?_getD, hj, length_terms]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, by rw [length_terms]; exact hj, ?_⟩
    rw [← getD_terms m j hj]
    simp [List.getD_eq_getElem?_getD, hj, length_terms]

/-- The set whose least element is `A094870 (n + 2)`, written with `A094870`. -/
def S (n : ℕ) : Set ℕ :=
  {t | 0 < t ∧ t ∉ terms (n + 1) ∧ ∀ i : ℕ, 1 ≤ i → 2 * i < n + 2 →
    (t : ℤ) - (A094870 (n + 2 - i) : ℤ) ≠
      (A094870 (n + 2 - i) : ℤ) - (A094870 (n + 2 - 2 * i) : ℤ)}

theorem set_eq (n : ℕ) :
    {t : ℕ | 0 < t ∧ t ∉ terms (n + 1) ∧ ∀ i : ℕ, 1 ≤ i → 2 * i < n + 2 →
      (t : ℤ) - ((terms (n + 1)).getD (n + 1 - i) 0 : ℤ) ≠
        ((terms (n + 1)).getD (n + 1 - i) 0 : ℤ) - ((terms (n + 1)).getD (n + 1 - 2 * i) 0 : ℤ)}
      = S n := by
  ext t
  simp only [S, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun hi => imp_congr_right fun h2 => ?_
  rw [getD_terms (n + 1) (n + 1 - i) (by omega), getD_terms (n + 1) (n + 1 - 2 * i) (by omega)]
  have e1 : n + 1 - i + 1 = n + 2 - i := by omega
  have e2 : n + 1 - 2 * i + 1 = n + 2 - 2 * i := by omega
  rw [e1, e2]

theorem A_step (n : ℕ) : A094870 (n + 2) = sInf (S n) := by
  rw [← set_eq n]
  show (terms (n + 2)).getLastD 0 = _
  rw [terms]
  simp

theorem getD_le_sum : ∀ (l : List ℕ) (j : ℕ), l.getD j 0 ≤ l.sum
  | [], j => by simp
  | x :: l, 0 => by simp
  | x :: l, j + 1 => by
    have := getD_le_sum l j
    simp only [List.getD_cons_succ, List.sum_cons]
    omega

theorem S_nonempty (n : ℕ) : (S n).Nonempty := by
  rw [← set_eq n]
  refine ⟨2 * (terms (n + 1)).sum + 1, by omega, ?_, ?_⟩
  · intro h
    have := List.le_sum_of_mem h
    omega
  · intro i _ _
    have hx := getD_le_sum (terms (n + 1)) (n + 1 - i)
    omega

theorem A_one : A094870 1 = 1 := rfl

theorem step_mem (k : ℕ) (hk : 2 ≤ k) : 0 < A094870 k ∧ A094870 k ∉ terms (k - 1) ∧
    ∀ i : ℕ, 1 ≤ i → 2 * i < k →
      (A094870 k : ℤ) - (A094870 (k - i) : ℤ) ≠ (A094870 (k - i) : ℤ) - (A094870 (k - 2 * i) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have h := Nat.sInf_mem (S_nonempty n)
  rw [← A_step n] at h
  exact h

theorem step_min (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (hm : m < A094870 k) (h0 : 0 < m)
    (hnot : m ∉ terms (k - 1)) :
    ∃ i : ℕ, 1 ≤ i ∧ 2 * i < k ∧
      (m : ℤ) - (A094870 (k - i) : ℤ) = (A094870 (k - i) : ℤ) - (A094870 (k - 2 * i) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [A_step n] at hm
  have h := Nat.notMem_of_lt_sInf hm
  simp only [S, Set.mem_ofPred_eq, not_and, not_forall, not_not] at h
  obtain ⟨i, hi, h2, he⟩ := h h0 hnot
  exact ⟨i, hi, h2, he⟩

theorem A_pos (k : ℕ) (hk : 1 ≤ k) : 0 < A094870 k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this
    rw [A_one]; omega
  · exact (step_mem k h).1

theorem A_ne (j k : ℕ) (hj : 1 ≤ j) (hjk : j < k) : A094870 j ≠ A094870 k := by
  intro h
  have hk : 2 ≤ k := by omega
  apply (step_mem k hk).2.1
  rw [mem_terms]
  refine ⟨j - 1, by omega, ?_⟩
  have : j - 1 + 1 = j := by omega
  rw [this, h]

theorem A_inj (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) (h : A094870 j = A094870 k) : j = k := by
  rcases Nat.lt_trichotomy j k with hlt | heq | hgt
  · exact absurd h (A_ne j k hj hlt)
  · exact heq
  · exact absurd h.symm (A_ne k j hk hgt)

/-- Hegarty's inequality (1): `A094870 N < 3N/2`. -/
theorem A_bound (N : ℕ) (hN : 1 ≤ N) : 2 * A094870 N < 3 * N := by
  rcases Nat.lt_or_ge N 2 with h | h
  · have : N = 1 := by omega
    subst this
    rw [A_one]; omega
  have hsub : Finset.Ico 1 (A094870 N) ⊆
      (Finset.Ico 1 N).image A094870 ∪
        (Finset.Icc 1 ((N - 1) / 2)).image
          (fun i => 2 * A094870 (N - i) - A094870 (N - 2 * i)) := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    rw [Finset.mem_union]
    by_cases hmem : m ∈ terms (N - 1)
    · left
      obtain ⟨j, hj, hjm⟩ := mem_terms.mp hmem
      exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hjm⟩
    · right
      obtain ⟨i, hi, h2, he⟩ := step_min N h m hm.2 (by omega) hmem
      refine Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, by omega⟩, ?_⟩
      omega
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_le ((Finset.Ico 1 N).image A094870)
    ((Finset.Icc 1 ((N - 1) / 2)).image (fun i => 2 * A094870 (N - i) - A094870 (N - 2 * i)))
  have h1 := Finset.card_image_le (s := Finset.Ico 1 N) (f := A094870)
  have h2 := Finset.card_image_le (s := Finset.Icc 1 ((N - 1) / 2))
    (f := fun i => 2 * A094870 (N - i) - A094870 (N - 2 * i))
  simp only [Nat.card_Ico, Nat.card_Icc] at hc h1 h2
  omega

/-- Hegarty's Theorem 3.1: `n` occurs among `A094870 1, …, A094870 (4n)`. -/
theorem surj (n : ℕ) (hn : 1 ≤ n) : ∃ k, 1 ≤ k ∧ A094870 k = n := by
  by_contra hcon
  have hno : ∀ k, 1 ≤ k → A094870 k ≠ n := fun k hk he => hcon ⟨k, hk, he⟩
  set X := (Finset.Icc 1 (4 * n)).filter (fun k => n < A094870 k) with hX
  -- at least `3n+1` of the indices `1..4n` carry a value above `n`
  have hXcard : 3 * n + 1 ≤ X.card := by
    set Y := (Finset.Icc 1 (4 * n)).filter (fun k => ¬ n < A094870 k) with hY
    have hYsub : Y.image A094870 ⊆ Finset.Icc 1 (n - 1) := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      rw [hY, Finset.mem_filter, Finset.mem_Icc] at hk
      have hp := A_pos k hk.1.1
      have hne := hno k hk.1.1
      rw [Finset.mem_Icc]
      omega
    have hYinj : Set.InjOn A094870 Y := by
      intro j hj k hk h
      rw [hY, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hj hk
      exact A_inj j k hj.1.1 hk.1.1 h
    have hYcard : Y.card ≤ n - 1 := by
      have := Finset.card_le_card hYsub
      rw [Finset.card_image_of_injOn hYinj, Nat.card_Icc] at this
      omega
    have hcover : Finset.Icc 1 (4 * n) ⊆ X ∪ Y := by
      intro k hk
      rw [Finset.mem_union, hX, hY, Finset.mem_filter, Finset.mem_filter]
      by_cases h : n < A094870 k
      · exact Or.inl ⟨hk, h⟩
      · exact Or.inr ⟨hk, h⟩
    have hc := Finset.card_le_card hcover
    have hu := Finset.card_union_le X Y
    rw [Nat.card_Icc] at hc
    omega
  -- for each such index `k`, the value `n` was excluded at step `k` by some `i`
  have hex : ∀ k ∈ X, ∃ i : ℕ, 1 ≤ i ∧ 2 * i < k ∧
      (n : ℤ) - (A094870 (k - i) : ℤ) = (A094870 (k - i) : ℤ) - (A094870 (k - 2 * i) : ℤ) := by
    intro k hk
    rw [hX, Finset.mem_filter, Finset.mem_Icc] at hk
    have hk2 : 2 ≤ k := by
      by_contra h1
      have : k = 1 := by omega
      subst this
      rw [A_one] at hk
      omega
    apply step_min k hk2 n hk.2 (by omega)
    intro hm
    obtain ⟨j, _, hj⟩ := mem_terms.mp hm
    exact hno (j + 1) (by omega) hj
  choose! I hI using hex
  -- the middle terms `A094870 (k - I k)` are distinct
  have hinj : Set.InjOn (fun k => A094870 (k - I k)) X := by
    intro k hk k' hk' h
    simp only at h
    obtain ⟨hi, h2, he⟩ := hI k hk
    obtain ⟨hi', h2', he'⟩ := hI k' hk'
    have e1 : k - I k = k' - I k' := A_inj _ _ (by omega) (by omega) h
    have hy : A094870 (k - 2 * I k) = A094870 (k' - 2 * I k') := by
      rw [h] at he
      omega
    have e2 : k - 2 * I k = k' - 2 * I k' := A_inj _ _ (by omega) (by omega) hy
    omega
  -- so one of them is large
  have hbig : ∃ k ∈ X, 7 * n < 2 * A094870 (k - I k) := by
    by_contra hall
    have hall' : ∀ k ∈ X, 2 * A094870 (k - I k) ≤ 7 * n := by
      intro k hk
      by_contra h
      exact hall ⟨k, hk, by omega⟩
    have hsub : X.image (fun k => A094870 (k - I k)) ⊆ Finset.Ioc (n / 2) (7 * n / 2) := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hi, h2, he⟩ := hI k hk
      have hp := A_pos (k - 2 * I k) (by omega)
      have := hall' k hk
      rw [Finset.mem_Ioc]
      constructor <;> omega
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ioc] at this
    omega
  obtain ⟨k, hk, hlarge⟩ := hbig
  obtain ⟨hi, h2, he⟩ := hI k hk
  have hk4 : k ≤ 4 * n := by
    rw [hX, Finset.mem_filter, Finset.mem_Icc] at hk
    exact hk.1.2
  have hb := A_bound (k - 2 * I k) (by omega)
  omega

end OMA.A094870Surj

theorem OMA.solution : OMA.R_oeis_a095689_R1_H2_R1.H1 := fun n hn => OMA.A094870Surj.surj n hn
