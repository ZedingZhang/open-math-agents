import OMAStatements.S_oeis_a249759
import Mathlib

-- Credit: @ZedingZhang

/-!
The same two Pépin residues, at indices b and 2^b, select the candidates
for both outstanding assertions. Finiteness of this joint set is necessary
for the full OEIS statement because its final divisor-count equality places
every jointly prime candidate into S. On this same set Lucas–Lehmer tests
the third associated number. Proper-factor certificates cover indices
5 through 32 apart from 20 and 24, whose published compositeness proofs use
large Pépin computations. The two exceptional indices remain explicit.
-/
namespace OMA.R_oeis_a249759_R2
open OMA.S_oeis_a249759

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a249759.R1.lean (via LTS Wiki)
lemma geom_ge (x m : ℕ) (hm : 1 ≤ m) : 1 + x ≤ ∑ k ∈ Finset.range (m + 1), x ^ k := by
  have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk; simp at hk; simp; omega
  calc 1 + x = ∑ k ∈ ({0, 1} : Finset ℕ), x ^ k := by simp
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

lemma two_pow_of_sigma_prime (n : ℕ) (hn : n ≠ 0) (he : 2 ∣ n)
    (hs : (ArithmeticFunction.sigma 1 n).Prime) : ∃ e : ℕ, n = 2 ^ e := by
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hn⟩
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn,
    ← Finset.mul_prod_erase _ _ h2] at hs
  have hA : 3 ≤ ∑ k ∈ Finset.range (n.factorization 2 + 1), 2 ^ k :=
    geom_ge 2 _ (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn he)
  have hB : ∏ x ∈ n.primeFactors.erase 2,
      ∑ k ∈ Finset.range (n.factorization x + 1), x ^ k = 1 := by
    rcases Nat.prime_mul_iff.mp hs with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · omega
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro d hd hdn
  by_contra hne
  have hmem : d ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr ⟨hd, hdn, hn⟩⟩
  have hdv := Finset.dvd_prod_of_mem
    (fun x => ∑ k ∈ Finset.range (n.factorization x + 1), x ^ k) hmem
  rw [hB] at hdv
  have h1 := Nat.le_of_dvd one_pos hdv
  have h3 := geom_ge d (n.factorization d) (hd.factorization_pos_of_dvd hn hdn)
  have := hd.two_le
  try beta_reduce at h1
  omega

lemma sig2 (e : ℕ) : ArithmeticFunction.sigma 1 (2 ^ e) = 2 ^ (e + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq (le_refl 2)]
  simp

lemma tau2 (e : ℕ) : (Nat.divisors (2 ^ e)).card = e + 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]

lemma sigma_prime_self (q : ℕ) (hq : q.Prime) : ArithmeticFunction.sigma 1 q = q + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hq
  rw [pow_one] at this
  rw [this]; simp [Finset.sum_range_succ]; ring

lemma S_struct (p : ℕ) (hp : p ∈ S) :
    ∃ e : ℕ, 1 ≤ e ∧ p = 2 ^ e + 1 ∧ (2 ^ (e + 1) - 1).Prime := by
  obtain ⟨hpp, hs⟩ := hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    simp at hs
    exact absurd hs Nat.not_prime_one
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  have hp3 : 3 ≤ p := by have := hpp.two_le; omega
  obtain ⟨e, he⟩ := two_pow_of_sigma_prime (p - 1) (by omega) ⟨p / 2, by omega⟩ hs
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at he; omega
    · exact h
  refine ⟨e, he1, by omega, ?_⟩
  rw [he, sig2] at hs
  exact hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a249759.R1.H2.lean (via LTS Wiki)
private theorem inf_image_ordered (f : ℕ → ℕ) (hf : Monotone f) (hzero : f 0 = 0) (s : Set ℕ) :
    sInf (f '' s) = f (sInf s) := by
  by_cases h : s.Nonempty
  · apply le_antisymm
    · exact Nat.sInf_le ⟨_, Nat.sInf_mem h, rfl⟩
    · have hm := Nat.sInf_mem (h.image f)
      obtain ⟨x, hx, he⟩ := hm
      rw [← he]
      exact hf (Nat.sInf_le hx)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty, Nat.sInf_empty, hzero]

private theorem nth_image_ordered (f : ℕ → ℕ) (hf : StrictMono f) (hzero : f 0 = 0)
    (s : Set ℕ) (n : ℕ) :
    Nat.nth (· ∈ f '' s) n = f (Nat.nth (· ∈ s) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Nat.nth_eq_sInf (· ∈ f '' s), Nat.nth_eq_sInf (· ∈ s)]
    have he : {y | y ∈ f '' s ∧ ∀ k < n, Nat.nth (· ∈ f '' s) k < y} =
        f '' {x | x ∈ s ∧ ∀ k < n, Nat.nth (· ∈ s) k < x} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        intro k hk
        exact hf.lt_iff_lt.mp (by simpa only [ih k hk] using hy k hk)
      · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        intro k hk
        rw [ih k hk]
        exact hf (hlt k hk)
    rw [he, inf_image_ordered f hf.monotone hzero]

private theorem ordered_values : ∀ n : ℕ, Nat.nth (· ∈ A249761) n = 2 * Nat.nth (· ∈ S) n - 3 := by
  intro n
  let f : ℕ → ℕ := fun p => max p (2 * p - 3)
  have hf : StrictMono f := by
    intro x y hxy
    change max x (2 * x - 3) < max y (2 * y - 3)
    omega
  have hf0 : f 0 = 0 := rfl
  have hsigma : ∀ p ∈ S, ArithmeticFunction.sigma 1 (p - 1) = f p := by
    intro p hp
    obtain ⟨e, he, rfl, _⟩ := S_struct p hp
    have hlarge : 2 ≤ (2 : ℕ) ^ e := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [Nat.add_sub_cancel, sig2, pow_succ]
    dsimp [f]
    omega
  have himage : A249761 = f '' S := by
    ext q
    constructor
    · rintro ⟨hq, p, hp, he⟩
      have hS : p ∈ S := ⟨hp, he.symm ▸ hq⟩
      exact ⟨p, hS, (hsigma p hS).symm.trans he⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, hp.1, hsigma p hp⟩
      rw [← hsigma p hp]
      exact hp.2
  rw [himage, nth_image_ordered f hf hf0]
  by_cases hzero : Nat.nth (· ∈ S) n = 0
  · simp [hzero, f]
  · obtain ⟨e, he, hval, _⟩ := S_struct _ (Nat.nth_mem_of_ne_zero hzero)
    have hlarge : 2 ≤ (2 : ℕ) ^ e := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he
    rw [hval]
    dsimp [f]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a249759.R1.H3.R1.lean (via LTS Wiki)
private theorem primeTau (n : ℕ) (hn : n ≠ 0) (he : 2 ∣ n)
    (h : n.divisors.card.Prime) : ∃ e : ℕ, n = 2^e := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hn⟩
  rw [Nat.card_divisors hn, ← Finset.mul_prod_erase _ _ two] at h
  have pos := Nat.prime_two.factorization_pos_of_dvd hn he
  have rest : (∏ x ∈ n.primeFactors.erase 2, (n.factorization x+1)) = 1 := by
    rcases Nat.prime_mul_iff.mp h with ⟨_,hr⟩ | ⟨_,hr⟩
    · exact hr
    · omega
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro d hd hdn
  by_contra ne
  have mem := Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨hd,hdn,hn⟩⟩
  have dv := Finset.dvd_prod_of_mem (fun x => n.factorization x+1) mem
  rw [rest] at dv
  have le := Nat.le_of_dvd one_pos dv
  have posd := hd.factorization_pos_of_dvd hn hdn
  change n.factorization d + 1 ≤ 1 at le
  omega

/-- A proper factor certificate excludes every indicated small inner index. -/
def H1 : Prop := ∀ b : ℕ, 5 ≤ b → b ≤ 32 → b ≠ 20 → b ≠ 24 →
    ¬ (Nat.fermatNumber b).Prime

/-- A single integer divisibility tests two distinct positive-index Fermat numbers. -/
def H2 : Prop := ∀ i j : ℕ, 0 < i → 0 < j → i ≠ j →
    (((Nat.fermatNumber i).Prime ∧ (Nat.fermatNumber j).Prime) ↔
    Nat.fermatNumber i * Nat.fermatNumber j ∣
      Nat.fermatNumber j * (3^((Nat.fermatNumber i-1)/2)+1) +
      Nat.fermatNumber i * (3^((Nat.fermatNumber j-1)/2)+1))

/-- Finitely many common positive Pépin outcomes at the inner and outer indices. -/
def H3 : Prop :=
  let f := Nat.fermatNumber
  let r := fun b : ℕ => 3^((f b-1)/2)+1
  ({b : ℕ | (b=20 ∨ b=24 ∨ 33≤b) ∧ f b * f (2^b) ∣ f (2^b)*r b + f b*r (2^b)} : Set ℕ).Finite

/-- The Mersenne exponent passes Lucas–Lehmer at every common surviving index. -/
def H4 : Prop :=
  let f := Nat.fermatNumber
  let r := fun b : ℕ => 3^((f b-1)/2)+1
  ∀ b : ℕ, (b=20 ∨ b=24 ∨ 33≤b) → f b * f (2^b) ∣ f (2^b)*r b + f b*r (2^b) →
    LucasLehmerTest (f b)

theorem finite_of_residues (bridge : H2) (finite : H3) : S.Finite := by
  let g := Nat.fermatNumber
  let r := fun b : ℕ => 3^((g b-1)/2)+1
  let d : Set ℕ := {b | (b=20 ∨ b=24 ∨ 33≤b) ∧ g b * g (2^b) ∣ g (2^b)*r b + g b*r (2^b)}
  have fd : d.Finite := finite
  let f := fun b : ℕ => Nat.fermatNumber (2^b)
  have allowed := ((Set.finite_Iic 32).union fd).image f
  apply (allowed.insert 3).subset
  intro p hp
  obtain ⟨e,he,rfl,hm⟩ := S_struct p hp
  have prime := hp.1
  obtain ⟨k,rfl⟩ := Nat.pow_of_pow_add_prime (by decide) (by omega) prime
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · exact Or.inl rfl
  have hexp : (2^k+1).Prime := (Nat.prime_of_pow_sub_one_prime (by omega) hm).2
  obtain ⟨b,rfl⟩ := Nat.pow_of_pow_add_prime (by decide) hk.ne' hexp
  apply Or.inr
  refine ⟨b,?_,rfl⟩
  by_cases small : b ≤ 32
  · exact Or.inl small
  · exact Or.inr ⟨Or.inr (Or.inr (by omega)),
      (bridge b (2^b) (by omega) (by positivity) (show b < 2^b from Nat.lt_two_pow_self).ne).mp ⟨hexp,prime⟩⟩

private theorem nested_mersenne (excluded : H1) (bridge : H2) (last : H4)
    (b : ℕ) (hf : (Nat.fermatNumber b).Prime) (hg : (Nat.fermatNumber (2^b)).Prime) :
    (mersenne (Nat.fermatNumber b)).Prime := by
  by_cases small : b ≤ 4
  · interval_cases b
    · norm_num [Nat.fermatNumber,mersenne]
    · norm_num [Nat.fermatNumber,mersenne]
    · norm_num [Nat.fermatNumber,mersenne]
    · exact (excluded 8 (by decide) (by decide) (by decide) (by decide) hg).elim
    · exact (excluded 16 (by decide) (by decide) (by decide) (by decide) hg).elim
  have active : b=20 ∨ b=24 ∨ 33≤b := by
    by_contra! h
    exact excluded b (by omega) (by omega) h.1 h.2.1 hf
  exact lucas_lehmer_sufficiency _ hf.one_lt
    (last b active ((bridge b (2^b) (by omega) (by positivity)
      (show b < 2^b from Nat.lt_two_pow_self).ne).mp ⟨hf,hg⟩))

/-- Both unresolved residue conditions are necessary for the full conjunction. -/
theorem necessary (bridge : H2) (sol : type_of% @OMA.S_oeis_a249759.main) : H3 ∧ H4 := by
  obtain ⟨finite,_,_,_,_,_,_,same⟩ := sol
  let g := Nat.fermatNumber
  let r := fun b : ℕ => 3^((g b-1)/2)+1
  let test := fun b : ℕ => g b * g (2^b) ∣ g (2^b)*r b + g b*r (2^b)
  let f := fun b : ℕ => Nat.fermatNumber (2^b)
  let d : Set ℕ := {b | (b=20 ∨ b=24 ∨ 33≤b) ∧ test b}
  have incl (b : ℕ) (pos : 0 < b) (passed : test b) : f b ∈ S := by
    obtain ⟨hb,hg⟩ := (bridge b (2^b) pos (by positivity)
      (show b < 2^b from Nat.lt_two_pow_self).ne).mpr passed
    rw [same]
    refine ⟨hg,?_⟩
    change (Nat.divisors (2^(2^(2^b)) + 1 - 1)).card.Prime
    rw [Nat.add_sub_cancel,tau2]
    exact hb
  constructor
  · change d.Finite
    have strict : StrictMono f := Nat.fermatNumber_strictMono.comp
      (pow_right_strictMono₀ (by decide : 1 < (2:ℕ)))
    apply Set.Finite.of_finite_image (f:=f) _ strict.injective.injOn
    apply finite.subset
    rintro _ ⟨b,hb,rfl⟩
    have act := hb.1
    exact incl b (by omega) hb.2
  · intro b act passed
    have hq := (incl b (by omega) passed).2
    change (ArithmeticFunction.sigma 1 (2^(2^(2^b))+1-1)).Prime at hq
    rw [Nat.add_sub_cancel,sig2] at hq
    exact lucas_lehmer_necessity _ (Nat.three_le_fermatNumber _) hq


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a249759.R1.H3.R1.lean (via LTS Wiki)
private theorem tau_forward (excluded : H1) (bridge : H2) (last : H4) :
    ∀ p : ℕ, p.Prime → (Nat.divisors (p-1)).card.Prime →
      (ArithmeticFunction.sigma 1 (p-1)).Prime := by
  intro p hp ht
  have ne : p ≠ 2 := by rintro rfl; exact Nat.not_prime_one (by simpa using ht)
  have parity := Nat.odd_iff.mp (hp.odd_of_ne_two ne)
  have big := hp.two_le
  obtain ⟨e,he⟩ := primeTau (p-1) (by omega) ⟨p/2,by omega⟩ ht
  have pform : p = 2^e+1 := by omega
  rw [he,tau2] at ht
  rw [he,sig2]
  have enz : e ≠ 0 := by rintro rfl; simp_all
  obtain ⟨k,hk⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) enz (pform ▸ hp)
  rw [hk] at ht ⊢
  by_cases kz : k = 0
  · subst k
    decide
  · obtain ⟨b,hb⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) kz ht
    rw [hb] at ht ⊢
    exact nested_mersenne excluded bridge last b ht (by
      change (2^(2^(2^b))+1).Prime
      rwa [← hb, ← hk, ← pform])


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a249759.R1.lean (via LTS Wiki)
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a249759.main := by
  intro excluded bridge finite last
  have h1 := finite_of_residues bridge finite
  have h2 := ordered_values
  have h3 := tau_forward excluded bridge last
  have c3 : S = {p | IsFermatPrime p ∧ IsMersennePrime (ArithmeticFunction.sigma 1 (p - 1))} := by
    ext p
    constructor
    · intro hp
      obtain ⟨e, he1, rfl, hM⟩ := S_struct p hp
      obtain ⟨k, hk⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) hp.1
      refine ⟨⟨hp.1, k, by rw [Nat.fermatNumber, ← hk]⟩, hp.2, e + 1, ?_⟩
      rw [Nat.add_sub_cancel, sig2, mersenne]
    · intro ⟨hF, hM⟩
      exact ⟨hF.1, hM.1⟩
  have c7 : ∀ p ∈ S, Odd p ∧ (Nat.divisors (p - 1)).card.Prime := by
    intro p hp
    obtain ⟨e, he1, rfl, hM⟩ := S_struct p hp
    refine ⟨?_, ?_⟩
    · rw [Nat.odd_iff]
      have : 2 ^ e % 2 = 0 := by
        obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
        rw [pow_succ]; simp
      omega
    · rw [Nat.add_sub_cancel, tau2]
      exact (Nat.prime_of_pow_sub_one_prime (by omega) hM).2
  refine ⟨h1, fun p hp => ?_, c3, h2, ?_, ?_, c7, ?_⟩
  · rw [c3] at hp; exact hp.1
  · intro n
    constructor
    · rintro ⟨hn, hs⟩
      have hn2 : n ≠ 2 := by
        rintro rfl
        rw [ArithmeticFunction.sigma_one_apply] at hs
        have : ∑ d ∈ Nat.divisors 3, d = 4 := by decide
        rw [this] at hs; norm_num at hs
      have hodd : n % 2 = 1 := Nat.odd_iff.mp (hn.odd_of_ne_two hn2)
      have hn3 : 3 ≤ n := by have := hn.two_le; omega
      obtain ⟨e, he⟩ := two_pow_of_sigma_prime (n + 1) (by omega) ⟨n / 2 + 1, by omega⟩ hs
      rw [he, sig2] at hs
      have hne : n = 2 ^ e - 1 := by omega
      have he1 : e ≠ 1 := by rintro rfl; omega
      have he0 : e ≠ 0 := by rintro rfl; simp at hne; omega
      have hep := (Nat.prime_of_pow_sub_one_prime he1 (hne ▸ hn)).2
      have hep1 := (Nat.prime_of_pow_sub_one_prime (by omega) hs).2
      rcases hep.eq_two_or_odd' with h | h
      · rw [hne, h]; norm_num
      · exfalso
        have h2 : 2 ∣ e + 1 := by obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩
        rcases hep1.eq_one_or_self_of_dvd 2 h2 with h' | h'
        · omega
        · have := hep.two_le; omega
    · rintro rfl
      refine ⟨Nat.prime_three, ?_⟩
      rw [ArithmeticFunction.sigma_one_apply]
      have : ∑ d ∈ Nat.divisors (3 + 1), d = 7 := by decide
      rw [this]; norm_num
  · intro p hp
    obtain ⟨e, he1, rfl, hM⟩ := S_struct p hp
    rw [Nat.add_sub_cancel, sig2, sigma_prime_self _ hM]
    have : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
    rw [pow_succ]
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega
  · ext p
    constructor
    · intro hp; exact ⟨hp.1, (c7 p hp).2⟩
    · intro ⟨hp, ht⟩; exact ⟨hp, h3 p hp ht⟩

end OMA.R_oeis_a249759_R2
