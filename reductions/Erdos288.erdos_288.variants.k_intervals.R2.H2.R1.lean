import OMAReductions.R_Erdos288_erdos_288_variants_k_intervals_R2

/-! Separate polynomial-height pairs from the possibility of superpolynomial
growth, using the forced prime-square residues and their counting inequality. -/

-- Credit: @ZedingZhang
namespace OMA.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1

/-- A short second interval must hit -p modulo p squared for each top prime.
Distinct primes force distinct square multipliers and hence a height bound. -/
def H1 : Prop := ∀ (u v : ℕ+ × ℕ+) (n : ℕ+),
  (∑ x∈Set.Icc u.1 u.2,(x⁻¹:ℚ))+(∑ x∈Set.Icc v.1 v.2,(x⁻¹:ℚ))=n →
  (∀ p : ℕ, p.Prime → (u.1:ℕ) ≤ p → p ≤ (u.2:ℕ) → (u.2:ℕ) < 2*p →
    (v.2:ℕ) < (v.1:ℕ)+p → ∃ y∈Finset.Icc (v.1:ℕ) (v.2:ℕ), ∃ t : ℕ, 0<t ∧ y+p=t*p^2) ∧
  (∀ l : ℕ, (u.1:ℕ) ≤ l → (u.2:ℕ) < 2*l → (v.2:ℕ) < (v.1:ℕ)+l →
    ((Finset.Icc l (u.2:ℕ)).filter Nat.Prime).card ≤ ((v.2:ℕ)+(u.2:ℕ))/l^2)

/-- For each fixed polynomial height, the two local tests and integrality
leave only finitely many two-interval families. -/
def H2 : Prop :=
  let test (u v : ℕ+ × ℕ+) : Prop :=
    (∀ p : ℕ, p.Prime → (u.1:ℕ) ≤ p → p ≤ (u.2:ℕ) → (u.2:ℕ) < 2*p →
      (v.2:ℕ) < (v.1:ℕ)+p → ∃ y∈Finset.Icc (v.1:ℕ) (v.2:ℕ), ∃ t : ℕ, 0<t ∧ y+p=t*p^2) ∧
    (∀ l : ℕ, (u.1:ℕ) ≤ l → (u.2:ℕ) < 2*l → (v.2:ℕ) < (v.1:ℕ)+l →
      ((Finset.Icc l (u.2:ℕ)).filter Nat.Prime).card ≤ ((v.2:ℕ)+(u.2:ℕ))/l^2)
  ∀ K : ℕ, Set.Finite {I : Fin 2 → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+,
      (∑ j : Fin 2, ∑ x∈Set.Icc (I j).1 (I j).2,(x⁻¹:ℚ))=n) ∧
    test (I 0) (I 1) ∧ test (I 1) (I 0) ∧
    max ((I 0).2:ℕ) ((I 1).2:ℕ) ≤ (min ((I 0).2:ℕ) ((I 1).2:ℕ)+1)^K}

/-- The remaining two-interval question: is the larger endpoint uniformly
bounded by a fixed power of one plus the smaller endpoint? -/
def H3 : Prop := ∃ K : ℕ, ∀ I : Fin 2 → ℕ+ × ℕ+,
  (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+,
    (∑ j : Fin 2, ∑ x∈Set.Icc (I j).1 (I j).2,(x⁻¹:ℚ))=n) →
  max ((I 0).2:ℕ) ((I 1).2:ℕ) ≤ (min ((I 0).2:ℕ) ((I 1).2:ℕ)+1)^K

/-- Fixed families with at least three intervals. -/
def H4 : Prop := ∀ k : ℕ, 3 ≤ k → Set.Finite {I : Fin k → ℕ+ × ℕ+ |
  (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+,
    (∑ j : Fin k, ∑ x∈Set.Icc (I j).1 (I j).2,(x⁻¹:ℚ))=n)}

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos288_erdos_288_variants_k_intervals_R2.H2 := by
  intro localTest finiteBand bound larger k hk
  by_cases htwo : k=2
  · subst k
    obtain ⟨K,hK⟩ := bound
    apply (finiteBand K).subset
    intro I hI
    have valid : (∀ j, (I j).1 ≤ (I j).2 ∧ ∃ n : ℕ+,
  (∑ j : Fin 2, ∑ x∈Set.Icc (I j).1 (I j).2,(x⁻¹:ℚ))=n) := hI
    obtain ⟨n,hn⟩ := (valid 0).2
    rw [Fin.sum_univ_two] at hn
    have left := localTest (I 0) (I 1) n hn
    have right := localTest (I 1) (I 0) n ((add_comm _ _).trans hn)
    exact ⟨valid,left,right,hK I valid⟩
  · exact larger k (by omega)

end OMA.R_Erdos288_erdos_288_variants_k_intervals_R2_H2_R1
