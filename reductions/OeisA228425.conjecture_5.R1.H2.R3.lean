import OMAReductions.R_OeisA228425_conjecture_5_R1

namespace OMA.R_OeisA228425_conjecture_5_R1_H2_R3

open OeisA228425

-- Seed split excluding all proper prime powers with at most five factors.
def H1 : Prop := ∀ k m : ℕ, 4 ≤ k → (k,m) ∈ sunPolygonalPairs →
  ∀ n : ℕ, 1 < n →
  let rankSplit (r : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y = n ∧
    let v := Nat.polygonalNumber k x + Nat.polygonalNumber m y
    (∀ t : ℕ, v ≠ t^2 ∧ v ≠ t^3 ∧ v ≠ t^5) ∧ v.primeFactorsList.length = r
  ∃ r : ℕ, rankSplit r

-- Entry into the range accessible to a dimension-two weighted sieve.
def H2 : Prop := ∀ k m : ℕ, 4 ≤ k → (k,m) ∈ sunPolygonalPairs →
  ∀ n : ℕ, 1 < n →
  let rankSplit (r : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y = n ∧
    let v := Nat.polygonalNumber k x + Nat.polygonalNumber m y
    (∀ t : ℕ, v ≠ t^2 ∧ v ≠ t^3 ∧ v ≠ t^5) ∧ v.primeFactorsList.length = r
  ∀ r : ℕ, rankSplit r → 5 < r → ∃ s : ℕ, s ≤ 5 ∧ rankSplit s

-- Descent in the number of factors counted with multiplicity.
def H3 : Prop := ∀ k m : ℕ, 4 ≤ k → (k,m) ∈ sunPolygonalPairs →
  ∀ n : ℕ, 1 < n →
  let rankSplit (r : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y = n ∧
    let v := Nat.polygonalNumber k x + Nat.polygonalNumber m y
    (∀ t : ℕ, v ≠ t^2 ∧ v ≠ t^3 ∧ v ≠ t^5) ∧ v.primeFactorsList.length = r
  ∀ r : ℕ, rankSplit r → r ≤ 5 →
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y = n ∧
      Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber m y)) ∨ ∃ s : ℕ, s < r ∧ rankSplit s

theorem main : H1 → H2 → H3 → OMA.R_OeisA228425_conjecture_5_R1.H2 := by
  classical
  intro seed enter descend k m hk hkm n hn
  let rankSplit (r : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y = n ∧
    let v := Nat.polygonalNumber k x + Nat.polygonalNumber m y
    (∀ t : ℕ, v ≠ t^2 ∧ v ≠ t^3 ∧ v ≠ t^5) ∧ v.primeFactorsList.length = r
  have existsRank : ∃ r, rankSplit r := seed k m hk hkm n hn
  let r := Nat.find existsRank
  have hr : rankSplit r := Nat.find_spec existsRank
  have small : r ≤ 5 := by
    by_contra! hlarge
    obtain ⟨s,hs,hit⟩ := enter k m hk hkm n hn r hr hlarge
    exact Nat.find_min existsRank (lt_of_le_of_lt hs hlarge) hit
  rcases descend k m hk hkm n hn r hr small with found | ⟨s,hs,hit⟩
  · exact found
  · exact (Nat.find_min existsRank hs hit).elim

end OMA.R_OeisA228425_conjecture_5_R1_H2_R3
