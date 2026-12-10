import OMAReductions.R_oeis_a344058_R1

-- Reduction oeis-a344058.R1.H2.R1 of step oeis-a344058.R1.H2
-- Credit: @ZedingZhang

namespace OMA.R_oeis_a344058_R1_H2_R1

/-- When the unit-power norm has no representation, seek positive parts
with the middle part a power of two greater than one. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → Odd n →
  (¬ ∃ k u r : ℕ, 2^k < n ∧ u < n ∧ 2*2^k < n+u ∧
      u^2+2*r^2 = n^2+2*2^k*(n-2^k)) →
  (¬ ∃ u r : ℕ, u^2 + 12*r^2 + 8 = 9*n^2) →
  (∃ k u r : ℕ, u^2 + 12*r^2 + 8*(2^(k+1))^2 = 9*n^2) →
  ∃ k x z r : ℕ, 0 < x ∧ 0 < z ∧ n = x + 2^(k+1) + z ∧
    r^2 = x*2^(k+1) + 2*2^(k+1)*z + 3*z*x

/-- When the unit-power norm represents only the two boundary heights,
seek positive parts at a higher power. An actual boundary height forces
n-1 or twice n-1 to be a square. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → Odd n →
  (¬ ∃ k u r : ℕ, 2^k < n ∧ u < n ∧ 2*2^k < n+u ∧
      u^2+2*r^2 = n^2+2*2^k*(n-2^k)) →
  (∃ u r : ℕ, u^2 + 12*r^2 + 8 = 9*n^2) →
  (∀ u r : ℕ, u^2 + 12*r^2 + 8 = 9*n^2 →
    r^2 = n-1 ∨ r^2 = 2*(n-1)) →
  ∃ k x z r : ℕ, 0 < x ∧ 0 < z ∧ n = x + 2^(k+1) + z ∧
    r^2 = x*2^(k+1) + 2*2^(k+1)*z + 3*z*x

lemma unit_sign {n u r : ℤ} (hn : Odd n)
    (h : u^2 + 12*r^2 + 8 = 9*n^2) :
    6 ∣ u + 3*n - 2 ∨ 6 ∣ -u + 3*n - 2 := by
  obtain ⟨m, hm⟩ := hn
  have residue (a b : ℤ) (hb : 0 ≤ b) (hs : b < 6)
      (he : (6*a+b)^2 + 12*r^2 + 8 = 9*(2*m+1)^2) :
      b = 1 ∨ b = 5 := by
    interval_cases b <;> ring_nf at he <;> omega
  have hu : 6*(u/6) + u%6 = u := by omega
  have hr := residue (u/6) (u%6) (by omega) (by omega) (by simpa [hu, ← hm] using h)
  omega

lemma unit_interior {n u r : ℕ} (hn : 3 < n) (ho : Odd n)
    (h : u^2 + 12*r^2 + 8 = 9*n^2)
    (hr : ¬ (r^2 = n-1 ∨ r^2 = 2*(n-1))) :
    ∃ v : ℤ, v^2 + 12*(r:ℤ)^2 + 8 = 9*(n:ℤ)^2 ∧
      0 < v+3*n-2 ∧ v+3*n-2 < 6*(n-1) ∧ 6 ∣ v+3*n-2 := by
  have he : (u:ℤ)^2 + 12*(r:ℤ)^2 + 8 = 9*(n:ℤ)^2 := by exact_mod_cast h
  have hi : Odd (n:ℤ) := by exact_mod_cast ho
  have sign := unit_sign hi he
  have hu : (u:ℤ) < 3*n := by
    by_contra! hge
    nlinarith [sq_nonneg (r:ℤ), mul_nonneg (sub_nonneg.mpr hge)
      (show 0 ≤ (u:ℤ)+3*n by positivity)]
  have margin : (u:ℤ) + 4 < 3*n := by
    by_contra! hclose
    have gaps : (u:ℤ) = 3*n-2 ∨ (u:ℤ) = 3*n-4 := by
      obtain ⟨m,hm⟩ := hi
      rcases sign with hpos | hneg <;> omega
    apply hr
    zify [show 1 ≤ n by omega]
    rcases gaps with hh | hh <;> rw [hh] at he
    · left; nlinarith
    · right; nlinarith
  rcases sign with hp | hm
  · exact ⟨u, he, by omega, by omega, hp⟩
  · exact ⟨-u, by simpa using he, by omega, by omega, hm⟩

lemma from_parts {n j x z r : ℕ} (hx : 0 < x) (hz : 0 < z)
    (hs : n = x + 2^j + z) (he : r^2 = x*2^j + 2*2^j*z + 3*z*x) :
    ∃ v : ℤ, v^2 + 12*(r:ℤ)^2 + 8*((2:ℤ)^j)^2 = 9*(n:ℤ)^2 ∧
      0 < v+3*n-2*(2:ℤ)^j ∧ v+3*n-2*(2:ℤ)^j < 6*((n:ℤ)-2^j) ∧
      6 ∣ v+3*n-2*(2:ℤ)^j := by
  zify at hx hz hs he
  refine ⟨6*(z:ℤ)-3*n+2*(2:ℤ)^j, ?_, by omega, by omega, z, by ring⟩
  rw [he, hs]
  ring

theorem main : H1 → H2 → OMA.R_oeis_a344058_R1.H2 := by
  intro h₁ h₂ n hn ho miss weak
  by_cases interior : ∃ u r : ℕ, u^2+12*r^2+8=9*n^2 ∧
      ¬ (r^2=n-1 ∨ r^2=2*(n-1))
  · obtain ⟨u,r,he,hr⟩ := interior
    obtain ⟨v,hv⟩ := unit_interior hn ho he hr
    exact ⟨0,r,v,by simpa using hv⟩
  have higher : ∃ k x z r : ℕ, 0 < x ∧ 0 < z ∧ n = x + 2^(k+1) + z ∧
    r^2 = x*2^(k+1) + 2*2^(k+1)*z + 3*z*x := by
    by_cases unit : ∃ u r : ℕ, u^2+12*r^2+8=9*n^2
    · apply h₂ n hn ho miss unit
      intro u r he
      by_contra hab
      exact interior ⟨u,r,he,hab⟩
    · apply h₁ n hn ho miss unit
      obtain ⟨k,u,r,he⟩ := weak
      cases k with
      | zero => exact (unit ⟨u,r,by simpa using he⟩).elim
      | succ k => exact ⟨k,u,r,he⟩
  obtain ⟨k,x,z,r,hx,hz,hs,he⟩ := higher
  obtain ⟨v,hv⟩ := from_parts hx hz hs he
  exact ⟨k+1,r,v,hv⟩

end OMA.R_oeis_a344058_R1_H2_R1
