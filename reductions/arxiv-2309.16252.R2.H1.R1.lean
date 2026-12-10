import OMAReductions.R_arxiv_2309_16252_R2

-- Reduction arxiv-2309.16252.R2.H1.R1 of the centerless-target step
-- Credit: @ZedingZhang

namespace OMA.R_arxiv_2309_16252_R2_H1_R1

/-- Perfectness and a uniform generating bound for the regular alternating
group wreath cover of a marked finite perfect group. -/
def H1 : Prop :=
  ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
    ∀ t : Finset H, Subgroup.closure (t : Set H) = ⊤ →
      commutator (alternatingGroup (Fin 5) ≀ᵣ H) = ⊤ ∧
      ∃ u : Finset (alternatingGroup (Fin 5) ≀ᵣ H), u.card ≤ 2 + t.card ∧
        Subgroup.closure (u : Set (alternatingGroup (Fin 5) ≀ᵣ H)) = ⊤

/-- A common perfect source only for the boundedly generated perfect groups
in the fixed family of regular wreath products with base factor A₅. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator (alternatingGroup (Fin 5) ≀ᵣ H) = ⊤ →
        (∃ u : Finset (alternatingGroup (Fin 5) ≀ᵣ H), u.card ≤ b ∧
          Subgroup.closure (u : Set (alternatingGroup (Fin 5) ≀ᵣ H)) = ⊤) →
        ∃ f : Γ →* (alternatingGroup (Fin 5) ≀ᵣ H), Function.Surjective f

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R2.H1 := by
  intro build covers d hd
  obtain ⟨Γ, groupΓ, fg, pg, cover⟩ := covers (2+d) (by omega)
  refine ⟨Γ,groupΓ,fg,pg,?_⟩
  intro H _ _ hp _ hgen
  obtain ⟨t,ht,hclosure⟩ := hgen
  obtain ⟨pw,u,hu,hclosure'⟩ := build H hp t hclosure
  obtain ⟨f,hf⟩ := cover H pw ⟨u,by omega,hclosure'⟩
  let p : (alternatingGroup (Fin 5) ≀ᵣ H) →* H := RegularWreathProduct.rightHom
  have hsur : Function.Surjective p := fun h => ⟨RegularWreathProduct.inl h,rfl⟩
  exact ⟨p.comp f,hsur.comp hf⟩

end OMA.R_arxiv_2309_16252_R2_H1_R1
