import OMAStatements.S_arxiv_2309_16252

-- Nikolov, Conjectures B1 and B2, https://arxiv.org/html/2309.16252
-- Pagano and Shusterman prove B1 in Theorem 1.4 of https://arxiv.org/html/2609.30200v1

namespace OMA.R_arxiv_2309_16252_R3

/-- B1. For each generator bound there is a topologically finitely generated perfect
profinite group with continuous quotient maps onto all the finite targets. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ P : ProfiniteGrp.{0},
    (∃ t : Finset P, Dense (Subgroup.closure (t : Set P) : Set P)) ∧
    commutator P = ⊤ ∧
    ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
      (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
      ∃ f : P →* H, @Continuous P H _ ⊥ f ∧ Function.Surjective f

/-- B2. Every topologically finitely generated perfect profinite group contains a dense
subgroup that is finitely generated and perfect as an abstract group. -/
def H2 : Prop :=
  ∀ P : ProfiniteGrp.{0},
    (∃ t : Finset P, Dense (Subgroup.closure (t : Set P) : Set P)) →
    commutator P = ⊤ →
    ∃ S : Subgroup P, Dense (S : Set P) ∧ Group.FG S ∧ commutator S = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  intro h₁ h₂ d hd
  obtain ⟨P, hgen, hperfect, hquot⟩ := h₁ d hd
  obtain ⟨S, hdense, hfg, hS⟩ := h₂ P hgen hperfect
  refine ⟨S, inferInstance, hfg, hS, ?_⟩
  intro H _ _ hH hs
  obtain ⟨f, hcont, hsurj⟩ := hquot H hH hs
  let _ : TopologicalSpace H := ⊥
  let _ : DiscreteTopology H := ⟨rfl⟩
  refine ⟨f.comp S.subtype, fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj y
  have hopen : IsOpen (f ⁻¹' {y}) := (isOpen_discrete ({y} : Set H)).preimage hcont
  obtain ⟨s, hsS, hsy⟩ := hdense.exists_mem_open hopen ⟨x, hx⟩
  exact ⟨⟨s, hsS⟩, hsy⟩

end OMA.R_arxiv_2309_16252_R3
