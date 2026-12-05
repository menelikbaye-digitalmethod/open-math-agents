import OMAStatements.S_arxiv_2309_16252

-- Reduction arxiv-2309.16252.R2 of On the finite images of finitely generated perfect groups
-- Credit: @andrewleber
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2309_16252_R2

/-- A universal source for the finite perfect groups with trivial center. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ → Subgroup.center H = ⊥ →
        (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
        ∃ f : Γ →* H, Function.Surjective f

/-- One perfect cover of a given source lifts its epimorphisms through every
central extension with perfect total group. -/
def H2 : Prop :=
  ∀ (Γ : Type) [Group Γ], Group.FG Γ → commutator Γ = ⊤ →
    ∃ (P : Type) (_ : Group P), Group.FG P ∧ commutator P = ⊤ ∧
      ∃ p : P →* Γ, Function.Surjective p ∧
        ∀ (A B : Type) [Group A] [Group B] (q : A →* B) (f : Γ →* B),
          Function.Surjective q → q.ker ≤ Subgroup.center A →
          commutator A = ⊤ → Function.Surjective f →
          ∃ g : P →* A, Function.Surjective g ∧ q.comp g = f.comp p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  classical
  intro hc hl d hd
  obtain ⟨Γ, hΓg, hfg, hΓ, cover⟩ := hc d hd
  obtain ⟨P, hPg, hpfg, hp, p, _, lift⟩ := hl Γ hfg hΓ
  refine ⟨P, hPg, hpfg, hp, ?_⟩
  intro G _ _ hG hgen
  let : Group.IsPerfect G := ⟨hG⟩
  let Q := G ⧸ Subgroup.center G
  let q : G →* Q := QuotientGroup.mk' (Subgroup.center G)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  obtain ⟨s, hsd, hs⟩ := hgen
  have hqs : Subgroup.closure ((s.image q : Finset Q) : Set Q) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hs, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hq
  obtain ⟨f, hf⟩ := cover Q (Group.IsPerfect.commutator_eq_top)
    (Group.IsPerfect.center_quotient_center_eq_bot G)
    ⟨s.image q, Finset.card_image_le.trans hsd, hqs⟩
  obtain ⟨g, hg, _⟩ := lift G Q q f hq (QuotientGroup.ker_mk' _).le hG hf
  exact ⟨g, hg⟩

end OMA.R_arxiv_2309_16252_R2
