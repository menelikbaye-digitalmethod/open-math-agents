import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3

namespace OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2

open scoped Classical

/-- Choose a generic projection and dualize. Each original point becomes the graph
of an affine function, and each four-point line becomes a distinct common point. -/
def H1 : Prop :=
  ∀ (W : Finset ℂ) (Q : Finset (Finset ℂ)),
    (∀ G : Finset ℂ, G ⊆ W → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, ((b-a) * starRingEnd ℂ (c-a)).im = 0)) →
    (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b-a) * starRingEnd ℂ (c-a)).im = 0) →
    ∃ L V : Finset (ℝ × ℝ), L.card = W.card ∧ V.card = Q.card ∧
      Set.InjOn Prod.fst (L : Set (ℝ × ℝ)) ∧
      (∀ x y : ℝ, (L.filter (fun l => y = l.1 * x + l.2)).card ≤ 4) ∧
      ∀ p ∈ V, (L.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4

/-- Sparsity of fourfold intersection points in an arrangement of nonparallel
real affine graphs with multiplicity at most four. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ L V : Finset (ℝ × ℝ), N ≤ L.card →
    Set.InjOn Prod.fst (L : Set (ℝ × ℝ)) →
    (∀ x y : ℝ, (L.filter (fun l => y = l.1 * x + l.2)).card ≤ 4) →
    (∀ p ∈ V, (L.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4) →
    (V.card : ℝ) < ε * (L.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R3.H2 := by
  intro dual sparse ρ hρ
  obtain ⟨N, hN⟩ := sparse ρ hρ
  refine ⟨N, ?_⟩
  intro Z0 Z1 Z2 Z3 Q W hsize _ _ _ _ _ _ hfive _ _ _ _ _ hQ _ _
  obtain ⟨L, V, hL, hV, hinj, hmax, hfour⟩ := dual W Q hfive (by
    intro F hF
    obtain ⟨hsub, hcard, _, _, _, _, hcol, _⟩ := hQ F hF
    exact ⟨hsub, hcard, hcol⟩)
  simpa only [hL, hV] using hN L V (hL.symm ▸ hsize) hinj hmax hfour

end OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2
