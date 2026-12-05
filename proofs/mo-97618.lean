import OMAStatements.S_mo_97618
import Mathlib

-- Disproof of mo-97618: a 3-regular bipartite graph on 10 vertices with an involutive automorphism
-- swapping the sides, in which every perfect matching M meets psi(M).
-- Credit: @t1c1
-- Author: Thomas Ciszek
-- X = {0, ..., 4}, Y = {5, ..., 9}, phi(v) = v + 5 mod 10. Vertices 0 and 1 are both joined to
-- exactly 7, 8 and 9, so in a perfect matching they take two of them; the third, k, is joined only
-- to 0, 1 and k + 5, so it is matched to k + 5, and the edge {k, k + 5} is fixed by phi.

namespace OMA.P_mo_97618

/-- The edges of the counterexample, from `X = {0, …, 4}` to `Y = {5, …, 9}`. -/
def edges : List (Fin 10 × Fin 10) :=
  [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 8),
    (4, 5), (4, 6), (4, 9)]

def G₀ : SimpleGraph (Fin 10) where
  Adj u v := (u, v) ∈ edges ∨ (v, u) ∈ edges
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G₀.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ edges ∨ (v, u) ∈ edges))

/-- `v ↦ v + 5` swaps the two sides and is an automorphism. -/
def φ₀ : G₀ ≃g G₀ where
  toFun v := v + 5
  invFun v := v + 5
  left_inv v := by revert v; decide
  right_inv v := by revert v; decide
  map_rel_iff' := by
    intro u v
    revert u v
    decide

theorem phi_apply (v : Fin 10) : φ₀ v = v + 5 := rfl

theorem phi_coe : (⇑φ₀ : Fin 10 → Fin 10) = fun v => v + 5 := rfl

theorem add_five_five (k : Fin 10) : k + 5 + 5 = k := by revert k; decide

theorem disproof : ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) (r : ℕ), 3 ≤ r → G.IsRegularOfDegree r →
    Disjoint X Y → X ∪ Y = Finset.univ → (∀ u v, G.Adj u v → (u ∈ X ↔ v ∈ Y)) →
    X.card = Y.card → ∀ φ : G ≃g G, X.image φ = Y → (∀ v, φ (φ v) = v) →
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ M.edgeSet, Sym2.map φ e ∉ M.edgeSet) := by
  intro h
  obtain ⟨M, hM, hψ⟩ := h (Fin 10) G₀ {0, 1, 2, 3, 4} {5, 6, 7, 8, 9} 3 le_rfl
    (by intro v; fin_cases v <;> decide) (by decide) (by decide) (by decide) (by decide) φ₀
    (by rw [phi_coe]; decide) (by intro v; rw [phi_apply, phi_apply]; revert v; decide)
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  obtain ⟨a, ha, hua⟩ := hM 0
  obtain ⟨b, hb, hub⟩ := hM 1
  have nb0 : ∀ w, G₀.Adj 0 w → w = 7 ∨ w = 8 ∨ w = 9 := by decide
  have nb1 : ∀ w, G₀.Adj 1 w → w = 7 ∨ w = 8 ∨ w = 9 := by decide
  -- a vertex k of {7, 8, 9} other than a and b can only be matched along a fixed edge
  have key : ∀ k : Fin 10, (k = 7 ∨ k = 8 ∨ k = 9) → k ≠ a → k ≠ b → False := by
    intro k hk hka hkb
    obtain ⟨w, hw, -⟩ := hM k
    have h0 : w ≠ 0 := by
      rintro rfl
      exact hka (hua k hw.symm)
    have h1 : w ≠ 1 := by
      rintro rfl
      exact hkb (hub k hw.symm)
    have hG := M.adj_sub hw
    have hw5 : w = k + 5 := by
      have nbk : ∀ k : Fin 10, (k = 7 ∨ k = 8 ∨ k = 9) → ∀ w, G₀.Adj k w →
          w = 0 ∨ w = 1 ∨ w = k + 5 := by decide
      rcases nbk k hk w hG with h | h | h
      · exact absurd h h0
      · exact absurd h h1
      · exact h
    apply hψ s(k, w) (SimpleGraph.Subgraph.mem_edgeSet.mpr hw)
    rw [Sym2.map_mk, phi_apply, phi_apply, hw5]
    rw [add_five_five, Sym2.eq_swap]
    rw [← hw5]
    exact SimpleGraph.Subgraph.mem_edgeSet.mpr hw
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨z, -, hz⟩ := hM a
    have e0 := hz 0 ha.symm
    have e1 := hz 1 hb.symm
    exact absurd (e0.trans e1.symm) (by decide)
  rcases nb0 a (M.adj_sub ha) with rfl | rfl | rfl <;>
    rcases nb1 b (M.adj_sub hb) with rfl | rfl | rfl <;>
    first
      | exact hab rfl
      | exact key 7 (by decide) (by decide) (by decide)
      | exact key 8 (by decide) (by decide) (by decide)
      | exact key 9 (by decide) (by decide) (by decide)

end OMA.P_mo_97618

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_97618.main) := OMA.P_mo_97618.disproof
