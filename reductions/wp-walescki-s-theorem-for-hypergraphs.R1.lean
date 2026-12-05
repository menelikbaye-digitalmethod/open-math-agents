import OMAStatements.S_wp_walescki_s_theorem_for_hypergraphs

-- Reduction wp-walescki-s-theorem-for-hypergraphs.R1 of Walescki's theorem for hypergraphs
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Tight Hamiltonian decompositions: split by the uniformity `k`

* `k = 1` is proved in this file. The windows of length one of the identity ordering are exactly
  the singletons, so the single cycle given by the identity is a decomposition.
* `H1` is `k = 2`, Walecki's classical theorem: for `n ≥ 3` the condition `n ∣ n.choose 2` says
  `n` is odd, and the complete graph on an odd number of vertices splits into Hamiltonian cycles.
* `H2` is `k ≥ 3`, the question of Bailey and Stevens, open in general.
-/

namespace OMA.R_wp_walescki_s_theorem_for_hypergraphs_R1

open OMA.S_wp_walescki_s_theorem_for_hypergraphs

/-- Walecki's theorem: the graph case `k = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ∣ n.choose 2 →
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ s : Finset (Fin n), s.card = 2 → ∃! c : Fin m, s ∈ tightCycleEdges 2 (σ c)

/-- Uniformity at least three. -/
def H2 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → k < n → n ∣ n.choose k →
    ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
      ∀ s : Finset (Fin n), s.card = k → ∃! c : Fin m, s ∈ tightCycleEdges k (σ c)

/-- The case `k = 1`: one cycle, the identity ordering. -/
lemma k_one (n : ℕ) : ∃ (m : ℕ) (σ : Fin m → Equiv.Perm (Fin n)),
    ∀ s : Finset (Fin n), s.card = 1 → ∃! c : Fin m, s ∈ tightCycleEdges 1 (σ c) := by
  refine ⟨1, fun _ => 1, fun s hs => ⟨0, ?_, fun c _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
  unfold tightCycleEdges
  rw [Finset.mem_image]
  refine ⟨a, Finset.mem_univ _, ?_⟩
  ext x
  simp only [window, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton,
    Equiv.Perm.coe_one, id_eq]
  constructor
  · rintro ⟨j, rfl⟩
    apply Fin.ext
    have hj : j.val = 0 := by omega
    simp [hj, Nat.mod_eq_of_lt a.isLt]
  · rintro rfl
    exact ⟨0, Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_walescki_s_theorem_for_hypergraphs.main := by
  intro h1 h2 n k hk hkn hdvd
  have hcases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hcases with rfl | rfl | hk3
  · exact k_one n
  · exact h1 n hkn hdvd
  · exact h2 n k hk3 hkn hdvd

end OMA.R_wp_walescki_s_theorem_for_hypergraphs_R1
