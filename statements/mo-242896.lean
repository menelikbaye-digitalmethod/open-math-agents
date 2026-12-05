import Mathlib

/-!
# Coarse embeddability into Hilbert space of residually finite groups

Source: https://mathoverflow.net/questions/242896

The source characterizes a coarse embedding by the equivalence of two
divergence-to-infinity conditions for every pair of sequences.
-/

namespace OMA.S_mo_242896

open Filter

/-- Word distance using the generators in `S` and their inverses. -/
noncomputable def wordDist {G : Type} [Group G] (S : Finset G) (g h : G) : ℕ :=
  sInf {n : ℕ | ∃ w : List G,
    w.length = n ∧ (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g⁻¹ * h}

theorem main :
    ∀ (G : Type) [Group G] [Group.FG G] [Group.ResiduallyFinite G],
      ∃ (S : Finset G) (F : G → lp (fun _ : ℕ => ℝ) 2),
        Subgroup.closure (S : Set G) = ⊤ ∧
        ∀ g h : ℕ → G,
          Tendsto (fun n => ‖F (g n) - F (h n)‖) atTop atTop ↔
            Tendsto (fun n => wordDist S (g n) (h n)) atTop atTop := by
  sorry

end OMA.S_mo_242896
