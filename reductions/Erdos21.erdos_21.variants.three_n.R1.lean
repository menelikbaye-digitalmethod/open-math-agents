import FormalConjectures.ErdosProblems.«21»

/-!
A two-sided eventual linear bound is split into its two one-sided halves.
Each half supplies its own constant; the larger of the two works for both.
-/

namespace OMA.R_Erdos21_erdos_21_variants_three_n_R1

/-- The upper half of the eventual two-sided estimate. -/
def H1 : Prop := ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, Erdos21.f n ≤ 3 * n + C

/-- The lower half of the eventual two-sided estimate. -/
def H2 : Prop := ∃ C : ℕ, ∀ᶠ n : ℕ in Filter.atTop, 3 * n ≤ Erdos21.f n + C

theorem main : H1 → H2 → type_of% @Erdos21.erdos_21.variants.three_n := by
  intro h1 h2
  rcases h1 with ⟨C1, hC1⟩
  rcases h2 with ⟨C2, hC2⟩
  refine ⟨max C1 C2, ?_⟩
  filter_upwards [hC1, hC2] with n hn1 hn2
  constructor
  · exact hn1.trans (Nat.add_le_add_left (Nat.le_max_left C1 C2) (3 * n))
  · exact hn2.trans (Nat.add_le_add_left (Nat.le_max_right C1 C2) (Erdos21.f n))

end OMA.R_Erdos21_erdos_21_variants_three_n_R1
