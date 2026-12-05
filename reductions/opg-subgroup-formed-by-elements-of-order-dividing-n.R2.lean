import OMAStatements.S_opg_subgroup_formed_by_elements_of_order_dividing_n

/-!
# Elements of order dividing `n`: split off abelian groups

H1 is the case of an abelian group `G`. There `x ↦ x ^ n` is a homomorphism, so the solutions of
`x ^ n = 1` always form a subgroup (its kernel), whatever their number.
H2 is the remaining case: `G` is not abelian.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2

/-- Abelian groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), (∀ a b : G, a * b = b * a) →
    0 < n → n ∣ Fintype.card G → {x : G | x ^ n = 1}.ncard = n →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

/-- The remaining case: non-abelian groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), ¬ (∀ a b : G, a * b = b * a) →
    0 < n → n ∣ Fintype.card G → {x : G | x ^ n = 1}.ncard = n →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_subgroup_formed_by_elements_of_order_dividing_n.main := by
  intro h1 h2 G _ _ n
  by_cases h : ∀ a b : G, a * b = b * a
  · exact h1 G n h
  · exact h2 G n h

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2
