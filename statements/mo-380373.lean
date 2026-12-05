import Mathlib

/-!
# Amenable groups whose exponential growth is never pinched

Source: https://mathoverflow.net/questions/380373
Credit: @petepp2

For a finitely generated group `G` with finite generating set `S`, let `b_n^S` be the size of the
ball of radius `n`. The growth is pinched exponential with respect to `S` if there are constants
`0 < K < L` and `M > 0` with `K e^{Mn} ≤ b_n^S ≤ L e^{Mn}` for all `n`.

Question: what are examples of amenable groups of exponential growth for which no finite
generating set gives pinched exponential growth?

Amenability is stated through the Følner condition (equivalent for countable groups). We state
that such a group exists.
-/

namespace OMA.S_mo_380373

open Classical in
/-- Følner condition. -/
noncomputable def Folner (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, (((F.image (s * ·)) \ F).card : ℝ) ≤ ε * F.card

/-- The ball of radius `n` for the generating set `S`. -/
def ball {G : Type} [Group G] (S : Finset G) (n : ℕ) : Set G :=
  {g | ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, x ∈ S ∨ x⁻¹ ∈ S) ∧ l.prod = g}

/-- The growth function `b_n^S`. -/
noncomputable def b {G : Type} [Group G] (S : Finset G) (n : ℕ) : ℝ := Nat.card (ball S n)

/-- `S` generates `G`. -/
def Generates {G : Type} [Group G] (S : Finset G) : Prop := Subgroup.closure (S : Set G) = ⊤

/-- Pinched exponential growth with respect to `S`. -/
def Pinched {G : Type} [Group G] (S : Finset G) : Prop :=
  ∃ K L M : ℝ, 0 < K ∧ K < L ∧ 0 < M ∧
    ∀ n : ℕ, K * Real.exp (M * n) ≤ b S n ∧ b S n ≤ L * Real.exp (M * n)

/-- MathOverflow 380373: some finitely generated amenable group of exponential growth has
pinched exponential growth for no finite generating set. -/
theorem main : ∃ (G : Type) (_ : Group G), (∃ S : Finset G, Generates S) ∧ Folner G ∧
    (∃ S : Finset G, Generates S ∧ ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, c ^ n ≤ b S n) ∧
    ∀ S : Finset G, Generates S → ¬ Pinched S := by
  sorry

end OMA.S_mo_380373
