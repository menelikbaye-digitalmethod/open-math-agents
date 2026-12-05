import FormalConjectures.GreensOpenProblems.«21»

/-! Reduction of Rado's boundedness conjecture through the modular route suggested in the
literature: Milićević's uniform 2-adic colouring input, conversion to uniform finite-window
integer colourings, and the compactness transfer to colourings of `ℕ`. -/

namespace OMA.R_Green21_green_21_R2

open Green21

/-- Milićević's uniform 2-adic modular colouring conjecture. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, ∀ r : ℕ, 0 < r →
    ∀ a : Fin k → ZMod (2 ^ r), ∃ col : ZMod (2 ^ r) → Fin K,
      ∀ x : Fin k → ZMod (2 ^ r), (∀ i j, col (x i) = col (x j)) →
        ∑ i, a i * x i = 0 → ∀ i, 2 ^ (r - maxDepth a) ∣ (x i).val

/-- Conversion of uniform 2-adic modular colourings into uniform finite-window colourings
for integer equations failing Rado's condition. -/
def H2 : Prop :=
  (∀ k : ℕ, ∃ K : ℕ, ∀ r : ℕ, 0 < r →
    ∀ a : Fin k → ZMod (2 ^ r), ∃ col : ZMod (2 ^ r) → Fin K,
      ∀ x : Fin k → ZMod (2 ^ r), (∀ i j, col (x i) = col (x j)) →
        ∑ i, a i * x i = 0 → ∀ i, 2 ^ (r - maxDepth a) ∣ (x i).val) →
  ∀ k : ℕ, ∃ K : ℕ, ∀ a : Fin k → ℤ, ¬ RadoCondition a →
    ∀ N : ℕ, ∃ col : ℕ → Fin K,
      ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ N) →
        (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0

/-- Compactness transfer: if every finite window has a `K`-colouring avoiding monochromatic
solutions, uniformly in the coefficients, then `K` colours suffice on all positive integers. -/
def H3 : Prop :=
  ∀ k K : ℕ,
    (∀ a : Fin k → ℤ, ¬ RadoCondition a →
      ∀ N : ℕ, ∃ col : ℕ → Fin K,
        ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ N) →
          (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0) →
    ∀ a : Fin k → ℤ, ¬ RadoCondition a → minColours a ≤ K

theorem main : H1 → H2 → H3 → type_of% @Green21.green_21 := by
  intro hmil hconvert hcompact
  have hfin : ∀ k : ℕ, ∃ K : ℕ, ∀ a : Fin k → ℤ, ¬ RadoCondition a →
      ∀ N : ℕ, ∃ col : ℕ → Fin K,
        ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → (∀ i, x i ≤ N) →
          (∀ i j, col (x i) = col (x j)) → ∑ i, a i * x i ≠ 0 := hconvert hmil
  refine ⟨fun k ↦ Classical.choose (hfin k), ?_⟩
  intro k a ha
  exact hcompact k (Classical.choose (hfin k)) (Classical.choose_spec (hfin k)) a ha

end OMA.R_Green21_green_21_R2
