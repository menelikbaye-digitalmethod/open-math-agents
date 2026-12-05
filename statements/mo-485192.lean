import Mathlib

open scoped BigOperators

namespace OMA.S_mo_485192

def U : Set (ℤ → ℂ) :=
  {f | ∀ a : ℝ, 0 < a → Summable (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))}

def u : (ℤ → ℂ) → (ℤ → ℂ) := fun f k => f (k + 1)

def u_inv : (ℤ → ℂ) → (ℤ → ℂ) := fun f k => f (k - 1)

noncomputable def v (q : ℝ) : (ℤ → ℂ) → (ℤ → ℂ) := fun f k => (q : ℂ) ^ k * f k

noncomputable def v_inv (q : ℝ) : (ℤ → ℂ) → (ℤ → ℂ) := fun f k => (q : ℂ) ^ (-k) * f k

theorem main :
    ∀ (q : ℝ), 0 < q → q < 1 →
    -- U is a ℂ-submodule
    (0 : ℤ → ℂ) ∈ U ∧
    (∀ f g : ℤ → ℂ, f ∈ U → g ∈ U → f + g ∈ U) ∧
    (∀ (c : ℂ) (f : ℤ → ℂ), f ∈ U → c • f ∈ U) ∧
    -- U is dense in ℓ²(ℤ)
    (∀ f : ℤ → ℂ, Summable (fun k : ℤ => ‖f k‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ g : ℤ → ℂ,
        g ∈ U ∧ Summable (fun k : ℤ => ‖f k - g k‖ ^ 2) ∧
        (∑' k : ℤ, ‖f k - g k‖ ^ 2) < ε ^ 2) ∧
    -- seminorms finite on U
    (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      Summable (fun k : ℤ => ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))) ∧
    -- nuclearity witness: Hilbert-Schmidt inclusions
    (∀ a b : ℝ, 0 < a → a < b →
      Summable (fun k : ℤ => Real.exp (-2 * (b - a) * |(k : ℝ)|))) ∧
    -- u and u⁻¹ preserve U
    (∀ f : ℤ → ℂ, f ∈ U → u f ∈ U) ∧
    (∀ f : ℤ → ℂ, f ∈ U → u_inv f ∈ U) ∧
    -- v and v⁻¹ preserve U
    (∀ f : ℤ → ℂ, f ∈ U → v q f ∈ U) ∧
    (∀ f : ℤ → ℂ, f ∈ U → v_inv q f ∈ U) ∧
    -- seminorm inequalities for u
    (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖u f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        Real.exp (2 * a) * (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))) ∧
    (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖u_inv f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        Real.exp (2 * a) * (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|))) ∧
    -- seminorm inequalities for v
    (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖v q f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * (a + (-Real.log q)) * |(k : ℝ)|))) ∧
    (∀ f : ℤ → ℂ, f ∈ U → ∀ a : ℝ, 0 < a →
      (∑' k : ℤ, ‖v_inv q f k‖ ^ 2 * Real.exp (2 * a * |(k : ℝ)|)) ≤
        (∑' k : ℤ, ‖f k‖ ^ 2 * Real.exp (2 * (a + (-Real.log q)) * |(k : ℝ)|))) ∧
    -- quantum torus relation
    (∀ f : ℤ → ℂ, f ∈ U → u (v q f) = fun k => (q : ℂ) * v q (u f) k)
    := by
  sorry

end OMA.S_mo_485192
