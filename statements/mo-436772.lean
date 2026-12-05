import Mathlib

/-!
# Factorization of the shift of a canonical product
[Source](https://mathoverflow.net/questions/436772)
-/

namespace OMA.S_mo_436772

/-- The Weierstrass elementary factor of genus 2: `E₂(u) = (1 - u) * exp(u + u^2 / 2)`. -/
noncomputable def weierstrassE2 (u : ℂ) : ℂ :=
  (1 - u) * Complex.exp (u + u ^ 2 / 2)

theorem main :
    ∀ {ι : Type*} (w : ι → ℂ) (m : ℕ) (a b c p : ℂ),
      (∀ i, w i ≠ 0) →
      Summable (fun i => ‖w i‖⁻¹ ^ 3) →
      p ≠ 0 →
      let F : ℂ → ℂ := fun z =>
        z ^ m * Complex.exp (a * z ^ 2 + b * z + c) * ∏' i, weierstrassE2 (z / w i)
      let S : Set ι := {i | w i = -p}
      let k : ℕ := Nat.card S
      let s : ℂ :=
        a - (m : ℂ) / (2 * p ^ 2) + (k : ℂ) / (2 * p ^ 2) +
          ∑' i : {i : ι // w i ≠ -p}, (1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2))
      let t : ℂ :=
        (b - 2 * a * p) - (m : ℂ) / p - 2 * (k : ℂ) / p +
          ∑' i : {i : ι // w i ≠ -p}, (1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p))
      let expU : ℂ :=
        Complex.exp (a * p ^ 2 - b * p + c) * (-p) ^ m * (Complex.exp (3 / 2) / p) ^ k *
          ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (-p / w i.1)
      S.Finite ∧
      Summable (fun i : {i : ι // w i ≠ -p} =>
        1 / (2 * w i.1 ^ 2) - 1 / (2 * (w i.1 + p) ^ 2)) ∧
      Summable (fun i : {i : ι // w i ≠ -p} =>
        1 / w i.1 - p / w i.1 ^ 2 - 1 / (w i.1 + p)) ∧
      Multipliable (fun i : {i : ι // w i ≠ -p} => weierstrassE2 (-p / w i.1)) ∧
      ∃ u : ℂ, Complex.exp u = expU ∧
        ∀ z : ℂ,
          F (z - p) =
            z ^ k * Complex.exp (s * z ^ 2 + t * z + u) *
              weierstrassE2 (z / p) ^ m *
              ∏' i : {i : ι // w i ≠ -p}, weierstrassE2 (z / (w i.1 + p)) := by
  sorry

end OMA.S_mo_436772
