import Mathlib

/-!
# MathOverflow 64821: expected Gowers norm of a random Boolean function

Source: https://mathoverflow.net/questions/64821
Credit: Sudharsan Rajendiran

For `f : 𝔽₂^n → 𝔽₂` the `k`-th Gowers norm is
`U_k(f) = (E_{x, y_1, …, y_k} (-1)^(Δ_{y_1, …, y_k} f(x)))^(1/2^k)`, where `Δ_y f(x) = f(x) + f(x + y)`.
The asker considers `E_f U_k(f)` over a uniformly random `f` for `1 ≤ k ≤ 3` and expects it to be
vanishingly small, i.e. not bounded below by a constant independent of `n`. We state this
expectation as `E_f U_k(f) → 0` as `n → ∞`, for each `k ∈ {1, 2, 3}`.

Conventions: `𝔽₂^n` is `Fin n → ZMod 2`. The iterated derivative is
`Δ_{y_1, …, y_k} f(x) = ∑_{S ⊆ {1, …, k}} f(x + ∑_{i ∈ S} y_i)` in `ZMod 2`, and the sign is
`(-1)^(value as a natural number)`. Expectations are plain averages over the finite sets involved
(`2^(n(k+1))` choices of `(x, y)` and `2^(2^n)` functions `f`).
-/

namespace OMA.S_mo_64821

/-- The iterated discrete derivative `Δ_{y_1, …, y_k} f (x)` over `𝔽₂`. -/
def iterDeriv {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (y : Fin k → Fin n → ZMod 2)
    (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ S : Finset (Fin k), f (x + ∑ i ∈ S, y i)

/-- The `2^k`-th power of the Gowers norm: `E_{x, y} (-1)^(Δ_y f(x))`. -/
noncomputable def gowersPow (n k : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  (∑ x : Fin n → ZMod 2, ∑ y : Fin k → Fin n → ZMod 2, (-1 : ℝ) ^ (iterDeriv f y x).val) /
    2 ^ (n * (k + 1))

/-- The `k`-th Gowers norm `U_k(f)`. -/
noncomputable def gowers (n k : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  gowersPow n k f ^ ((1 : ℝ) / 2 ^ k)

/-- The average of `U_k(f)` over all Boolean functions `f` on `𝔽₂^n`. -/
noncomputable def expectedGowers (n k : ℕ) : ℝ :=
  (∑ f : (Fin n → ZMod 2) → ZMod 2, gowers n k f) / 2 ^ (2 ^ n)

theorem main :
    ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      Filter.Tendsto (fun n : ℕ => expectedGowers n k) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_64821
