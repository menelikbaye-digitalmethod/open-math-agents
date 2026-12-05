import Mathlib

/-!
# Concentration bounds on a weighted multinomial sum

Source: https://mathoverflow.net/questions/251437
Credit: @Cuize Han

Question (MathOverflow 251437, 2016). Let `Y_1, ..., Y_n` be i.i.d. uniform on the standard basis
`{e_1, ..., e_L}` of `ℝ^L`, and let `h ∈ ℝ^n` with `∑ h_k = 0`. Put `S(h) = ‖∑_k h_k Y_k‖_2`. In the
regime `‖h‖_2² ≍ L/n`, `‖h‖_∞ ≍ L/n` and `L/n = o(1)`, can one get `P(S(h) ≥ 1) ≤ C exp(-c n)` for
some universal positive constants `C, c`?

`main` states that the answer is no. For suitable implied constants of `≍` (here
`a = 1` and `A = 4`) there are no `C`, `c > 0` and threshold `δ > 0` (playing the role of
`L/n = o(1)`) such that `P(S(h) ≥ 1) ≤ C exp(-c n)` holds for all `n`, `L ≥ 2` and `h` with
`L ≤ δ n`, `∑ h_k = 0`, `a L/n ≤ ‖h‖_2² ≤ A L/n` and `a L/n ≤ ‖h‖_∞ ≤ A L/n`.

Conventions:
* An outcome is `Y : Fin n → Fin L` (`Y k = i` means `Y_k = e_i`), and all `L^n` outcomes are
  equally likely. `P(S(h) ≥ 1)` is the number of outcomes with `S(h)^2 ≥ 1` divided by `L^n`.
* `S(h)^2 = ∑_i (∑_{k : Y k = i} h_k)^2`, the squared Euclidean norm of `∑_k h_k e_{Y k}`.
* The post also asks whether the bound holds under unspecified stronger assumptions. That part is
  open-ended and is not formalized.
-/

namespace OMA.S_mo_251437

/-- `S(h)^2 = ‖∑_k h_k e_{Y k}‖²` for the outcome `Y`. -/
def S2 {n L : ℕ} (h : Fin n → ℝ) (Y : Fin n → Fin L) : ℝ :=
  ∑ i : Fin L, (∑ k ∈ Finset.univ.filter (fun k => Y k = i), h k) ^ 2

/-- `P(S(h) ≥ 1)` for i.i.d. uniform `Y_k`. -/
noncomputable def probTail (n L : ℕ) (h : Fin n → ℝ) : ℝ :=
  ((Finset.univ.filter (fun Y : Fin n → Fin L => 1 ≤ S2 h Y)).card : ℝ) / (L : ℝ) ^ n

/-- No exponential tail bound `P(S(h) ≥ 1) ≤ C exp(-c n)` holds in the stated regime. -/
theorem main : ¬ ∀ a A : ℝ, 0 < a → a ≤ A → ∃ C c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ (n L : ℕ) (h : Fin n → ℝ), 2 ≤ L → (L : ℝ) ≤ δ * n → ∑ k, h k = 0 →
      a * L / n ≤ ∑ k, h k ^ 2 → ∑ k, h k ^ 2 ≤ A * L / n →
      (∃ k, a * L / n ≤ |h k|) → (∀ k, |h k| ≤ A * L / n) →
      probTail n L h ≤ C * Real.exp (-c * n) := by
  sorry

end OMA.S_mo_251437
