import Mathlib

/-!
# A new arranging of discrete sine transform

Source: https://mathoverflow.net/questions/435098
Credit: @Andyi955

Let `n = 2 * m` (`m ≥ 1`) be a positive even integer, and let `S` (`dstV n`) be the `n × n`
discrete sine transform matrix of type V with entries
`S k l = sin ((k + 1) * (l + 1) * π / (n + 1 / 2))` for `k, l ∈ {0, ..., n - 1}`.

The question asks for a vector `v = (v_0, ..., v_{n - 1}) ∈ ℝ^n` such that:
* `v j = sin (2 * (j + 1) * π / (n + 1 / 2))` whenever `j` is even;
* the inner product of `v` with the `l`-th column of `S` equals `1` for `l = 0` and `0` for all
  other even `l`.

The postscript asks to prove that the `m × m` submatrix `S̃` (`dstVSub m`) of `S` formed by the
odd rows (`k = 2a + 1`) and even columns (`l = 2b`) is invertible, which immediately implies the
existence of such a vector `v`.

Translation choices:
* Even positive dimension `n` is parametrized as `n = 2 * m` with `1 ≤ m`.
* Invertibility of the real square matrix `dstVSub m` is expressed as `(dstVSub m).det ≠ 0`.
* `main` asserts both invertibility of `dstVSub m` and existence of the requested vector `v`.
-/

namespace OMA.S_mo_435098

/-- The `n × n` discrete sine transform matrix of type V. -/
noncomputable def dstV (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l =>
    Real.sin (((k.val : ℝ) + 1) * ((l.val : ℝ) + 1) * Real.pi / ((n : ℝ) + 1 / 2))

/-- The `m × m` submatrix of `dstV (2 * m)` on odd rows (`2a + 1`) and even columns (`2b`). -/
noncomputable def dstVSub (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b =>
    dstV (2 * m) ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val, by omega⟩

theorem main :
    ∀ m : ℕ, 1 ≤ m →
      (dstVSub m).det ≠ 0 ∧
      ∃ v : Fin (2 * m) → ℝ,
        (∀ j : Fin (2 * m), Even j.val →
          v j = Real.sin (2 * ((j.val : ℝ) + 1) * Real.pi / ((2 * m : ℝ) + 1 / 2))) ∧
        (∀ l : Fin (2 * m), Even l.val →
          ∑ k : Fin (2 * m), v k * dstV (2 * m) k l = if l.val = 0 then 1 else 0) := by
  sorry

end OMA.S_mo_435098
