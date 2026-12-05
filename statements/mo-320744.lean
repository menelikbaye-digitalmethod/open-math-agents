import Mathlib

/-!
# Are maximal tori conjugate Zariski-locally?

Source: https://mathoverflow.net/questions/320744
Credit: @yhay81

The question asks whether two maximal tori `T`, `T'` of a reductive group scheme `G → S`
are conjugate Zariski-locally on `S`, even when `T` is split. A comment answers no with
`S = Spec ℝ` (a one-point space, so Zariski-locally means globally) and `G = SL₂`: the
standard diagonal torus and `SO₂` are maximal tori that are not conjugate over `ℝ`.

The non-conjugacy is stated here on real points, which is what it amounts to over `ℝ`:
there is no `g ∈ SL₂(ℝ)` whose conjugation carries the diagonal subgroup
`{diag(a, a⁻¹)}` of `SL₂(ℝ)` onto the rotation group
`SO₂(ℝ) = {[[c, -s], [s, c]] : c² + s² = 1}`. A conjugation over `ℝ` of the two tori as
subgroup schemes would give such a `g` on real points.

Not stated here: that these two subgroups are maximal tori (this needs group schemes,
which Mathlib does not have), and the general question.
-/

namespace OMA.S_mo_320744

theorem main :
    ¬ ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
        (fun M => g * M * g⁻¹) ''
            {M : Matrix.SpecialLinearGroup (Fin 2) ℝ | (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
              (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0} =
          {M : Matrix.SpecialLinearGroup (Fin 2) ℝ |
            (M : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ∧
              (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = -(M : Matrix (Fin 2) (Fin 2) ℝ) 1 0} := by
  sorry

end OMA.S_mo_320744
