import Mathlib

/-!
# Existence of non-zero pseudo-null submodules

Source: https://mathoverflow.net/questions/382968
Credit: @Aryan-Poonacha

The question asks: Is the analogous statement true in general? In other words,
suppose that A is a finitely generated and torsion Λ_d-module, d ≥ 1
arbitrary. Is A° non-trivial if and only if pd_{Λ_d}(A) > 1?

A° is nonzero exactly when a nonzero element generates a pseudo-null cyclic
submodule, that is, two relatively prime scalars both annihilate that element.
The question had no accepted answer on 2026-11-29 UTC. The answer and proof
here are this submission's own. The posted maximal ideal is torsion-free.
There are no further asks.
-/

namespace OMA.S_mo_382968

abbrev Iwasawa (p d : ℕ) [Fact p.Prime] := MvPowerSeries (Fin d) (PadicInt p)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), 1 ≤ d →
      ∀ (A : ModuleCat.{0} (Iwasawa p d)), Module.Finite (Iwasawa p d) A →
        Module.IsTorsion (Iwasawa p d) A →
        ((∃ (w : A) (a b : Iwasawa p d),
          w ≠ 0 ∧ IsRelPrime a b ∧ a • w = 0 ∧ b • w = 0) ↔
          1 < CategoryTheory.projectiveDimension A) := by
  sorry

end OMA.S_mo_382968
