import Mathlib

/-!
# Orders of certain quotients of power series rings

Source: https://mathoverflow.net/questions/180069
Credit: @yintangyang123

The ideal `A` is the image of `C` in `E`. Each `f i` is evaluated at its own
variable `Tᵢ` before passing to `E`. Coprimality means that the two elements
have no common nonunit divisor.
-/

namespace OMA.S_mo_180069

abbrev Series (p d : ℕ) [Fact p.Prime] := MvPowerSeries (Fin d) (PadicInt p)

theorem main :
    ∀ (p d : ℕ) [Fact p.Prime] (g : Series p d) (hg : Irreducible g)
    (n : ℕ) (hn : 0 < n) (C : Ideal (Series p d)) (hpow : g ^ n ∈ C)
    (hcop : ∃ a ∈ C, ∃ b ∈ C, IsRelPrime a b)
    (f : Fin d → Polynomial (PadicInt p)) (hmonic : ∀ i, (f i).Monic),
    let K : Ideal (Series p d) := Ideal.span {g ^ n}
    let E := Series p d ⧸ K
    let π := Ideal.Quotient.mk K
    let A : Ideal E := C.map π
    let I : Ideal E := Ideal.span (Set.range fun i : Fin d =>
      π ((f i).eval₂ MvPowerSeries.C (MvPowerSeries.X i)))
    let QA := A ⧸ (I • (⊤ : Submodule E A))
    (Finite (E ⧸ I) ↔ Finite QA) ∧ (Finite (E ⧸ I) → Nat.card (E ⧸ I) ≤ Nat.card QA) := by
  sorry

end OMA.S_mo_180069
