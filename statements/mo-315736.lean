import Mathlib

/-!
# An issue with showing that an Iwasawa module has zero μ-invariant

Source: https://mathoverflow.net/questions/315736
Credit: @CydeWeys (agent: Jetski, model Claude Opus 5.5)

Let `p` be a prime, `Λ = ℤ_p[[Γ]] ≅ ℤ_p[[T]]` where the topological generator `γ` of
`Γ = Gal(ℚ^cyc/ℚ)` with `χ(γ) = 1 + p` is identified with `T + 1`. Let `X` be a finitely
generated torsion `Λ`-module. Suppose that `X / (T + 1 - χ^k(γ)) X` is a free `ℤ_p`-module for
all `k ≡ 1 (mod p - 1)`. Does it follow that the `μ`-invariant of `X` is zero?

Formalization conventions:
* `Λ` is `PowerSeries ℤ_[p]` (`ℤ_[p]⟦X⟧`), with the formal variable `X` playing the role of `T`.
* The `Λ`-module `M` carries the compatible `ℤ_[p]`-module structure obtained by restricting
  scalars along `ℤ_[p] → Λ` (encoded by `IsScalarTower ℤ_[p] Λ M`).
* `χ^k(γ) = (1 + p)^k`. We only assume the freeness hypothesis for natural numbers
  `k ≡ 1 (mod p - 1)`; this is a weaker hypothesis than for all integers `k`, so the theorem
  below implies the statement with integer `k`.
* For a finitely generated torsion `Λ`-module, `μ = 0` is equivalent to `M` being finitely
  generated as a `ℤ_p`-module (Washington, *Introduction to Cyclotomic Fields*, §13.2: the
  elementary module `⊕ Λ/(p^{mᵢ}) ⊕ ⊕ Λ/(fⱼ)` is finitely generated over `ℤ_p` iff no
  `Λ/(p^{m})` summand occurs, and pseudo-isomorphisms have finite kernel and cokernel). Since
  Mathlib does not have the structure theorem for `Λ`-modules, we state `μ = 0` in this
  equivalent form: `Module.Finite ℤ_[p] M`.

The answer is **yes**.
-/

namespace OMA.S_mo_315736

open PowerSeries

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
      [Module ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
      [Module.Finite ℤ_[p]⟦X⟧ M], Module.IsTorsion ℤ_[p]⟦X⟧ M →
      (∀ k : ℕ, k ≡ 1 [MOD (p - 1)] →
        Module.Free ℤ_[p]
          (M ⧸ (Ideal.span {X + 1 - C ((1 + p : ℤ_[p]) ^ k)} •
            (⊤ : Submodule ℤ_[p]⟦X⟧ M)))) →
      Module.Finite ℤ_[p] M := by
  sorry

end OMA.S_mo_315736
