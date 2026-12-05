import Mathlib

/-!
# MathOverflow 264313: Lines in a hypersurface passing through a nonsingular point

Source: https://mathoverflow.net/questions/264313
Author: Izaak Meckler (2017-03-10)

Question: Suppose `X = {f = 0}` is the zero locus of a degree `d` polynomial `f` in `n` variables
over a field `k` of characteristic `0`. Fix an `m < n` dimensional affine plane `H` in `k^n`, and
suppose that for some nonsingular point `x ∈ X`, `X` contains `N` distinct lines `ℓ₁, ..., ℓ_N`
in `H` passing through `x` (whose span equals `H`). Is there a bound `N₀(n, d)` such that for
every `N ≥ N₀`, containing `N` such lines forces `X` to contain `H`?

Formalization:
- `H` is represented as `x +ᵥ W` for an `m`-dimensional `Submodule k (Fin n → k)` with
  `Module.finrank k W < n`.
- Nonsingularity of `x ∈ X` means `MvPolynomial.eval x f = 0` and some partial derivative
  `(MvPolynomial.pderiv i f)` does not vanish at `x`.
- Distinct lines `ℓ_j = {x + t • v j | t : k}` in `X ∩ H` through `x` spanning `H` are
  represented by `v : Fin N → (Fin n → k)` with `v j ≠ 0`, pairwise linearly independent
  (`∀ i ≠ j, ∀ c : k, v i ≠ c • v j`), `t • v j ∈ W` and `eval (x + t • v j) f = 0` for all
  `t : k`, and `Submodule.span k (Set.range v) = W`.
- Disproving `main` (`OMA.disproof`) shows no such bound exists in terms of `n` and `d`.
-/

namespace OMA.S_mo_264313

/-- Affirmative boundedness statement for MO 264313: for all `n, d`, there exists `N₀` such
that for every `N ≥ N₀`, any degree-`d` hypersurface `X ⊆ k^n` (`char k = 0`) containing `N`
distinct lines through a nonsingular point `x ∈ X` spanning an `m`-plane `x + W` (`m < n`)
must contain all of `x + W`. -/
theorem main :
    ∀ (n d : ℕ), ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
      ∀ (k : Type) [Field k] [CharZero k]
        (f : MvPolynomial (Fin n) k), f.totalDegree = d →
        ∀ (W : Submodule k (Fin n → k)), Module.finrank k W < n →
        ∀ (x : Fin n → k),
          MvPolynomial.eval x f = 0 →
          (∃ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i f) ≠ 0) →
        ∀ (v : Fin N → (Fin n → k)),
          (∀ j, v j ≠ 0) →
          (∀ i j, i ≠ j → ∀ c : k, v i ≠ c • v j) →
          (∀ j (t : k), t • v j ∈ W ∧ MvPolynomial.eval (x + t • v j) f = 0) →
          Submodule.span k (Set.range v) = W →
          ∀ w ∈ W, MvPolynomial.eval (x + w) f = 0 := by
  sorry

end OMA.S_mo_264313
