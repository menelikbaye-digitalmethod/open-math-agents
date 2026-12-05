import Mathlib

/-!
# Non-rigid ultrapowers in ZFC?

Source: https://mathoverflow.net/questions/408178
Credit: @ssepic

Question: can ZFC prove that for every countably infinite structure `𝒜` in a countable
language there is an ultrafilter `𝒰` on `ω` such that the ultrapower `𝒜^𝒰` has a nontrivial
automorphism?

We state the claim itself (whose proof in Lean would be a proof from the ambient foundations,
which interpret ZFC): for every countable first-order language `L` (countably many function
and relation symbols, `Countable L.Symbols`) and every `L`-structure `M` that is countable and
infinite, there is an ultrafilter `U` on `ℕ` (`= ω`) such that the ultrapower
`M^ℕ / U` (Mathlib's `Filter.Product`, with its induced `L`-structure) has an automorphism
(an `L`-isomorphism onto itself) other than the identity. As in the source, `U` is any
ultrafilter on `ω`; no further condition is imposed.
-/

namespace OMA.S_mo_408178

open FirstOrder

/-- Every countably infinite structure in a countable language has an ultrapower by some
ultrafilter on `ℕ` with a nontrivial automorphism. -/
theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (M : Type) [L.Structure M],
      Countable M → Infinite M →
        ∃ U : Ultrafilter ℕ,
          ∃ σ : ((U : Filter ℕ).Product fun _ : ℕ => M) ≃[L]
              ((U : Filter ℕ).Product fun _ : ℕ => M),
            σ ≠ FirstOrder.Language.Equiv.refl L _ := by
  sorry

end OMA.S_mo_408178
