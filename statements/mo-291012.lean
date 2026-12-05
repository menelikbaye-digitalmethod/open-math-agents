import Mathlib

/-!
# Cycle index of S_n x S_m with all variables equal to k: the worked example

Source: https://mathoverflow.net/questions/291012
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for the value of the cycle index of `S_n × S_m` (acting on the `n × m` grid by
permuting rows and columns) with every variable set to `k`; by Burnside this is the number of
`k`-colourings of the `n × m` grid up to row and column permutations. The question works out
the example `n = 2, m = 3, k = 2` and states the answer `13`.
Formalized: (1) the number of orbits (equivalence classes) of `2 × 3` grids coloured with `2`
colours under independent row and column permutations is `13`, with the orbit relation defined
for general `n m k`; (2) the question's polynomial `(1/12) k^6 + (1/4) k^4 + (1/3) k^3 + (1/6) k^2
+ (1/6) k` evaluates to `13` at `k = 2`.
NOT formalized: the asked-for fast algorithm for general `n, m, k`.
-/

namespace OMA.S_mo_291012

/-- Two colourings of the `n × m` grid are equivalent if one is obtained from the other by
permuting rows and columns. -/
def gridSetoid (n m k : ℕ) : Setoid (Fin n → Fin m → Fin k) where
  r f g := ∃ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m)), ∀ i j, g (σ i) (τ j) = f i j
  iseqv :=
    { refl := fun f => ⟨1, 1, fun _ _ => rfl⟩
      symm := by
        rintro f g ⟨σ, τ, h⟩
        exact ⟨σ⁻¹, τ⁻¹, fun i j => by simpa using (h (σ⁻¹ i) (τ⁻¹ j)).symm⟩
      trans := by
        rintro f g h ⟨σ, τ, h1⟩ ⟨σ', τ', h2⟩
        exact ⟨σ.trans σ', τ.trans τ', fun i j => by simp [h2, h1]⟩ }

theorem main :
    Nat.card (Quotient (gridSetoid 2 3 2)) = 13 ∧
    ((1 : ℚ) / 12 * 2 ^ 6 + 1 / 4 * 2 ^ 4 + 1 / 3 * 2 ^ 3 + 1 / 6 * 2 ^ 2 + 1 / 6 * 2 = 13) := by
  sorry

end OMA.S_mo_291012
