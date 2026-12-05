import Mathlib

/-!
# Is a discrete harmonic function bounded below on a large portion of ℤ² constant?

Source: https://mathoverflow.net/questions/440978 (katago, CC BY-SA 4.0).
Credit: @jeremyfo

The source quotes a theorem (Buhovsky, Logunov, Malinnikova, Sodin, Duke Math. J.,
https://doi.org/10.1215/00127094-2021-0037). Let `Q_N = {(n, m) : |n|, |m| ≤ N}`. For
`ε ∈ (0,1)`, `|u|` is bounded by `1` on a `(1 - ε)` portion of `ℤ²` if for some `N₀ > 0`,
`|Q_N ∩ {|u| ≤ 1}| ≥ (1 - ε) |Q_N|` for all `N ≥ N₀`. Theorem: there exists `ε > 0` such that
if `u` is a harmonic function on `ℤ²` and `|u|` is bounded by `1` on a `(1 - ε)` portion of
`ℤ²`, then `u` is constant. Question: is the result still true if `u` is only bounded above
(rather than bounded) on a large portion of `ℤ²`?

`main` states the positive answer: the theorem with the condition `|u| ≤ 1` replaced by
`u ≤ 1`. A negative answer is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* A harmonic function on `ℤ²` is a real function whose value at each point is the average of
  its values at the four neighbours.
* The title says bounded below and the body says bounded above. The two are equivalent, by
  replacing `u` with `-u`; `main` follows the body.
-/

namespace OMA.S_mo_440978

/-- `u` is harmonic on `ℤ²`: its value at each point is the average of its values at the four
neighbouring points. -/
def IsHarmonic (u : ℤ × ℤ → ℝ) : Prop :=
  ∀ n m : ℤ, u (n, m) = (u (n + 1, m) + u (n - 1, m) + u (n, m + 1) + u (n, m - 1)) / 4

/-- The square `Q_N = {(n, m) : |n|, |m| ≤ N}`. -/
noncomputable def Q (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

/-- `u` is bounded above by `1` on a `(1 - ε)` portion of `ℤ²`: for some `N₀`, at least
`(1 - ε) |Q_N|` points `x` of `Q_N` satisfy `u x ≤ 1`, for all `N ≥ N₀`. -/
def BoundedAboveOnPortion (ε : ℝ) (u : ℤ × ℤ → ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (1 - ε) * ((Q N).card : ℝ) ≤ ((Set.ncard {x : ℤ × ℤ | x ∈ Q N ∧ u x ≤ 1} : ℕ) : ℝ)

theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ u : ℤ × ℤ → ℝ, IsHarmonic u → BoundedAboveOnPortion ε u →
        ∃ c : ℝ, ∀ x : ℤ × ℤ, u x = c := by
  sorry

end OMA.S_mo_440978
