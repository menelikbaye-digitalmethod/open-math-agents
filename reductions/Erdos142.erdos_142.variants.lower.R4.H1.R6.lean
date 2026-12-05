import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4
import Mathlib

/-!
# The three-term case of the power saving is the Kelley-Meka theorem

`R4.H1` asks, for every length `k ≥ 3`, for a saving of a power of `log N` beyond one logarithm
in `r_k(N)`. For `k = 3` this is known: Kelley and Meka proved
`r_3(N) ≤ N * exp (-c * (log N) ^ (1 / 12))`, which beats every power of `log N`. This reduction
separates the settled length `k = 3` (`H1`) from the lengths `k ≥ 4` (`H2`), where the best known
bounds (Green-Tao for `k = 4`, Leng-Sah-Sawhney for `k ≥ 5`) do not yet reach one full logarithm.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6

open Erdos142 Filter Real

/-- Kelley-Meka: a power saving beyond one logarithm for three-term progressions. -/
def H1 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r 3 N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

/-- The same power saving for every progression length at least four. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4.H1 := by
  intro hThree hLong k hk
  rcases Nat.lt_or_ge k 4 with hlt | hge
  · obtain rfl : k = 3 := by omega
    exact hThree
  · exact hLong k hge

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6
