import OMAReductions.R_oeis_a085044_R1
import Mathlib

-- Reduction oeis-a085044.R1.H3.R1 of step oeis-a085044.R1.H3
-- Credit: @PetrouilFan

/-!
# Seed-decomposition form of the 8 | n step

The step `H3` asks: for `1 ≤ n` with `8 ∣ n`, there is a `k ≥ 1` with
`n.divisors.card + k.divisors.card = (n + k).divisors.card`.

The parent's proved `lift` lemma scales a coprime seed equation: from
`d.divisors.card + c.divisors.card = (d + c).divisors.card` with `d, c, d + c`
all coprime to `m`, it gives the equation for `d * m`, `c * m`.

`H1` is the seed-decomposition open core: it asks, for every `n` divisible by
8, for a factorisation `n = d * m` and a seed `c` (with `c * m ≥ 1`) satisfying
the coprime conditions and the seed equation. `H2` is the proved `lift` bridge.
The glue takes the seed from `H1` and lifts it with `H2`, choosing `k = c * m`.
Neither hypothesis restates the target and neither depends on an answer.
-/

namespace OMA.R_oeis_a085044_R1_H3_R1

open Classical

/-- Open core: decompose `n = d * m` and find a coprime seed `c` with the
divisor-card equation at the seed level. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 8 ∣ n →
    ∃ d c m : ℕ, n = d * m ∧ 1 ≤ c * m ∧
      Nat.Coprime d m ∧ Nat.Coprime c m ∧ Nat.Coprime (d + c) m ∧
      d.divisors.card + c.divisors.card = (d + c).divisors.card

/-- Upstream-proved bridge (R1.lean:38 `lift`): scaling a coprime seed equation. -/
def H2 : Prop :=
  ∀ d c m : ℕ, Nat.Coprime d m → Nat.Coprime c m → Nat.Coprime (d + c) m →
    d.divisors.card + c.divisors.card = (d + c).divisors.card →
    (d * m).divisors.card + (c * m).divisors.card = (d * m + c * m).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R1.H3 := by
  intro hOpen hLift n hn h8
  obtain ⟨d, c, m, hdm, hk, hd, hc, hdc, hseed⟩ := hOpen n hn h8
  refine ⟨c * m, hk, ?_⟩
  rw [hdm]
  exact hLift d c m hd hc hdc hseed

end OMA.R_oeis_a085044_R1_H3_R1
