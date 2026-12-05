import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2

-- Credit: @Oceanswave

/-!
# Second Hardy–Littlewood Conjecture (`2y < x`): Mod-210 Discharge of `y = 69` and Prime-Endpoint Shrinkage

`HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2` asks that for all `x, y : ℕ` with
`69 ≤ y`, `2 * y < x`, and `(x + y).Prime`, `π (x + y) ≤ π x + π y`.
(The parent reduction `R2` discharged `y ≤ 68` via the mod-30 wheel, which hits a barrier at
`y = 69` where mod-30 windows can contain `20 > 19 = π 69` coprime residues.)

This reduction performs two genuine improvements:
1. **Mod-210 (`30` + `7`) wheel discharge of `y = 69` (`H1`)**: for every `x > 138`, splitting
   `[x + 1, x + 70)` around an aligned mod-30 block `[30(q+1), 30(q+2))` bounds the primes in
   `(x, x + 69]` by `7 + 8 + 4 = 19 = π 69` (the aligned block loses at least one mod-30 coprime
   residue to divisibility by `7`, the flanking prefix+suffix form one complete mod-30 residue
   system with `≤ 8` coprime residues, and the final 9-element tail has `≤ 4` mod-6 coprime
   residues).
2. **Prime-endpoint shrinkage (`main`)**: by induction on `y`, whenever `70 ≤ y` and
   `¬ (x + 1).Prime`, replacing `(x, y)` by `(x + 1, y - 1)` preserves `x + y` (still prime),
   preserves `2 * y < x`, keeps `π (x + 1) = π x`, and only decreases `π y`, terminating either
   at `y = 69` (`H1`) or at a prime-to-prime interval `(x + 1).Prime ∧ (x + y).Prime` with
   `70 ≤ y` (`H2`).

* `H1`: Unconditional mod-210 wheel discharge of `y = 69`: `∀ x > 138, π (x + 69) ≤ π x + π 69`.
* `H2`: Open core restricted to `70 ≤ y`, `2 * y < x`, and both endpoints prime:
  `(x + 1).Prime` and `(x + y).Prime`.
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1

open scoped Nat.Prime

/-- Unconditional mod-210 wheel discharge of `y = 69` for all `x > 138`. -/
def H1 : Prop :=
  ∀ x : ℕ, 138 < x → π (x + 69) ≤ π x + π 69

/-- Open core with `70 ≤ y`, `2 * y < x`, and both interval endpoints prime (`(x + 1).Prime` and
`(x + y).Prime`). -/
def H2 : Prop :=
  ∀ x y : ℕ, 70 ≤ y → 2 * y < x → (x + 1).Prime → (x + y).Prime →
    π (x + y) ≤ π x + π y

theorem main : H1 → H2 → OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2.H2 := by
  intro h1 h2 x y
  induction y generalizing x with
  | zero => intro hy; omega
  | succ y ih =>
    intro hy hxy hsum
    by_cases hy69 : y + 1 = 69
    · rw [hy69]
      exact h1 x (by omega)
    · have hy70 : 70 ≤ y + 1 := by omega
      by_cases hx1 : (x + 1).Prime
      · exact h2 x (y + 1) hy70 hxy hx1 hsum
      · have hsum' : (x + 1 + y).Prime := by
          have heq : x + 1 + y = x + (y + 1) := by omega
          rwa [heq]
        have hstep : π (x + 1 + y) ≤ π (x + 1) + π y :=
          ih (x + 1) (by omega) (by omega) hsum'
        have hpx : π (x + 1) = π x := by
          change Nat.count Nat.Prime (x + 1 + 1) = Nat.count Nat.Prime (x + 1)
          rw [Nat.count_succ, if_neg hx1, Nat.add_zero]
        have hpy : π y ≤ π (y + 1) := Nat.monotone_primeCounting (by omega)
        have heq : x + (y + 1) = x + 1 + y := by omega
        rw [heq]
        omega

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R1
