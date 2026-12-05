import OMAReductions.R_oeis_a085758_R1

-- Credit: @givanse

/-!
# Carmichael's totient conjecture for multiples of `1764`: the classical step at `43`

Target: step `oeis-a085758.R1.H2`: if `φ(x) = 2m` and `1764 = 2² · 3² · 7² ∣ x`, then `φ(x) = 2m` has
a second solution `y ≠ x`.

Klee's argument (1947): since `43 - 1 = 42 = 2 · 3 · 7` and `4, 9, 49 ∣ x`, write `x = 42 z` with
`42 ∣ z`. For `p² ∣ m` one has `φ(m) = p φ(m / p)`; applied to `2`, `3` and `7` this gives
`φ(x) = 42 φ(z)`.
* If `43 ∤ x`, then `y = 43 z` has `φ(y) = φ(43) φ(z) = 42 φ(z) = φ(x)` and `y ≠ x`.
* If `43 ∣ x` but `43² ∤ x`, write `x = 43 t` with `43 ∤ t`, so `φ(x) = 42 φ(t)`, and `1764 ∣ t`.
  Then `y = 42 t` has `φ(y) = 42 φ(t) = φ(x)` and `y ≠ x`.
So a unique solution must be divisible by `2² · 3² · 7² · 43²`.

* `H1`: the case `43² ∤ x` (settled by the argument above);
* `H2`: the case `43² ∣ x`, the remaining core.
-/

namespace OMA.R_oeis_a085758_R1_H2_R1

/-- A multiple of `1764` not divisible by `43 ^ 2` is not the only solution. -/
def H1 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x → ¬ 43 ^ 2 ∣ x →
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

/-- A multiple of `1764 * 43 ^ 2` is not the only solution. -/
def H2 : Prop := ∀ m x : ℕ, 0 < x → Nat.totient x = 2 * m → 1764 ∣ x → 43 ^ 2 ∣ x →
    ∃ y : ℕ, 0 < y ∧ Nat.totient y = 2 * m ∧ y ≠ x

theorem main : H1 → H2 → OMA.R_oeis_a085758_R1.H2 := by
  intro h1 h2 m x hx hφ hd
  by_cases h : 43 ^ 2 ∣ x
  · exact h2 m x hx hφ hd h
  · exact h1 m x hx hφ hd h

end OMA.R_oeis_a085758_R1_H2_R1


