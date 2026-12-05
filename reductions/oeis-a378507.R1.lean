import OMAStatements.S_oeis_a378507
import Mathlib

/-!
# Reduction oeis-a378507.R1: Carmichael's classical divisibility conditions for `φ ∘ φ`

The statement says that no `k` has exactly one solution `x ≥ 1` of `φ(φ(x)) = k`. If the solution
set were `{x}`, a `y ≥ 1` with `y ≠ x` and `φ(φ(y)) = φ(φ(x))` would be a second solution; in
particular a totient partner of `x` (`φ(y) = φ(x)`) is one, so Carmichael's totient conjecture
implies the statement. The cuts follow the classical lemma of Carmichael (Note on Euler's
φ-function, Bull. Amer. Math. Soc. 28 (1922)) and Klee: a counterexample to Carmichael's conjecture
is divisible by `2^2`, `3^2`, `7^2` and `43^2`. They are the same cuts as in the reduction
`CarmichaelTotient.charmichaelTotient.R1` of this repository (credit @marcusbuffett).

* `H1`: if `36 ∤ x` there is a totient partner. (Odd `x`: `2x`. `x = 2m` with `m` odd: `m`.
  `4 ∣ x`, `3 ∤ x`: `3x/2`. `4 ∣ x`, `3 ∣ x`, `9 ∤ x`: `2x/3`.)
* `H2`: if `36 ∣ x` and `49 ∤ x` there is a totient partner. (`7 ∤ x`: `7x/6`. `7 ∣ x`: `6x/7`.)
* `H3`: if `36 ∣ x`, `49 ∣ x` and `43^2 ∤ x` there is a totient partner. (`43 ∤ x`: `43x/42`.
  `43 ∣ x`: `42x/43`.)
* `H4`: the case `2^2 * 3^2 * 7^2 * 43^2 ∣ x`, the open core. Only a partner for `φ ∘ φ` is
  asked for, which is weaker than a totient partner.
-/

-- Reduction oeis-a378507.R1 of oeis-a378507
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a378507_R1

/-- A number not divisible by `36` has a totient partner. -/
def H1 : Prop := ∀ x : ℕ, 1 ≤ x → ¬ 36 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- A multiple of `36` not divisible by `49` has a totient partner. -/
def H2 : Prop := ∀ x : ℕ, 36 ∣ x → ¬ 49 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- A multiple of `36` and `49` not divisible by `43^2` has a totient partner. -/
def H3 : Prop := ∀ x : ℕ, 36 ∣ x → 49 ∣ x → ¬ 1849 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- Positive multiples of `2^2 * 3^2 * 7^2 * 43^2` have a partner for `φ ∘ φ`: the open core. -/
def H4 : Prop := ∀ x : ℕ, 1 ≤ x → 36 ∣ x → 49 ∣ x → 1849 ∣ x →
  ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient (Nat.totient y) = Nat.totient (Nat.totient x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a378507.main := by
  intro h1 h2 h3 h4 k hcard
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard
  have hxmem : x ∈ ({x} : Set ℕ) := Set.mem_singleton x
  rw [← hx, Set.mem_ofPred_eq] at hxmem
  obtain ⟨hxpos, hxk⟩ := hxmem
  have lift : (∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x) →
      ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient (Nat.totient y) = Nat.totient (Nat.totient x) :=
    fun ⟨y, hy1, hyx, hy⟩ => ⟨y, hy1, hyx, congrArg Nat.totient hy⟩
  have partner : ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧
      Nat.totient (Nat.totient y) = Nat.totient (Nat.totient x) := by
    by_cases c36 : 36 ∣ x
    · by_cases c49 : 49 ∣ x
      · by_cases c43 : 1849 ∣ x
        · exact h4 x hxpos c36 c49 c43
        · exact lift (h3 x c36 c49 c43)
      · exact lift (h2 x c36 c49)
    · exact lift (h1 x hxpos c36)
  obtain ⟨y, hy1, hyx, hy⟩ := partner
  have hymem : y ∈ {x : ℕ | 0 < x ∧ Nat.totient (Nat.totient x) = k} := ⟨hy1, hy.trans hxk⟩
  rw [hx] at hymem
  exact hyx (Set.mem_singleton_iff.mp hymem)

end OMA.R_oeis_a378507_R1
