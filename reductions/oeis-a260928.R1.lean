import OMAStatements.S_oeis_a260928
import Mathlib

-- Reduction oeis-a260928.R1 of A260928: Number of positive integers k < prime(n)/2 such that k + k' is a square, where k' is the unique integer among 1, ..., prime(n)-1 s
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Sun's `k + k⁻¹` square conjecture: a finite range plus a square sum below `p`

The conjecture says that for every prime `p > 80` some `0 < k < p/2` makes `k + k'` a perfect square.
Here `k'` is the representative in `{1, ..., p-1}` of the inverse of `k` mod `p`.

`main` shows that a stronger statement suffices beyond a finite range. Suppose
`0 < x < s^2 < p` and `x (s^2 - x) ≡ 1 (mod p)`. Put `y = s^2 - x`, `k = min x y` and `k' = max x y`.
Then `2 k ≤ x + y = s^2 < p` and `k' < p`, so `k'` is the representative of `k⁻¹` (`inv_val`), and
`k + k' = s^2`.

* `H1`: the conjecture for the `146` primes `80 < p ≤ 1000`, a finite check. The range contains
  `p = 131, 173, 251`. For these primes every witness has `k + k' > p` (the square wraps past `p`),
  so the form of `H2` fails there.
* `H2`: for every prime `p > 1000`, some square `s^2 < p` splits as `x + (s^2 - x)` with
  `x (s^2 - x) ≡ 1 (mod p)`. When `s^2 < p`, the two roots of `X^2 - s^2 X + 1` mod `p` both lie in
  `[1, s^2)` or both lie in `(s^2, p)`. They exist iff `s^4 - 4` is a square mod `p`.
  Numerically `H2` holds for every prime `1000 < p ≤ 10^7`. A working `s` is always among the
  `39` largest `s` with `s^2 < p`, and heuristically the number of witnesses grows like `√p`.
  No proof is known. `H2` needs some `s < √p` with `(s^4 - 4 | p) = 1` whose roots avoid a short
  interval, but the Weil bound for character sums over `s < √p` is `O(√p log p)`, no smaller than
  the range itself. This is the open core of Sun's conjecture.
-/

namespace OMA.R_oeis_a260928_R1
open OMA.S_oeis_a260928

/-- The conjecture on the checked range `80 < p ≤ 1000` (146 primes). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 80 < p → p ≤ 1000 →
    ∃ k : ℕ, 0 < k ∧ 2 * k < p ∧ IsSquare (k + ((k : ZMod p)⁻¹).val)

/-- Beyond `1000`: some square `s^2 < p` splits as `x + (s^2 - x)` with
`x (s^2 - x) ≡ 1 (mod p)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 1000 < p →
    ∃ s x : ℕ, 0 < x ∧ x < s ^ 2 ∧ s ^ 2 < p ∧ x * (s ^ 2 - x) % p = 1

/-- If `a b ≡ 1 (mod p)` and `b < p`, then `b` is the representative of `a⁻¹` in `ZMod p`. -/
lemma inv_val {p a b : ℕ} (hb : b < p) (h : a * b % p = 1) : ((a : ZMod p)⁻¹).val = b := by
  have hab : (a : ZMod p) * (b : ZMod p) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, h, Nat.cast_one]
  rw [ZMod.inv_eq_of_mul_eq_one p _ _ hab, ZMod.val_cast_of_lt hb]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260928.main := by
  intro h1 h2 p hp hp80
  by_cases hp1000 : p ≤ 1000
  · exact h1 p hp hp80 hp1000
  · obtain ⟨s, x, hx0, hxs, hsp, hmod⟩ := h2 p hp (by omega)
    set y := s ^ 2 - x with hy
    have hxy : x + y = s ^ 2 := by omega
    rcases le_total x y with hle | hle
    · refine ⟨x, hx0, by omega, ?_⟩
      rw [inv_val (by omega) hmod]
      exact ⟨s, by rw [← sq]; omega⟩
    · refine ⟨y, by omega, by omega, ?_⟩
      rw [inv_val (b := x) (by omega) (by rwa [Nat.mul_comm])]
      exact ⟨s, by rw [← sq]; omega⟩

end OMA.R_oeis_a260928_R1
