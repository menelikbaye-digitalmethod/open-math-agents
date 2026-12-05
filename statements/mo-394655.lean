import Mathlib

/-!
# MathOverflow 394655: Fundamental Units in $\mathbb{Z}[\sqrt{d}]$ with $d \equiv 1 \mod 4$

Source: https://mathoverflow.net/questions/394655
Credit: @YevhenDiachenko0

For `d ≡ 1 (mod 4)` the post writes `ℤ[√d] = ℤ[α]` with `α = ⌊√d⌋ + √d`, whose continued fraction
`α = [a_0; a_1, ...]` is purely periodic with period `t`, and lets `p_i / q_i` be the `i`-th
convergent of `α`. It asks: is `p_{t-1} - q_{t-1} α` a fundamental unit of `ℤ[√d]`?

Conventions: `d > 1` is squarefree with `d % 4 = 1` (the post works in the order `ℤ[√d]` of the
field `ℚ(√d)`). The continued fraction is the regular one: `cq d n` are the complete quotients
(`cq d 0 = α`, `cq d (n + 1) = 1 / (cq d n - ⌊cq d n⌋)`) and `pq d n = ⌊cq d n⌋` the partial
quotients `a_n`. The period `t` is the least `t > 0` with `a_{n + t} = a_n` for all `n` (for a
multiple of the least period the element is a proper power). Convergents: `p_0 = a_0`, `q_0 = 1`,
`p_1 = a_1 a_0 + 1`, `q_1 = a_1`, `p_{n+2} = a_{n+2} p_{n+1} + p_n` and likewise for `q` (`num`,
`den`). In `ℤ√d` (pairs `re + im √d`) the element `p_{t-1} - q_{t-1} α` is
`⟨p_{t-1} - q_{t-1} ⌊√d⌋, -q_{t-1}⟩`. A fundamental unit is a unit `u` such that every unit is
`u ^ k` or `-u ^ k` for some integer `k`.
-/

namespace OMA.S_mo_394655

/-- Complete quotients of `α = ⌊√d⌋ + √d`: `cq d 0 = α` and
`cq d (n + 1) = 1 / (cq d n - ⌊cq d n⌋)`. -/
noncomputable def cq (d : ℕ) : ℕ → ℝ
  | 0 => ⌊Real.sqrt d⌋ + Real.sqrt d
  | n + 1 => (Int.fract (cq d n))⁻¹

/-- Partial quotients `a_n = ⌊α_n⌋` of the continued fraction of `α`. -/
noncomputable def pq (d : ℕ) (n : ℕ) : ℤ := ⌊cq d n⌋

/-- Numerators `p_n` of the convergents of the continued fraction `[a 0; a 1, a 2, ...]`. -/
def num (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0
  | 1 => a 1 * a 0 + 1
  | n + 2 => a (n + 2) * num a (n + 1) + num a n

/-- Denominators `q_n` of the convergents of the continued fraction `[a 0; a 1, a 2, ...]`. -/
def den (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => a 1
  | n + 2 => a (n + 2) * den a (n + 1) + den a n

theorem main : ∀ (d t : ℕ), 1 < d → Squarefree d → d % 4 = 1 →
    IsLeast {s : ℕ | 0 < s ∧ ∀ n, pq d (n + s) = pq d n} t →
    ∃ u : (ℤ√(d : ℤ))ˣ,
      (u : ℤ√(d : ℤ)) = ⟨num (pq d) (t - 1) - den (pq d) (t - 1) * ⌊Real.sqrt d⌋,
        -den (pq d) (t - 1)⟩ ∧
      ∀ v : (ℤ√(d : ℤ))ˣ, ∃ k : ℤ, v = u ^ k ∨ v = -u ^ k := by
  sorry

end OMA.S_mo_394655
