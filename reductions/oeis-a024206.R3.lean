import OMAStatements.S_oeis_a024206

-- Reduction oeis-a024206.R3 of A024206: Expansion of x^2*(1+x-x^2)/((1-x^2)*(1-x)^2).
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A024206: the finite part `p ≤ 17` versus the open residual `p > 17`

The conjecture: `a n + 1 = p#` (a prime `p`) forces `q = n + 1` prime. This file splits it at
`p = 17`, the largest prime appearing in the five known solutions `(p,q) = (2,3), (3,5), (5,11),
(7,29), (17,1429)`.

* `H1` (proved here as `finite_check`): the claim for `p ≤ 17`. Since `p# ≤ 17# = 510510`, the
  assumption forces `q² = 4·p# + 1`, and a case check over the seven primes `p ≤ 17` gives
  `q = 3, 5, 11, 29, 1429` (all prime); for `p = 11, 13` no `q` exists, witnessed by the
  quadratic non-residues `9241 ≡ 11 (mod 13)` and `120121 ≡ 3 (mod 19)`.
* `H2` (open): the same claim for `p > 17`; equivalently, there are no further solutions at all
  (`m(m+1) = p#` with `m = (q-1)/2`), a Brocard-type open question.

The elementary step `⌊q²/4⌋ = p# ↔ q² = 4·p# + 1` for odd `q` is reproved below (`disc`).
-/

namespace OMA.R_oeis_a024206_R3

open OMA.S_oeis_a024206

/-- The finite, fully decidable part: `p` among the five known solutions' primes. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≤ 17 → a n + 1 = primorial p → (n + 1).Prime

/-- The open residual: no other solutions. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → 17 < p → a n + 1 = primorial p → (n + 1).Prime

section

/-- If `a n + 1 = p#` then `(n+1)² = 4·p# + 1` (an even `n+1` would give a square dividing `p#`). -/
private theorem disc {n p : ℕ} (hp : p.Prime) (h : a n + 1 = primorial p) :
    (n+1)^2 = 4 * primorial p + 1 := by
  have h2 : 2 ≤ primorial p := hp.two_le.trans le_primorial_self
  change _/4 - 1 + 1 = _ at h
  rcases Nat.even_or_odd (n+1) with ⟨s, hs⟩ | ⟨s, hs⟩
  · have e : (n+1)^2 = 4*(s*s) := by rw [hs]; ring
    have hs2 : s*s = primorial p := by omega
    have := Nat.isUnit_iff.1 (squarefree_primorial p s (dvd_of_eq hs2))
    subst this
    omega
  · have e : (n+1)^2 = 4*(s*s+s)+1 := by rw [hs]; ring
    omega

/-- `H1` unconditionally: the seven primes `p ≤ 17` are checked one by one. -/
theorem finite_check : H1 := by
  intro n p hn hp hp17 h
  have hsq := disc hp h
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · have h2 : (n+1)^2 = 3^2 := by rw [hsq]; decide
    have hq : n+1 = 3 := Nat.pow_left_injective (by decide : 2 ≠ 0) h2
    rw [hq]; norm_num
  · have h2 : (n+1)^2 = 5^2 := by rw [hsq]; decide
    have hq : n+1 = 5 := Nat.pow_left_injective (by decide : 2 ≠ 0) h2
    rw [hq]; norm_num
  · norm_num at hp
  · have h2 : (n+1)^2 = 11^2 := by rw [hsq]; decide
    have hq : n+1 = 11 := Nat.pow_left_injective (by decide : 2 ≠ 0) h2
    rw [hq]; norm_num
  · norm_num at hp
  · have h2 : (n+1)^2 = 29^2 := by rw [hsq]; decide
    have hq : n+1 = 29 := Nat.pow_left_injective (by decide : 2 ≠ 0) h2
    rw [hq]; norm_num
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exfalso
    have h1 : (n+1)^2 % 13 = 11 := by rw [hsq]; decide
    rw [Nat.pow_mod] at h1
    have hr := Nat.mod_lt (n+1) (by decide : 0 < 13)
    interval_cases (n+1) % 13 <;> norm_num at h1
  · norm_num at hp
  · exfalso
    have h1 : (n+1)^2 % 19 = 3 := by rw [hsq]; decide
    rw [Nat.pow_mod] at h1
    have hr := Nat.mod_lt (n+1) (by decide : 0 < 19)
    interval_cases (n+1) % 19 <;> norm_num at h1
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · have h2 : (n+1)^2 = 1429^2 := by rw [hsq]; decide
    have hq : n+1 = 1429 := Nat.pow_left_injective (by decide : 2 ≠ 0) h2
    rw [hq]; norm_num

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a024206.main := by
  intro h1 h2 n p hn hp h
  by_cases hp17 : p ≤ 17
  · exact h1 n p hn hp hp17 h
  · exact h2 n p hn hp (by omega) h

end OMA.R_oeis_a024206_R3
