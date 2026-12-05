import OMAStatements.S_mo_306499

-- Reduction mo-306499.R1 of Is the exponential version of Catalan-Dickson conjecture true?
-- Credit: @StefanSpengler
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The exp-divisor game: one-step formula, two closed regimes, and the remaining core

Every `n > 1` is `a ^ g` in exactly one way with `a` not a perfect power; call `g` the power of
`n`. The proper exp-divisors of `a ^ g` are the divisors of `g` together with the numbers `a ^ e`
for the proper divisors `e` of `g`, so the aliquot product is the product over the union of these
two sets (a number lying in both is counted once). When `g < a` the sets are disjoint and

  `t (a ^ g) = a ^ (σ(g) - g) * ∏ d ∣ g, d`.

The four hypotheses:

* `H1` (one-step formula): `t (a ^ g)` is the product over
  `g.divisors ∪ g.properDivisors.image (a ^ ·)` whenever `a` is not a perfect power. The case
  `g = 0` reads `t 1 = 1` and the case `g = 1` says that a number which is not a perfect power
  goes to `1` in one step.
* `H2` (no stationary power): a map obeying the formula has no orbit that avoids repetition while
  its power is eventually constant. With power `g` fixed and no overlap, consecutive roots obey
  `a' ^ g = (∏ d ∣ g, d) * a ^ (σ(g) - g)`. If `g` does not divide `σ(g) - g`, the valuations of
  the ratios `a' / a` are divisible by arbitrarily high powers of a number `> 1`, so the roots
  repeat; if it does, `∏ d ∣ g, d` would be a perfect `g`-th power, which it never is.
* `H3` (small powers): a map obeying the formula has no orbit that avoids repetition while its
  power is eventually at most `17`. Below `18` only `12` expands (factor `4 / 3`) and only `6` is
  neutral; `12` is always followed by an odd power (factor at most `3 / 5`) and `6` is never
  followed by a multiple of `3`, so the exponents stay bounded.
* `H4` (the core): the same for orbits whose power is not eventually constant and is at least `18`
  infinitely often. This is where the Collatz-like difficulty lives: genuine cycles exist here,
  for instance with powers `(18, 18, 45)`, and nothing known excludes unbounded growth.

`H2`, `H3` and `H4` are stated for an arbitrary map `f` obeying the formula of `H1`. Every
`n > 1` is some `a ^ g` with `a` not a perfect power, and `g = 0` gives `f 1 = 1`, so such an `f`
agrees with `t` on all positive numbers and nothing is strengthened; it only lets each step be
proved from the formula alone. `main` is the case split.
-/

namespace OMA.R_mo_306499_R1

/-- The one-step formula: for `a` not a perfect power, the aliquot product of `a ^ g` is the
product over the divisors of `g` together with the powers `a ^ e`, `e` a proper divisor of `g`. -/
def H1 : Prop :=
  ∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
    OMA.S_mo_306499.t (a ^ g) =
      ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x

/-- No stationary power: if a map obeys the one-step formula and along the orbit of `n` the
power is eventually a constant `g`, then the orbit is eventually periodic. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∃ K g : ℕ, ∀ k : ℕ, K ≤ k →
        ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-- Small powers: if a map obeys the one-step formula and along the orbit of `n` the power is
eventually at most `17`, then the orbit is eventually periodic. -/
def H3 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ∃ a g : ℕ, g ≤ 17 ∧ (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-- The core: if a map obeys the one-step formula, and along the orbit of `n` the power is not
eventually constant and is at least `18` infinitely often, then the orbit is eventually
periodic. -/
def H4 : Prop :=
  ∀ f : ℕ → ℕ,
    (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∀ K g : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n ≠ a ^ g) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g → 18 ≤ g) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_306499.main := by
  intro h1 h2 h3 h4 n hn
  by_cases hc : ∃ K g : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ OMA.S_mo_306499.t^[k] n = a ^ g
  · exact h2 OMA.S_mo_306499.t h1 n hn hc
  by_cases hs : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∃ a g : ℕ, g ≤ 17 ∧ (∀ b j : ℕ, b ^ j = a → j = 1) ∧ OMA.S_mo_306499.t^[k] n = a ^ g
  · exact h3 OMA.S_mo_306499.t h1 n hn hs
  refine h4 OMA.S_mo_306499.t h1 n hn ?_ ?_
  · intro K g
    by_contra hK
    apply hc
    refine ⟨K, g, fun k hk => ?_⟩
    by_contra hk2
    apply hK
    refine ⟨k, hk, fun a ha he => ?_⟩
    exact hk2 ⟨a, ha, he⟩
  · intro K
    by_contra hK
    apply hs
    refine ⟨K, fun k hk => ?_⟩
    by_contra hk2
    apply hK
    refine ⟨k, hk, fun a g ha he => ?_⟩
    by_contra hg
    exact hk2 ⟨a, g, by omega, ha, he⟩

end OMA.R_mo_306499_R1
