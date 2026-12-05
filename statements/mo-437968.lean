import Mathlib

/-!
# MathOverflow 437968: Weak Siegel–Walfisz property

Source: https://mathoverflow.net/questions/437968
Credit: @YevhenDiachenko0

For an arithmetic function `f : ℕ → ℂ` the question calls Siegel-Walfisz property (with range `Q`)
the existence of a function `g(a, q)` such that for every `q ≤ Q(x)` and `a` coprime to `q`
`∑_{n ≤ x, n ≡ a mod q} f(n) = g(a, q) * (∑_{n ≤ x, gcd(n, q) = 1} f(n)) * (1 + o_{x → ∞}(1))`,
and asks whether there exists `f` for which `Q(x)` cannot be taken as large as a power of `log x`
(but only something like `log log x`, or even smaller).

Formalized part: the existence of `f` for which the property fails with `Q(x) = (log x)^C` for every
`C > 0` (this is what the answer on the page settles: the property can fail already for a bounded
modulus, so that only a bounded `Q` is admissible; the property for `q ≤ 2` is trivially true for
every `f`). No `f` whose exact threshold is of size `log log x` is claimed.

Conventions: sums run over positive integers `n ≤ x` (`x` real, `1 ≤ n ≤ ⌊x⌋`); `(log x)^C` is the
real power `Real.rpow`. `A = B * (1 + o(1))` is rendered as `‖A - B‖ ≤ ε(x) * ‖B‖` for all large `x`
with some `ε(x) → 0`; the `o(1)` is taken in the weakest sense (it may depend on `a` and `q`, and
the relation is only required along those `x` with `q ≤ Q(x)`), which makes the asserted failure of
the property the strongest possible: it implies the failure of the version uniform in `q ≤ Q(x)`.
-/

namespace OMA.S_mo_437968

open Filter Topology

/-- `S f x a q` is the sum of `f n` over the positive integers `n ≤ x` with `n ≡ a (mod q)`. -/
noncomputable def S (f : ℕ → ℂ) (x : ℝ) (a q : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n ≡ a [MOD q]), f n

/-- `T f x q` is the sum of `f n` over the positive integers `n ≤ x` with `gcd(n, q) = 1`. -/
noncomputable def T (f : ℕ → ℂ) (x : ℝ) (q : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.Coprime n q), f n

/-- The Siegel-Walfisz property of the question for `f` with range `Q`: there is `g` such that for
every modulus `q ≥ 1` and every `a` coprime to `q`,
`S f x a q = g a q * T f x q * (1 + o(1))` as `x → ∞`, along those `x` with `q ≤ Q x`.
The `o(1)` is the function `ε` (with `ε x → 0`), and it is allowed to depend on `a` and `q`. -/
def SW (f : ℕ → ℂ) (Q : ℝ → ℝ) : Prop :=
  ∃ g : ℕ → ℕ → ℂ, ∀ q : ℕ, 1 ≤ q → ∀ a : ℕ, Nat.Coprime a q →
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, (q : ℝ) ≤ Q x →
        ‖S f x a q - g a q * T f x q‖ ≤ ε x * ‖g a q * T f x q‖

theorem main : ∃ f : ℕ → ℂ, ∀ C : ℝ, 0 < C → ¬ SW f (fun x => (Real.log x) ^ C) := by
  sorry

end OMA.S_mo_437968
