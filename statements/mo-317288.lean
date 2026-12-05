import Mathlib

/-!
# A conjectural formula for the "minimal degree function" `k ↦ dmin(k)` attached to a recursion `f ↦ A(f)` in characteristic 3

Source: https://mathoverflow.net/questions/317288
Credit: @lightsmite

Question (Paul Monsky, MathOverflow 317288, December 2018). `A : t(ℤ/3)[t³] → t(ℤ/3)[t³]` is the
`ℤ/3`-linear map with `A(t) = 0`, `A(t⁴) = t`, `A(t⁷) = t⁴` and
`A(t⁹ f) = 2t⁹ A(f) + t³ A(t³ f)`. Let `N'` be the positive integers that are `1 mod 3`. For `k ∈ N'`,
`dmin(k)` is the smallest degree of `A(f)`, `f` running over the elements of `t(ℤ/3)[t³]` of exact
degree `k` (so `dmin(k) ∈ N' ∪ {-∞}`). The question: do the following hold?
  `dmin(81n+1) = 9 dmin(9n+1) - 11`,
  `dmin(81n+10) = 9 dmin(9n+1) + 7`,
  `dmin(81n+28) = 9 dmin(9n+1) + 16`.
(Tim Hickey's program verified them for `n` up to 100.) `main` states the affirmative answer.

Formalization notes:
* `t(ℤ/3)[t³]` is the set of polynomials over `ZMod 3` all of whose exponents are `1 mod 3`
  (`InDomain`). `Abasis j = A(t^(3j+1))` is given by the defining recursion on the basis
  (`A(t^(3j+10)) = 2t⁹ A(t^(3j+1)) + t³ A(t^(3j+4))`, i.e. the recursion with `f = t^(3j+1)`), and `A`
  is its `ZMod 3`-linear extension `A(f) = ∑ₖ fₖ · A(tᵏ)`. Since both sides of
  `A(t⁹ f) = 2t⁹ A(f) + t³ A(t³ f)` are linear in `f`, this is the map of the source.
* Degrees are taken in `WithBot ℤ`, where `⊥` is the degree `-∞` of the zero polynomial; the maps
  `d ↦ 9d - 11`, `d ↦ 9d + 7`, `d ↦ 9d + 16` act on finite degrees and send `-∞` to `-∞`
  (`WithBot.map`), the only reading under which the formulas make sense when `dmin(9n+1) = -∞`
  (e.g. `n = 0`: `dmin(1) = dmin(10) = dmin(28) = -∞`).
* `degSet k` is the set of degrees of `A(f)` for `f ∈ t(ℤ/3)[t³]` of exact degree `k`, and
  `dmin(k)` is its least element (it always has one: `tᵏ` lies in it for `k ∈ N'`, and degrees are
  well-ordered). The three formulas are stated as `IsLeast` facts, for every `n : ℕ` (`n = 0`
  included; all of `9n+1, 81n+1, 81n+10, 81n+28` lie in `N'`).
* Checked numerically (Gaussian elimination over `𝔽₃`): `dmin(10) = -∞`, `dmin(19) = 7`, the
  source's results `dmin(k) = k-3` (`k ≡ 4, 7 mod 9`), `k-12` (`k ≡ 19 mod 27`), `k-21`
  (`k ≡ 37, 64 mod 81`), `k-30` (`k ≡ 55 mod 81`) for all `k < 4500`, and the three formulas
  for `0 ≤ n ≤ 55`.
-/

namespace OMA.S_mo_317288

open Polynomial

/-- `Abasis j = A(t^(3j+1))`: `A(t) = 0`, `A(t⁴) = t`, `A(t⁷) = t⁴`,
`A(t^(3j+10)) = 2t⁹ A(t^(3j+1)) + t³ A(t^(3j+4))`. -/
noncomputable def Abasis : ℕ → (ZMod 3)[X]
  | 0 => 0
  | 1 => X
  | 2 => X ^ 4
  | j + 3 => 2 * X ^ 9 * Abasis j + X ^ 3 * Abasis (j + 1)

/-- `f` lies in `t(ℤ/3)[t³]`: every exponent of `f` is `1 mod 3`. -/
def InDomain (f : (ZMod 3)[X]) : Prop :=
  ∀ k ∈ f.support, k % 3 = 1

/-- The `ZMod 3`-linear map `A`, `A(f) = ∑ₖ fₖ · A(tᵏ)` (for `k ≡ 1 mod 3`, `k / 3 = j` with
`k = 3j + 1`). -/
noncomputable def A (f : (ZMod 3)[X]) : (ZMod 3)[X] :=
  f.sum fun k c => c • Abasis (k / 3)

/-- Degrees (in `WithBot ℤ`, `⊥ = -∞`) of `A(f)` for `f ∈ t(ℤ/3)[t³]` of exact degree `k`;
`dmin(k)` is the least element of this set. -/
def degSet (k : ℕ) : Set (WithBot ℤ) :=
  {e | ∃ f : (ZMod 3)[X], InDomain f ∧ f.degree = (k : WithBot ℕ) ∧
    e = (A f).degree.map fun d : ℕ => (d : ℤ)}

theorem main : ∀ (n : ℕ) (d : WithBot ℤ), IsLeast (degSet (9 * n + 1)) d →
    IsLeast (degSet (81 * n + 1)) (d.map fun x => 9 * x - 11) ∧
    IsLeast (degSet (81 * n + 10)) (d.map fun x => 9 * x + 7) ∧
    IsLeast (degSet (81 * n + 28)) (d.map fun x => 9 * x + 16) := by
  sorry

end OMA.S_mo_317288
