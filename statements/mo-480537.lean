import Mathlib

/-!
# A Shiu-type short-interval bound for ∑_{d² ∣ n} d^θ

Source: https://mathoverflow.net/questions/480537
Credit: @MBMMurad

Shiu's theorem gives ∑_{x-y<n≤x} f(n) ≪ (y / log x) exp(∑_{p≤x} f(p)/p) uniformly for x^α < y < x,
for nonnegative f with f(p^l) ≤ A₁^l and f(n) ≪_ε n^ε. The function f(n) = ∑_{d² ∣ n} d^θ, 0 < θ < 1,
fails these conditions, and the bound cannot hold for y ≪ x^{θ/2} (take x = m²). The asker
conjectures: "this is the only obstruction, so a result like (1) should hold for y > x^{θ/2+α} and
any α ∈ (0,1)". We state this conjecture: for 0 < θ < 1 and 0 < α < 1 there is C with the Shiu bound
for all x ≥ 2 and x^{θ/2+α} < y < x. An answer proves a bound of this strength for θ < 1/3 and
y > x^{(1+θ)/4} √(log x) only.

Conventions: n ranges over the integers in (x - y, x]; d over the positive integers with d² ∣ n; the
implied constant depends on θ and α only. Since f(p) = 1, the right side is of order y.
-/

namespace OMA.S_mo_480537

/-- `f θ n = ∑_{d² ∣ n} d^θ`. -/
noncomputable def f (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (d : ℝ) ^ θ

/-- The asker's conjecture: the Shiu bound holds for `x^(θ/2+α) < y < x`. -/
theorem main : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ α : ℝ, 0 < α → α < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ x y : ℝ, 2 ≤ x → x ^ (θ / 2 + α) < y → y < x →
      ∑ n ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, f θ n ≤
        C * (y / Real.log x) *
          Real.exp (∑ p ∈ (Finset.Iic ⌊x⌋₊).filter Nat.Prime, f θ p / p) := by
  sorry

end OMA.S_mo_480537
