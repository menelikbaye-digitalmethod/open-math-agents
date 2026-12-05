import Mathlib

/-!
# OEIS A226729: continued fraction 1/(1-q/(1-q/(1-q^3/(1-q^3/(1-q^5/...)))))

Source: https://oeis.org/A226729
Credit: Sudharsan Rajendiran

A226729 has g.f. `1/W(0)` with `W(k) = 1 - x^(2k+1) / (1 - x^(2k+1) / W(k+1))` (continued
fraction; equivalently `1/G(0)` with `G(k) = 1 - q^(k+1)/(1 - q^(k+1)/G(k+2))`). Conjecture (John
Tyler Rascoe, Nov 04 2023):
`a(n) = Sum_{i=0..floor((n - sqrt(2n-1))/2)} A129183(n - 2i, n - i)`, where A129183(m, k) is the
number of Dyck paths of semilength `m` whose sum of peak heights is `k`. We state this for all
`n ≥ 0` (at `n = 0`, `sqrt(-1)` is read as `0`, as `Real.sqrt` does, and both sides are 1).

Conventions: the continued fraction converges `x`-adically; truncating it at depth `d`
(replacing `W(d)` by `1`) changes only coefficients of order greater than `2d - 1`, so
`a(n)` is the coefficient of `x^n` of the depth-`(n+1)` truncation, over `ℚ`. A Dyck path of
semilength `m` is `w : Fin (2m) → Bool` (`true` = up step) whose heights stay `≥ 0` and end at
`0`; a peak is an up step followed by a down step, and its height is the height between them.
-/

namespace OMA.S_oeis_a226729

open PowerSeries

/-- `Wd d k`: the continued fraction `W(k)` truncated after `d` levels (`W(k + d)` replaced by 1). -/
noncomputable def Wd : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | d + 1, k => 1 - X ^ (2 * k + 1) * (1 - X ^ (2 * k + 1) * (Wd d (k + 1))⁻¹)⁻¹

/-- A226729(n). -/
noncomputable def a (n : ℕ) : ℚ := coeff n ((Wd (n + 1) 0)⁻¹)

/-- The `i`-th step of `w` as `+1` (up) or `-1` (down), and `0` past the end. -/
def step {m : ℕ} (w : Fin m → Bool) (i : ℕ) : ℤ :=
  if h : i < m then (if w ⟨i, h⟩ then 1 else -1) else 0

/-- The height after the first `i` steps. -/
def ht {m : ℕ} (w : Fin m → Bool) (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, step w j

/-- `w` is a Dyck path: heights never negative and final height 0. -/
def IsDyck {m : ℕ} (w : Fin m → Bool) : Prop :=
  (∀ i ∈ Finset.range (m + 1), 0 ≤ ht w i) ∧ ht w m = 0

/-- The sum of the heights of the peaks of `w`. -/
def peakSum {m : ℕ} (w : Fin m → Bool) : ℤ :=
  ∑ j ∈ Finset.range m, if step w j = 1 ∧ step w (j + 1) = -1 then ht w (j + 1) else 0

open Classical in
/-- A129183(m, k): Dyck paths of semilength `m` with peak height sum `k`. -/
noncomputable def T (m k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin (2 * m) → Bool => IsDyck w ∧ peakSum w = k).card

theorem main :
    ∀ n : ℕ, a n = ∑ i ∈ Finset.range ((⌊((n : ℝ) - Real.sqrt (2 * n - 1)) / 2⌋).toNat + 1),
      (T (n - 2 * i) (n - i) : ℚ) := by
  sorry

end OMA.S_oeis_a226729
