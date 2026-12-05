import Mathlib

/-!
# The root τ⁻(x,y) = cos S_c(x,y) and the identity Q(cos S_c) = −2|x−y||x+y| D / (…)

Source: https://arxiv.org/abs/2006.11762 (Eunhee Jeong, Sanghyuk Lee, Jaehyeon Ryu, Hermite
spectral projection operator, Section 3.3: definitions (rxy), (roots), (sc-), the proof of
Lemma 3.11 and Lemma 3.12, eq. (qcos))

Definitions of the source, for x, y ∈ ℝ^d:
> D(x,y) := 1 + ⟨x,y⟩² − |x|² − |y|²,   Q = Q(x,y,τ) := (τ − ⟨x,y⟩)² − D(x,y),
> R := R(x,y,τ) := τ² − ⟨x,y⟩^{−1}(|x|² + |y|²)τ + 1.
> The polynomial R has two distinct roots τ^±(x,y) as long as x − y ≠ 0 and x + y ≠ 0:
> τ^±(x,y) = (|x|² + |y|² ± |x+y||x−y|)/(2⟨x,y⟩) = 2⟨x,y⟩/(|x|² + |y|² ∓ |x−y||x+y|).
> We define S_c on B₂ × B₂ ∖ ({x = y} ∪ {x = −y}) by setting cos S_c(x,y) := τ⁻(x,y).

From the proof of Lemma 3.11:
> From (roots) it is easy to see that τ⁻(x,y) ∈ (−1,1) […] if |⟨x,y⟩| is small, we can write
> τ⁻(x,y) = 2⟨x,y⟩/(|x|² + |y|² + |x−y||x+y|) […] it is enough to note
> 1 ± τ⁻ = 2|x ± y|/(|x+y| + |x−y|), which follows from a simple manipulation.

> Lemma 3.12. The following identity holds:
> Q(cos S_c(x,y)) = −(2|x−y||x+y|/(|x−y||x+y| + |x|² + |y|² − 2⟨x,y⟩²)) D(x,y).

What is stated: for every d and all x, y ∈ ℝ^d with x ≠ y and x ≠ −y, with τ⁻ defined by the
second formula of (roots) (the one the source uses when ⟨x,y⟩ may vanish): (1) if ⟨x,y⟩ ≠ 0, τ⁻
equals the first formula of (roots) and is a root of R(x,y,·); (2) τ⁻ ∈ (−1,1); (3) the two
identities 1 − τ⁻ = 2|x−y|/(|x+y| + |x−y|) and 1 + τ⁻ = 2|x+y|/(|x+y| + |x−y|); (4) Lemma 3.12
in two forms: with its denominator cleared (valid for all such x, y), and literally, whenever its
denominator is nonzero. (The denominator can vanish, e.g. x = (1,0), y = (1+ε,0): one checks that
this forces D(x,y) = 0, so the source's right-hand side is then 0/0; Lean's convention a/0 = 0
would make the literal identity false there, hence the cleared form.) The source restricts to
x, y in the ball B₂ of radius 2; the identities are stated here without that restriction.

Conventions: ℝ^d is `EuclideanSpace ℝ (Fin d)`, ⟨x,y⟩ is `inner ℝ x y`, |x| is `‖x‖`.
-/

namespace OMA.S_arxiv_2006_11762

/-- τ⁻(x,y) = 2⟨x,y⟩/(|x|² + |y|² + |x−y||x+y|), i.e. cos S_c(x,y). -/
noncomputable def tauMinus {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * inner ℝ x y / (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖x - y‖ * ‖x + y‖)

/-- D(x,y) = 1 + ⟨x,y⟩² − |x|² − |y|². -/
noncomputable def calD {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + inner ℝ x y ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2

/-- Q(x,y,τ) = (τ − ⟨x,y⟩)² − D(x,y). -/
noncomputable def calQ {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  (τ - inner ℝ x y) ^ 2 - calD x y

/-- R(x,y,τ) = τ² − ⟨x,y⟩^{−1}(|x|² + |y|²)τ + 1. -/
noncomputable def calR {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  τ ^ 2 - (inner ℝ x y)⁻¹ * (‖x‖ ^ 2 + ‖y‖ ^ 2) * τ + 1

theorem main :
    ∀ (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)), x ≠ y → x ≠ -y →
      (inner ℝ x y ≠ 0 →
        tauMinus x y = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x + y‖ * ‖x - y‖) / (2 * inner ℝ x y) ∧
        calR x y (tauMinus x y) = 0) ∧
      (-1 < tauMinus x y ∧ tauMinus x y < 1) ∧
      1 - tauMinus x y = 2 * ‖x - y‖ / (‖x + y‖ + ‖x - y‖) ∧
      1 + tauMinus x y = 2 * ‖x + y‖ / (‖x + y‖ + ‖x - y‖) ∧
      calQ x y (tauMinus x y) * (‖x - y‖ * ‖x + y‖ + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y ^ 2) =
        -(2 * ‖x - y‖ * ‖x + y‖) * calD x y ∧
      (‖x - y‖ * ‖x + y‖ + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y ^ 2 ≠ 0 →
        calQ x y (tauMinus x y) = -(2 * ‖x - y‖ * ‖x + y‖) /
          (‖x - y‖ * ‖x + y‖ + ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * inner ℝ x y ^ 2) * calD x y) := by
  sorry

end OMA.S_arxiv_2006_11762
