import Mathlib

/-!
# Finding (and saturating) a sharp Babenko-Beckner inequality for finite fields

Source: https://mathoverflow.net/questions/385528
Credit: @xor2k

The setting of the question (ines, MathOverflow 385528), quoted from the post (TeX as written):
  Let $q$ be a power of a prime $p$ and let $\Bbb{F}_q$ be the finite field with $q$ elements.
  Choose a non-square $\delta \in \Bbb{F}_q$ and form the quadratic extension
  $\Bbb{F}_q\big( \sqrt{\delta} \big)$. We view elements of $\Bbb{F}_q\big( \sqrt{\delta} \big)$
  as linear combinations of the form $z = x + \sqrt{\delta} y$ with $x, y \in \Bbb{F}_q$ subject
  to the usual rules of addition and multiplication. Conjugation and norm are expressed,
  respectively, as $\bar{z} := z^q = x - \sqrt{\delta} y$ and
  $\mathrm{N}(z) := z\bar{z} = x^2 - \delta y^2$. Furthermore define
  $\mathrm{Tr}(z) := z + \bar{z}$. Choose any non-trivial additive character
  $\psi: \Bbb{F}_q \longrightarrow \Bbb{C}^*$ and define the
  $\Bbb{F}_q\big( \sqrt{\delta} \big)$-Fourier transform $\widehat{f}$ of a complex-valued
  function $f: \Bbb{F}_q\big( \sqrt{\delta} \big) \longrightarrow \Bbb{C}$ by
  $\widehat{f}(z) := {1 \over q} \sum_{w \in \Bbb{F}_q( \sqrt{\delta} )} f(w)
  \psi \Big(-\mathrm{Tr}(zw) \Big)$
  If we endow the function space with the hermitian inner product
  $\langle f , g \rangle := \sum_{w} f(w) \overline{g(w)}$ then Plancherel holds [...]
  for any pair of real numbers $s,t$ with ${1 \over s} + {1 \over t} = 1$ and $1 < s \leq 2$.
  [...]
  Note that $\| \mathrm{G}_x \|_s = \| \mathrm{H}_v \|_s = q^{2 \over s}$.
The posing sentence:
  Question 2: Is the inequality
  $(\dagger \dagger) \quad \| \widehat{f} \|_t \leq q^{{2 \over t} - {2 \over s}} \, \| f \|_s$
  valid within the range $1 < s <2$?

What is stated: the positive claim asked in Question 2, that for every such q, delta, psi, every
pair s, t with 1/s + 1/t = 1 and 1 < s < 2, and every f, the inequality (dagger dagger) holds.
(The answer is no; the companion file is a disproof.) Not stated: Question 1 and the follow-up
questions on sharpness and on the saturating functions.

Reading choices:
* The field F_q is any finite field `K` (q = card K) of characteristic not 2 (the post needs a
  non-square delta, which exists only for odd q); delta is any non-square of K, and psi is any
  additive character `AddChar K ℂ` different from the trivial one.
* F_q(sqrt delta) is modelled as `K × K`, the pair `(x, y)` standing for `x + sqrt(delta) y`,
  with the multiplication of the post: `(x, y) (x', y') = (x x' + delta y y', x y' + y x')`.
  Conjugation is `(x, y) ↦ (x, -y)`, so Tr(z) = z + conj z = 2 x, an element of K.
* The Fourier transform is exactly the post's: `fhat z = (1/q) * sum_w f w * psi (-Tr (z w))`.
* The norms are with respect to counting measure, `‖f‖_s = (sum_w |f w|^s)^(1/s)`, as fixed by
  the post's inner product (Plancherel with counting measure) and its remark
  ‖G_x‖_s = q^(2/s) for the unimodular function G_x on the q^2 points.
* The inequality is claimed for all functions f : F_q(sqrt delta) → ℂ (the post asks whether
  the inequality is valid, and then which functions saturate it). Powers are real powers.

Numeric check (exact arithmetic, q = 3, delta = 2, psi(a) = exp(2 pi i a / 3)): for f the
indicator of 0 the transform is constant 1/3, so with s = 3/2, t = 3 one gets
‖fhat‖_3^3 = 9 / 27 = 1/3 while (q^(2/t - 2/s) ‖f‖_s)^3 = 3^(-2) = 1/9; same pattern for
q = 5, 7. The Gaussians G_x of the post attain the ratio q^(2/t - 2/s) exactly.

Disclosure: the source dump (ending April 2024) contains no answers to this question; no answer
was accepted there, and later answers were not available.
-/

namespace OMA.S_mo_385528

/-- Multiplication in F_q(sqrt delta), elements written as pairs `(x, y)` for `x + sqrt(delta) y`. -/
def mul {K : Type} [Field K] (δ : K) (z w : K × K) : K × K :=
  (z.1 * w.1 + δ * z.2 * w.2, z.1 * w.2 + z.2 * w.1)

/-- The trace `Tr(z) = z + conj z = 2 x` of `z = x + sqrt(delta) y`, as an element of K. -/
def tr {K : Type} [Field K] (z : K × K) : K := 2 * z.1

/-- The Fourier transform of the post: `fhat z = (1/q) * sum_w f w * psi (-Tr (z w))`. -/
noncomputable def fourier {K : Type} [Field K] [Fintype K] (δ : K) (ψ : AddChar K ℂ)
    (f : K × K → ℂ) (z : K × K) : ℂ :=
  (1 / (Fintype.card K : ℂ)) * ∑ w : K × K, f w * ψ (-tr (mul δ z w))

/-- The L^s norm with respect to counting measure. -/
noncomputable def lpNorm {K : Type} [Fintype K] (s : ℝ) (f : K × K → ℂ) : ℝ :=
  (∑ w : K × K, ‖f w‖ ^ s) ^ (1 / s)

/-- Question 2: the inequality (dagger dagger) holds for all q, delta, psi, all 1 < s < 2 with
dual exponent t, and all f. -/
theorem main :
    ∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 →
      ∀ δ : K, ¬ IsSquare δ → ∀ ψ : AddChar K ℂ, ψ ≠ 1 →
        ∀ s t : ℝ, 1 < s → s < 2 → 1 / s + 1 / t = 1 →
          ∀ f : K × K → ℂ,
            lpNorm t (fourier δ ψ f) ≤
              (Fintype.card K : ℝ) ^ (2 / t - 2 / s) * lpNorm s f := by
  sorry

end OMA.S_mo_385528
