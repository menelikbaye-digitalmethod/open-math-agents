import Mathlib

/-!
# Non-emptiness of spectrum in non-Archimedean Banach algebras

Over $\mathbb{C}$, every element of a nonzero unital Banach algebra has nonempty spectrum
(by Liouville's theorem applied to linear functionals of the resolvent). The question asks
whether this extends to non-Archimedean complete valued fields — in particular, the field
$\hat{\mathbb{C}} = \mathbb{C}((t^{\mathbb{R}}))$ of complex Hahn series — or whether there is a
counterexample, and whether boundedness of the resolvent is what fails.

Formalized here (disproof):
1. Over **every** complete ultrametric normed field $K$, there exists a nonzero commutative
   unital complete ultrametric Banach $K$-algebra $A$ and an element $a \in A$ with **empty
   spectrum** ($\sigma_K(a) = \emptyset$). Moreover, the resolvent $R(\lambda) = (\lambda \cdot 1_A - a)^{-1}$
   satisfies $\|R(\lambda)\| = (\max(\|\lambda\|, 1))^{-1} \le 1$ globally, vanishes at infinity,
   is nonzero, and is locally given by a convergent power series around every $\lambda_0 \in K$.
2. The complex Hahn series field $\hat{\mathbb{C}} = \mathrm{HahnSeries}\,\mathbb{R}\,\mathbb{C}$
   equipped with its standard non-Archimedean absolute value $\|f\| = e^{-\operatorname{ord}(f)}$
   (and $\|0\| = 0$) is a complete, nontrivially normed, ultrametric field, and therefore admits
   such a counterexample.

Source: https://mathoverflow.net/questions/412631
-/

namespace OMA.S_mo_412631

open scoped Classical in
/-- The standard non-Archimedean absolute value on the complex Hahn series field
`HahnSeries ℝ ℂ`: `‖0‖ = 0` and `‖f‖ = exp (-f.order)` for `f ≠ 0`. -/
noncomputable def hahnAbs : AbsoluteValue (HahnSeries ℝ ℂ) ℝ where
  toFun f := if f = 0 then 0 else Real.exp (-f.order)
  map_mul' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    have hfg : f * g ≠ 0 := mul_ne_zero hf hg
    simp only [hf, hg, hfg, ↓reduceIte, HahnSeries.order_mul hf hg, neg_add, Real.exp_add]
  nonneg' f := by
    by_cases hf : f = 0
    · simp [hf]
    · simp only [hf, ↓reduceIte]; exact le_of_lt (Real.exp_pos _)
  eq_zero' f := by
    by_cases hf : f = 0
    · simp [hf]
    · simp only [hf, ↓reduceIte, iff_false]; exact ne_of_gt (Real.exp_pos _)
  add_le' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hfg : f + g = 0
    · simp only [hf, hg, hfg, ↓reduceIte]
      linarith [Real.exp_pos (-f.order), Real.exp_pos (-g.order)]
    simp only [hf, hg, hfg, ↓reduceIte]
    have hmin : min f.order g.order ≤ (f + g).order := HahnSeries.min_order_le_order_add hfg
    have hle : Real.exp (-(f + g).order) ≤ max (Real.exp (-f.order)) (Real.exp (-g.order)) := by
      rcases le_total f.order g.order with h | h
      · rw [min_eq_left h] at hmin
        exact le_trans (Real.exp_le_exp.mpr (neg_le_neg hmin)) (le_max_left _ _)
      · rw [min_eq_right h] at hmin
        exact le_trans (Real.exp_le_exp.mpr (neg_le_neg hmin)) (le_max_right _ _)
    exact le_trans hle (max_le (by linarith [Real.exp_pos (-g.order)])
      (by linarith [Real.exp_pos (-f.order)]))

/-- The complex Hahn series field equipped with its standard non-Archimedean norm. -/
abbrev ComplexHahn := WithAbs hahnAbs

/-- A normed field `K` admits a counterexample to non-emptiness of spectra in non-Archimedean
Banach algebras: a nontrivial complete ultrametric commutative normed `K`-algebra `A` and an
element `a ∈ A` with empty spectrum whose resolvent `R` is globally bounded, vanishes at
infinity, is nonzero, and is locally given by a convergent power series everywhere. -/
def HasEmptySpectrumCounterexample (K : Type) [NormedField K] : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (_ : CompleteSpace A) (_ : IsUltrametricDist A)
    (_ : Nontrivial A) (_ : Algebra K A) (_ : NormedAlgebra K A) (a : A) (R : K → A),
    spectrum K a = ∅ ∧
    (∀ x : K, (algebraMap K A x - a) * R x = 1) ∧
    (∀ x : K, ‖R x‖ = (max ‖x‖ 1)⁻¹) ∧
    (∀ x : K, ‖R x‖ ≤ 1) ∧
    Filter.Tendsto (fun x : K => ‖R x‖) (Filter.comap norm Filter.atTop) (nhds 0) ∧
    R 0 ≠ 0 ∧
    (∀ x₀ x : K, ‖x - x₀‖ < max ‖x₀‖ 1 →
      HasSum (fun n : ℕ => ((-1 : K) ^ n * (x - x₀) ^ n) • (R x₀) ^ (n + 1)) (R x))

theorem main :
    (∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K],
      HasEmptySpectrumCounterexample K) ∧
    (CompleteSpace ComplexHahn ∧
      IsUltrametricDist ComplexHahn ∧
      (∃ x : ComplexHahn, 1 < ‖x‖) ∧
      HasEmptySpectrumCounterexample ComplexHahn) := by
  sorry

end OMA.S_mo_412631
