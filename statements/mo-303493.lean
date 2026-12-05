import Mathlib

/-!
# Dirichlet series as rational zeta expressions

Source: https://mathoverflow.net/questions/303493
Answer: https://mathoverflow.net/a/495503
Problem on MathOverflow (CC BY-SA 4.0).

Write `D(f, s) = ∑_{n ≥ 1} f(n) / n^s`. The question asks:

* **Question 1.** For which (multiplicative) `f` is
  `D(f, s) = ∏_i ζ(s - a_i) / ∏_j ζ(s - b_j)`?
* **Question 2.** Conversely, does every such rational expression in shifted zeta functions
  come from a multiplicative arithmetic function?

The answer (MO 495503) describes these functions as the group generated under Dirichlet
convolution by the power functions `n ↦ n^a` (whose Dirichlet series is `ζ(s - a)`), and
remarks that it appears to be the free abelian group on those generators.

For `a ∈ ℂ` let `pow a` be the arithmetic function `n ↦ n^a` (with value `0` at `0`), and
`powInv a = μ · pow a` its pointwise product with the Möbius function. For finite multisets
`A`, `B` of complex numbers let
`f A B = (∏_{a ∈ A} pow a) * (∏_{b ∈ B} powInv b)` (Dirichlet convolution).

We state:

1. (Question 2) `f A B` is multiplicative, and for every `s` with `Re s > 1 + Re c` for all
   `c ∈ A + B`, its Dirichlet series converges absolutely and equals
   `∏_{a ∈ A} ζ(s - a) / ∏_{b ∈ B} ζ(s - b)`.
2. (Question 1) For a multiplicative `g` the following are equivalent:
   (i) `g = f A B`;
   (ii) for every prime `p`, the Bell series `∑_k g(p^k) X^k ∈ ℂ⟦X⟧` satisfies
        `(∑_k g(p^k) X^k) · ∏_{a ∈ A} (1 - p^a X) = ∏_{b ∈ B} (1 - p^b X)`;
   (iii) for all `s` with large enough real part, the Dirichlet series of `g` converges
        absolutely and equals `∏_{a ∈ A} ζ(s - a) / ∏_{b ∈ B} ζ(s - b)`.
3. (Freeness, conjectured in MO 495503) If `A, B` are disjoint and `A', B'` are disjoint, then
   `f A B = f A' B'` if and only if `A = A'` and `B = B'`.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace OMA.S_mo_303493

/-- The completely multiplicative function `n ↦ n^a` (value `0` at `n = 0`). -/
noncomputable def pow (a : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (n : ℂ) ^ a, by simp⟩

/-- The function `n ↦ μ(n) n^a`, the Dirichlet inverse of `pow a`. -/
noncomputable def powInv (a : ℂ) : ArithmeticFunction ℂ :=
  pmul (μ : ArithmeticFunction ℂ) (pow a)

/-- `f A B = (∏_{a ∈ A} pow a) * (∏_{b ∈ B} powInv b)` under Dirichlet convolution. -/
noncomputable def f (A B : Multiset ℂ) : ArithmeticFunction ℂ :=
  (A.map pow).prod * (B.map powInv).prod

/-- The rational zeta expression `∏_{a ∈ A} ζ(s - a) / ∏_{b ∈ B} ζ(s - b)`. -/
noncomputable def zetaRatio (A B : Multiset ℂ) (s : ℂ) : ℂ :=
  (A.map fun a => riemannZeta (s - a)).prod / (B.map fun b => riemannZeta (s - b)).prod

/-- The Bell series `∑_k g(p^k) X^k` of `g` at `p`. -/
noncomputable def bell (g : ArithmeticFunction ℂ) (p : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => g (p ^ k)

/-- The polynomial `∏_{c ∈ C} (1 - p^c X)`, viewed in `ℂ⟦X⟧`. -/
noncomputable def eulerFactor (C : Multiset ℂ) (p : ℕ) : PowerSeries ℂ :=
  (C.map fun c => 1 - PowerSeries.C ((p : ℂ) ^ c) * PowerSeries.X).prod

theorem main :
    -- Question 2: existence, multiplicativity, and the Dirichlet series identity.
    (∀ A B : Multiset ℂ, (f A B).IsMultiplicative ∧
      ∀ s : ℂ, (∀ c ∈ A + B, c.re + 1 < s.re) →
        LSeriesSummable (fun n => f A B n) s ∧ LSeries (fun n => f A B n) s = zetaRatio A B s) ∧
    -- Question 1: characterization of the multiplicative functions with such a Dirichlet series.
    (∀ (g : ArithmeticFunction ℂ), g.IsMultiplicative → ∀ A B : Multiset ℂ,
      List.TFAE
        [ g = f A B,
          ∀ p : ℕ, p.Prime → bell g p * eulerFactor A p = eulerFactor B p,
          ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re →
            LSeriesSummable (fun n => g n) s ∧ LSeries (fun n => g n) s = zetaRatio A B s ]) ∧
    -- Freeness: reduced representations are unique.
    (∀ A B A' B' : Multiset ℂ, Disjoint A B → Disjoint A' B' →
      (f A B = f A' B' ↔ A = A' ∧ B = B')) := by
  sorry

end OMA.S_mo_303493
