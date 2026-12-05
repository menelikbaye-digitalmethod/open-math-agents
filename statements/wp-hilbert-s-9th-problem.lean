import Mathlib

/-!
# Hilbert's 9th problem

Source: https://en.wikipedia.org/wiki/Hilbert's_ninth_problem
Credit: @jwiedeman

The source: "find the most general reciprocity law for the norm residues of `k`-th order in a
general algebraic number field, where `k` is a power of a prime". Hilbert's own wording (quoted on
that page, Newson's translation): "For any field of numbers the law of reciprocity is to be
proved for the residues of the `l`-th power, when `l` denotes an odd prime, and further when `l`
is a power of 2 or a power of an odd prime. The law, as well as the means essential to its
proof, will, I believe, result by suitably generalizing the theory of the field of the `l`-th
roots of unity, developed by me, and my theory of relative quadratic fields."

## Reading chosen (this is an interpretation; the source asks to *find* a law)

Hilbert's text asks for the reciprocity law of `l`-th *power* residues; the catalogue's "norm
residues" is Wikipedia's paraphrase (it links to the Hilbert symbol). Following Tate ("Problem 9:
The general reciprocity law", Proc. Symp. Pure Math. 28, 1976, pp. 311–322) we read the problem as
the product formula for the `k`-th Hilbert norm residue symbol in fields containing `μ_k`, which is
Hilbert's own Kummer-field setting. In this reading the statement is a classical theorem (Artin
1927, Hasse). Wikipedia lists the problem as only "partially solved" because it also counts
non-abelian reciprocity (Langlands), which is not formalised here.

In Hilbert's theory of relative quadratic fields (which he asks to generalise) the reciprocity law
is stated with his *norm residue symbol*: for `a, b ∈ K^×` and every place `v` there is a symbol
`(a, b)_v`, with `(a, b)_v = 1` exactly when `b` is a norm from `K_v(√a)`, and the law is the
product formula `∏_v (a, b)_v = 1`. The `k`-th order generalisation (`k = p^n`), which is the
standard reading of what the source asks for, lives in number fields containing the `k`-th
roots of unity (otherwise the `k`-th order norm residue symbol, with values in `μ_k`, is not
defined); it is:

  **Theorem (reciprocity law of `k`-th order: Furtwängler and Takagi for `k` prime; Artin 1927
  with Hasse 1927/1930 for general `k = p^n`).**
  Let `k = p^n` and let `K` be a number field containing a primitive `k`-th root of unity. Then
  there are symbols `(a, b)_v ∈ μ_k(K)` for `a, b ∈ K^×` and all places `v` of `K` such that
  1. `(a, b)_v` is multiplicative in `a` and in `b`;
  2. `(a, b)_v = 1` iff `b` is a norm from `K_v(a^{1/k})` (Hilbert's definition of norm residue);
  3. at a finite place `v ∤ k`, for a `v`-unit `a` and a `v`-uniformiser `π`,
     `(a, π)_v ≡ a^{(N v - 1)/k} (mod v)` (the link with `k`-th power residues: this is what makes
     the law a reciprocity law for `k`-th power residues);
  4. for fixed `a, b`, `(a, b)_v = 1` for all but finitely many `v`, and `∏_v (a, b)_v = 1`.

The witness is the classical Hilbert symbol (in the orientation `(a, b) ↦ (b, a)_Hilbert` if one
uses the opposite sign convention at the tame places; condition 2 is symmetric in this respect,
since the Hilbert symbol satisfies `(a, b)_v = (b, a)_v⁻¹`). The *explicit* formulas at the wild
places `v ∣ p` (Artin–Hasse, Shafarevich, Brückner, Vostokov) and the non-abelian reading of
"most general reciprocity law" (Artin reciprocity for all abelian extensions, Langlands) are not
part of this statement.

## Encoding
* Finite places are `v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)` with completion
  `v.adicCompletion K`; infinite places are `w : NumberField.InfinitePlace K` with completion
  `w.Completion`.
* "`b` is a norm from `F(a^{1/k})`" is encoded as `b` being the norm of an element of the étale
  algebra `F[X]/(X^k - a)`. When `F` contains `μ_k` every factor of this algebra is isomorphic to
  `F(a^{1/k})`, so the two norm groups agree on `F^×`.
* `N v = Ideal.absNorm v.asIdeal`; "`v`-unit" is `v.valuation K a = 1`; "`v`-uniformiser" is
  `v.valuation K π = exp (-1)`; the congruence is `v.valuation K (ζ - a^((N v - 1)/k)) < 1`.
-/

namespace OMA.S_wp_hilbert_s_9th_problem

open NumberField IsDedekindDomain Polynomial

/-- `b` is a norm from the algebra `F[X]/(X^k - a)`, i.e. (when `F ⊇ μ_k`, `a ≠ 0`) a norm from
`F(a^{1/k})`: Hilbert's "`b` is a norm residue of `a` of `k`-th order". -/
def IsNormFrom (F : Type*) [Field F] (k : ℕ) (a b : F) : Prop :=
  ∃ x : AdjoinRoot (X ^ k - C a), Algebra.norm F x = b

/-- **Hilbert's 9th problem** (reciprocity law for norm residues of `k`-th order, `k = p^n`), read
as the existence of `k`-th order norm residue symbols at all places of `K ⊇ μ_k` satisfying the
product formula. See the module docstring for the reading. -/
theorem main :
    ∀ (p n : ℕ), p.Prime → 0 < n →
    ∀ (K : Type) [Field K] [NumberField K],
      (∃ ζ : K, IsPrimitiveRoot ζ (p ^ n)) →
      ∃ (sf : HeightOneSpectrum (𝓞 K) → Kˣ → Kˣ → rootsOfUnity (p ^ n) K)
        (si : InfinitePlace K → Kˣ → Kˣ → rootsOfUnity (p ^ n) K),
        -- 1. bimultiplicativity
        (∀ (v : HeightOneSpectrum (𝓞 K)) (a a' b : Kˣ), sf v (a * a') b = sf v a b * sf v a' b) ∧
        (∀ (v : HeightOneSpectrum (𝓞 K)) (a b b' : Kˣ), sf v a (b * b') = sf v a b * sf v a b') ∧
        (∀ (w : InfinitePlace K) (a a' b : Kˣ), si w (a * a') b = si w a b * si w a' b) ∧
        (∀ (w : InfinitePlace K) (a b b' : Kˣ), si w a (b * b') = si w a b * si w a b') ∧
        -- 2. the symbol is trivial exactly on local norms from `K_v(a^{1/k})`
        (∀ (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ), sf v a b = 1 ↔
          IsNormFrom (v.adicCompletion K) (p ^ n)
            (algebraMap K (v.adicCompletion K) a) (algebraMap K (v.adicCompletion K) b)) ∧
        (∀ (w : InfinitePlace K) (a b : Kˣ), si w a b = 1 ↔
          IsNormFrom w.Completion (p ^ n)
            (algebraMap K w.Completion a) (algebraMap K w.Completion b)) ∧
        -- 3. normalisation at tame places: link with `k`-th power residues
        (∀ (v : HeightOneSpectrum (𝓞 K)) (a π : Kˣ), (p : 𝓞 K) ∉ v.asIdeal →
          v.valuation K a = 1 →
          v.valuation K π = WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) →
          v.valuation K (((sf v a π : Kˣ) : K) -
            (a : K) ^ ((Ideal.absNorm v.asIdeal - 1) / p ^ n)) < 1) ∧
        -- 4. the reciprocity law (product formula)
        (∀ a b : Kˣ, (Function.mulSupport fun v => sf v a b).Finite ∧
          (∏ᶠ v, sf v a b) * (∏ w, si w a b) = 1) := by
  sorry

end OMA.S_wp_hilbert_s_9th_problem
