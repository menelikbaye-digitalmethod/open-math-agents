import Mathlib

/-!
# Stably triangular G_a actions

Source: https://mathoverflow.net/questions/355170

Let `K` be a field and `D` be a locally nilpotent `K`-derivation on the polynomial ring
`K[x_1, ..., x_n]`. Does there exist `N ≥ n`, a triangular `K`-derivation `T` on
`K[X_1, ..., X_N]`, and a `T`-invariant prime (integral) ideal `I ⊂ K[X_1, ..., X_N]` such that
`K[X_1, ..., X_N] ⧸ I` is isomorphic as a `K`-algebra to `K[x_1, ..., x_n]` and the induced
derivation `T ⧸ I` agrees with `D`?

Triangularity means `T (X_r) ∈ K[X_0, ..., X_{r-1}]` for every variable `X_r` (`r : Fin N`),
which in particular makes `T` locally nilpotent.
-/

namespace OMA.S_mo_355170

/-- Every locally nilpotent `K`-derivation `D` on `K[x_1, ..., x_n]` lifts to a triangular
(hence locally nilpotent) `K`-derivation `T` on `K[X_1, ..., X_N]` for some `N ≥ n`,
modulo a `T`-invariant prime ideal `I` whose quotient is isomorphic to `K[x_1, ..., x_n]`. -/
theorem main :
    ∀ {K : Type*} [Field K] (n : ℕ)
      (D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)),
      (∀ f : MvPolynomial (Fin n) K, ∃ m : ℕ, (D^[m]) f = 0) →
      ∃ (N : ℕ) (_ : n ≤ N)
        (T : Derivation K (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K))
        (I : Ideal (MvPolynomial (Fin N) K))
        (e : (MvPolynomial (Fin N) K ⧸ I) ≃ₐ[K] MvPolynomial (Fin n) K),
        (∀ r : Fin N, T (MvPolynomial.X r) ∈
          Algebra.adjoin K (MvPolynomial.X '' {s : Fin N | s < r})) ∧
        (∀ b : MvPolynomial (Fin N) K, ∃ m : ℕ, (T^[m]) b = 0) ∧
        I.IsPrime ∧
        (∀ b ∈ I, T b ∈ I) ∧
        (∀ b : MvPolynomial (Fin N) K,
          e (Ideal.Quotient.mk I (T b)) = D (e (Ideal.Quotient.mk I b))) := by
  sorry

end OMA.S_mo_355170
