import Mathlib
/-! # Hodge-to-de Rham and algebraic analogues of the ddbar lemma
Source: https://mathoverflow.net/questions/50726
Explicit Čech–de Rham counterexample for the projective elliptic curve
`y² = x³-x`, with charts over the two standard affine charts of P¹.
Overlap functions are `a(x)+b(x)y`; forms use the frame `dx/y`.
On the second chart `t=1/x`, `z=y/x²`, and `dx/y=-dt/z`.
The conditions U and V express regularity on these charts for both
functions and coefficients of forms. D is the de Rham differential.
Cyc describes total degree-one cocycles. The existential assertion
is precisely surjectivity on H¹ from the kernel of the de Rham half.
-/
namespace OMA.S_mo_50726
abbrev L (K : Type*) [Zero K] := (ℤ →₀ K) × (ℤ →₀ K)
def U {K : Type*} [Field K] (f : L K) : Prop :=
  ∀ n : ℤ, n < 0 → f.1 n = 0 ∧ f.2 n = 0
def V {K : Type*} [Field K] (f : L K) : Prop :=
  (∀ n : ℤ, 0 < n → f.1 n = 0) ∧ (∀ n : ℤ, -2 < n → f.2 n = 0)
def D {K : Type*} [Field K] (f : L K) (n : ℤ) : K × K :=
  (((n : K) - 2 + 3 / 2) * f.2 (n-2) - ((n : K) + 1 / 2) * f.2 n,
    ((n+1 : ℤ) : K) * f.1 (n+1))
def Cyc {K : Type*} [Field K] (u v c : L K) : Prop :=
  U u ∧ V v ∧ ∀ n : ℤ, (v.1 n - u.1 n, v.2 n - u.2 n) = D c n
theorem main : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    ¬ (∀ u v c : L K, Cyc u v c →
      ∃ u' v' c' a b : L K, Cyc u' v' c' ∧ (∀ n, D c' n = 0) ∧
        U a ∧ V b ∧
        (∀ n, (u.1 n - u'.1 n, u.2 n - u'.2 n) = D a n) ∧
        (∀ n, (v.1 n - v'.1 n, v.2 n - v'.2 n) = D b n) ∧
        c - c' = b - a) := by sorry
end OMA.S_mo_50726
