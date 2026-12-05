import Mathlib

/-!
# Cohomology of double complex with exact rows

Source: https://mathoverflow.net/questions/289962
Credit: @xor2k

The posing sentences of the question (MathOverflow 289962) read:
  Let $(C^{p,q},d_h,d_v)$ be an unbounded double complex of modules of some algebra $A$ in an
  abelien category. Let $d_h,d_v$ be the horizontal and vertical differential respectively.
  Suppose that (1) the horizontal rows are exact, (2) the columns are exact except at
  $C^{p,0}$ for all $p$. Is there a quick way to deduce whether the induced horizontal
  differential is exact on $H^i(C^{p,q},d_v)$? That is , is $H^j(H^i(C^{p,q},d_v),d_h)=0$
  for all $i,j$?
The follow-up request ('If not, is it possible to impose conditions on the double complex so
that this is true?') is open-ended and is NOT covered by this file.

What is stated: the positive claim, namely that for every such double complex the complex of
vertical cohomology modules with the induced horizontal differential is exact everywhere.

Reading choices:
* A is an arbitrary ring and the C^{p,q} are A-modules indexed by all (p, q) in Z x Z
  (unbounded in every direction); `dh p q : C p q -> C (p+1) q` and
  `dv p q : C p q -> C p (q+1)` are A-linear, both square to zero, and the squares commute
  (dv dh = dh dv). The other usual convention (anticommuting squares) differs only by
  signs (-1)^p on dv, which changes neither the hypotheses nor the conclusion.
* (1): every row is exact at every place: `Function.Exact (dh p q) (dh (p+1) q)`, i.e.
  ker = im at C (p+1) q, for all p, q.
* (2): every column is exact at every place C^{p,q} with q != 0; nothing is assumed at the
  places C^{p,0}: `Function.Exact (dv p q) (dv p (q+1))` whenever q + 1 != 0.
* Conclusion, unfolded without quotient modules. H^i(C^{p,*}, d_v) is (ker dv)/(im dv) at
  C^{p,i}, and dh induces maps H^i(C^{p,*}) -> H^i(C^{p+1,*}). Exactness of this induced
  complex at the place (p+1, q+1) says: every x in C (p+1) (q+1) with dv x = 0 whose class
  is sent to zero by the induced map (that is, dh x lies in the image of dv) has its class
  in the image of the induced map, i.e. x = dh z + dv w for some z in C p (q+1) with
  dv z = 0 and some w in C (p+1) q. This is stated for all p, q in Z, hence for all
  places (j, i) of the question.
-/

namespace OMA.S_mo_289962

theorem main :
    ∀ (A : Type) [Ring A] (C : ℤ → ℤ → Type)
      [∀ p q, AddCommGroup (C p q)] [∀ p q, Module A (C p q)]
      (dh : ∀ p q, C p q →ₗ[A] C (p + 1) q)
      (dv : ∀ p q, C p q →ₗ[A] C p (q + 1)),
      (∀ p q (x : C p q), dh (p + 1) q (dh p q x) = 0) →
      (∀ p q (x : C p q), dv p (q + 1) (dv p q x) = 0) →
      (∀ p q (x : C p q), dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x)) →
      (∀ p q, Function.Exact (dh p q) (dh (p + 1) q)) →
      (∀ p q, q + 1 ≠ 0 → Function.Exact (dv p q) (dv p (q + 1))) →
      ∀ (p q : ℤ) (x : C (p + 1) (q + 1)),
        dv (p + 1) (q + 1) x = 0 →
        (∃ y : C (p + 1 + 1) q, dh (p + 1) (q + 1) x = dv (p + 1 + 1) q y) →
        ∃ (z : C p (q + 1)) (w : C (p + 1) q),
          dv p (q + 1) z = 0 ∧ x = dh p (q + 1) z + dv (p + 1) q w := by
  sorry

end OMA.S_mo_289962
