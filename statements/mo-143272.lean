import Mathlib

/-!
# The characteristic polynomial of diag(a, b) and its discriminant (b - a)²

Title of the post: 'Compute the discriminant for reductive groups'.

The posing sentences, quoted from the post (TeX as posted):

'Consider $G=GL_{2}$ and $F=k((\pi))$, and a diagonal matrix $t=\left(\begin{array}{cc}a&0\\0&b\end{array}
\right)$. The characteristic polynomial of $t$ is $X^{2}-(a+b)X+ab$, and the discriminant of the
characteristic polynomial is $\Delta=(b-a)^{2}$.'

Reading choices.
* F is any field (the post's k((π)) is one) and a, b are any elements of F; the two computations do not
  use that t is invertible.
* The characteristic polynomial is Mathlib's `Matrix.charpoly`, det(X·1 - t).
* The discriminant of the quadratic X² + βX + γ is β² - 4γ, Mathlib's `discrim 1 β γ`.
* The second discriminant Δ′(t) of the post, the comparison of valuations and the question are not
  formalized.

Formalized here: the two computations of the quoted sentence.

Source: https://mathoverflow.net/questions/143272
-/

namespace OMA.S_mo_143272

theorem main : ∀ (F : Type) [Field F] (a b : F),
    Matrix.charpoly (Matrix.diagonal ![a, b]) =
        Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) ∧
      discrim 1 (-(a + b)) (a * b) = (b - a) ^ 2 := by
  sorry

end OMA.S_mo_143272
