import Mathlib

/-!
# Klein geometry associated to a degenerate conic
Source: https://mathoverflow.net/questions/370851
The stabilizer of the complex conic among invertible real homogeneous matrices
has the block form of a transposed Euclidean similarity. The action on lines
[u:v:1] by pullback multiplies squared distance by a fixed positive factor.
-/
namespace OMA.S_mo_370851

theorem main : ∀ (a b c d e f g h k : ℝ),
    a*(e*k-f*h)-b*(d*k-f*g)+c*(d*h-e*g) ≠ 0 →
    ((∀ x y z : ℂ, x^2+y^2=0 ↔
      (a*x+b*y+c*z)^2+(d*x+e*y+f*z)^2=0) ↔
    c=0 ∧ f=0 ∧ k≠0 ∧ (a^2+b^2)/k^2 > 0 ∧
    ((a=e ∧ d= -b) ∨ (a= -e ∧ d=b)) ∧
    (∀ u v U V : ℝ,
      ((a*u+d*v+g)/k-(a*U+d*V+g)/k)^2 +
      ((b*u+e*v+h)/k-(b*U+e*V+h)/k)^2 =
      ((a^2+b^2)/k^2)*((u-U)^2+(v-V)^2))) := by
  sorry

end OMA.S_mo_370851
