import Mathlib

/-!
# Parametrizing a square equal to a ternary cubic
Source: https://mathoverflow.net/questions/461362
Credit: @kieranhiett-maker

A ternary cubic is specified by its ten coefficients in the order below.
On the chart where the last coordinate is nonzero, normalize the direction
to (u,v,1). The map from (u,v,t) is polynomial, with a rational inverse
where the square root and the last coordinate are both nonzero.
-/
namespace OMA.S_mo_461362

def cubic {K : Type*} [CommRing K] (c : Fin 10 → K) (x y z : K) : K :=
  c 0*x^3 + c 1*x^2*y + c 2*x^2*z + c 3*x*y^2 + c 4*x*y*z +
  c 5*x*z^2 + c 6*y^3 + c 7*y^2*z + c 8*y*z^2 + c 9*z^3

/-- The output is (first coordinate, second coordinate, last coordinate, square root). -/
def chart {K : Type*} [CommRing K] (c : Fin 10 → K) (u v t : K) : K × K × K × K :=
  let h := cubic c u v 1
  (t^2*h*u, t^2*h*v, t^2*h, t^3*h^2)

theorem main :
    (∀ (K : Type*) [CommRing K] (c : Fin 10 → K) (u v w : K),
      let h := cubic c u v w
      (h^2)^2 = cubic c (h*u) (h*v) (h*w)) ∧
    (∀ (K : Type*) [CommRing K] (c : Fin 10 → K) (u v t : K),
      let P := chart c u v t
      P.2.2.2^2 = cubic c P.1 P.2.1 P.2.2.1) ∧
    (∀ (K : Type*) [Field K] (c : Fin 10 → K) (x y z w : K),
      z ≠ 0 → w ≠ 0 → w^2 = cubic c x y z →
      chart c (x/z) (y/z) (z^2/w) = (x,y,z,w)) ∧
    (∀ (K : Type*) [Field K] (c : Fin 10 → K) (u v t : K),
      t ≠ 0 → cubic c u v 1 ≠ 0 →
      let P := chart c u v t
      (P.1/P.2.2.1, P.2.1/P.2.2.1, P.2.2.1^2/P.2.2.2) = (u,v,t)) := by
  sorry

end OMA.S_mo_461362
