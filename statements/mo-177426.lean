import Mathlib

/-! Source: https://mathoverflow.net/questions/177426 -/

namespace OMA.S_mo_177426

open Polynomial

abbrev Point (p : ℕ) := ZMod p × ZMod p

/-- An arbitrary finite table of coefficients of a bivariate polynomial. -/
def ev {p d : ℕ} (a : Fin (d+1) → Fin (d+1) → ZMod p) (x : Point p) :=
  ∑ i, ∑ j, a i j * x.1^(i:ℕ) * x.2^(j:ℕ)

noncomputable def encode {p : ℕ} (v : Point p) : (ZMod p)[X] := C v.1 + C v.2 * X

noncomputable def discriminant {p : ℕ} [Fact p.Prime] (F : Point p → Point p) : (ZMod p)[X] :=
  ∏ u : Point p, ∏ v ∈ Finset.univ.erase u, (encode (F u) - encode (F v))

theorem main : ∀ (p d : ℕ) [Fact p.Prime] (a b : Fin (d+1) → Fin (d+1) → ZMod p),
    let F := fun x : Point p => (ev a x, ev b x)
    let o : Point p := (0,0)
    (Function.Bijective F ↔ discriminant F ≠ 0) ∧
    (Function.minimalPeriod F o = p^2 ↔ F^[p^2] o = o ∧ F^[p] o ≠ o) := by sorry

end OMA.S_mo_177426
