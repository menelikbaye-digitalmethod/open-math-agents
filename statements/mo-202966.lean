import Mathlib

/-!
# Testing exact rotational symmetry of polynomial roots

Source: https://mathoverflow.net/questions/202966

Any nonidentity rotation of the root multiset of a nonconstant complex
polynomial must fix its centroid. After centering, a multiplier `u`
preserves the roots exactly when `u^j = u^n` for every nonzero coefficient
in degree `j`, where `n` is the degree. In particular a rotation of order
`k` requires all supported degrees to be congruent to `n` modulo `k`.
The degree-34 example is irreducible over ℚ and has no such rotation.
-/

namespace OMA.S_mo_202966

open Polynomial

/-- Read coefficients in descending degree order. -/
noncomputable def fromCoeffs (R : Type*) [Semiring R] : List ℕ → R[X]
  | [] => 0
  | a :: xs => C (a : R) * X ^ xs.length + fromCoeffs R xs

/-- The descending coefficients of the polynomial in the question. -/
def coefficients : List ℕ := [
  8589934592, 150323855360, 1508607262720, 11025181048833, 64474270662688,
  316733973856726, 1345771479765129, 5039986223113741, 16852561930994233, 50768083784135219,
  138658742267629274, 344842286920653399, 783117607008746782, 1626416851942385301, 3090436418891829689,
  5369486377372114741, 8516914887762136145, 12301011609949474371, 16118028554700214562, 19066890500802679414,
  20236485734134957625, 19119250849681784936, 15923705986345125919, 11550206297273077580, 7187405631689627039,
  3765746767401417227, 1622640970960835388, 558174350534761902, 147540954575690309, 28505564353529723,
  3762852287730239, 308600267562954, 13631224452890, 255700718588, 1262647690]

/-- Average of the roots over ℂ, counted with their multiplicities. -/
noncomputable def centroid (p : ℂ[X]) : ℂ :=
  -p.nextCoeff / ((p.natDegree : ℂ) * p.leadingCoeff)

/-- A complex affine rotation about `c`, with multiplier `u`. -/
noncomputable def rotate (c u z : ℂ) : ℂ := c + u * (z - c)

theorem main :
    (∀ (p : ℂ[X]), 0 < p.natDegree → ∀ c u : ℂ, u ≠ 0 →
      (p.roots.map (rotate c u) = p.roots ↔
        u = 1 ∨ c = centroid p ∧ (∀ j : ℕ,
          (p.comp (X + C c)).coeff j ≠ 0 → u ^ j = u ^ p.natDegree))) ∧
    Irreducible (fromCoeffs ℚ coefficients) ∧
    (∀ c u : ℂ, u ≠ 0 →
      Set.MapsTo (rotate c u) {z | (fromCoeffs ℂ coefficients).IsRoot z}
        {z | (fromCoeffs ℂ coefficients).IsRoot z} → u = 1) := by
  sorry

end OMA.S_mo_202966
