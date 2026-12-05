import Mathlib

/-!
# The Szemerédi–Trotter theorem

Source: https://mathoverflow.net/questions/297505

The question (asking how many different proofs are known) states the theorem: given n points and m lines in
the plane, the number of incidences (point-line pairs with the point on the line) is O((mn)^(2/3) + m + n).
Formalized: there is an absolute constant C with I(P, L) ≤ C ((|P| |L|)^(2/3) + |P| + |L|) for every finite
set P of points and every finite set L of lines in ℝ², where I(P, L) = ∑_{l ∈ L} |P ∩ l|.
-/

namespace OMA.S_mo_297505

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
    (∀ l ∈ L, Module.finrank ℝ l.direction = 1) →
    ((∑ l ∈ L, ((P : Set (EuclideanSpace ℝ (Fin 2))) ∩ (l : Set (EuclideanSpace ℝ (Fin 2)))).ncard
        : ℕ) : ℝ) ≤
      C * (((P.card : ℝ) * L.card) ^ ((2 : ℝ) / 3) + P.card + L.card) := by
  sorry

end OMA.S_mo_297505
