import Mathlib

namespace OMA.S_mo_418283

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1 < e.2

noncomputable def ends {n : ℕ} (e : Edge n) : Fin n →₀ ℕ :=
  Finsupp.single e.1 1 + Finsupp.single e.2 1

noncomputable def realizations {n : ℕ} (E : Finset (Edge n)) (d : Fin n →₀ ℕ) :=
  E.powerset.filter fun G => (∑ e ∈ G, ends e) = d

noncomputable def degreePolynomial {n : ℕ} (E : Finset (Edge n)) : MvPolynomial (Fin n) ℕ :=
  ∏ e ∈ E, (1 + MvPolynomial.monomial (ends e) 1)

/-- All four-stub configurations are equiprobable perfect matchings.
Stubs 0,1 belong to u, stub 2 belongs to v, and stub 3 belongs to w. -/
def fourStubMatchings : Finset (Fin 4 → Fin 4) :=
  Finset.univ.filter fun f => ∀ i, f (f i) = i ∧ f i ≠ i

theorem main :
    (((fourStubMatchings.filter (fun f => f 2 < 2)).card : ℚ) / fourStubMatchings.card = 2 / 3 ∧
      (2 / 3 : ℚ) ≠ 1 - (1 - 1 / (2 * 2 - 1)) ^ 2) ∧
    (∀ (n : ℕ) (d : Fin n →₀ ℕ) (e : Edge n), e ∈ edges n →
      (realizations (edges n) d).Nonempty →
      (((realizations (edges n) d).filter (fun G => e ∈ G)).card : ℚ) /
        (realizations (edges n) d).card =
        1 - ((MvPolynomial.coeff d (degreePolynomial ((edges n).erase e)) : ℕ) : ℚ) /
          ((MvPolynomial.coeff d (degreePolynomial (edges n)) : ℕ) : ℚ)) := by sorry

end OMA.S_mo_418283
