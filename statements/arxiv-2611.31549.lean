import Mathlib

namespace OMA.S_arxiv_2611_31549

/-- Every nonzero nonunit has a finite factorization into irreducibles, up to a unit. -/
def IsAtomic {R : Type*} [CommRing R] : Prop :=
  ∀ x : R, x ≠ 0 → ¬ IsUnit x →
    ∃ (u : Rˣ) (p : List R), (∀ a ∈ p, Irreducible a) ∧ x = (u : R) * p.prod

/-- A hereditarily atomic domain with fraction field ℚ(t) can fail ACCP. -/
theorem main :
    ∃ D : Subring (RatFunc ℚ),
      IsFractionRing D (RatFunc ℚ) ∧
      (∀ S : Subring D, IsAtomic (R := S)) ∧
      ∃ a : ℕ → D, StrictMono (fun n => Ideal.span ({a n} : Set D)) := by
  sorry

end OMA.S_arxiv_2611_31549
