import Mathlib

namespace OMA.S_arxiv_2611_01439

/-- An ideal filtration of the quotient by the parameter powers. Each successive
factor has one generator and is annihilated by all the original parameters. -/
def HasFiltration {R : Type*} [CommRing R] {d : ℕ}
    (x : Fin d → R) (t m : ℕ) : Prop :=
  ∃ J : Fin (m + 1) → Ideal R,
    J 0 = Ideal.span (Set.range (fun i => x i ^ t)) ∧
    J (Fin.last m) = ⊤ ∧
    ∀ i : Fin m, ∃ a : R,
      J i.succ = J i.castSucc ⊔ Ideal.span {a} ∧
      ∀ k, x k * a ∈ J i.castSucc

/-- The Q-sequence conjecture for systems of parameters in Noetherian local rings. -/
theorem main :
    ∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      (d : ℕ) (x : Fin d → R),
      ringKrullDim R = (d : WithBot ℕ∞) →
      (Ideal.span (Set.range x)).radical = IsLocalRing.maximalIdeal R →
      ∀ t : ℕ, 0 < t → IsLeast {m : ℕ | HasFiltration x t m} (t ^ d) := by
  sorry

end OMA.S_arxiv_2611_01439
