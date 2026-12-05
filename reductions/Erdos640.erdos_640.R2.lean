import FormalConjectures.ErdosProblems.«640»

/-! Reduction of Erdős Problem 640 by induction on the target chromatic number.  The `k = 3`
case is the proved base input; the remaining input is a uniform chromatic-lifting construction
for high-chromatic odd cycles.  This is complementary to the BFS/path reduction R1. -/

namespace OMA.R_Erdos640_erdos_640_R2

/-- Base case `k = 3`: high-chromatic graphs force odd cycles whose support is at least
3-chromatic. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (N : ℕ∞) ≤ G.chromaticNumber → Erdos640.HasHighChromaticOddCycle G 3

/-- Chromatic lifting: if some finite chromatic threshold forces an odd cycle supporting
chromatic number `k`, a finite threshold can be found forcing an odd cycle supporting chromatic
number `k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → Erdos640.HasHighChromaticOddCycle G k) →
    ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → Erdos640.HasHighChromaticOddCycle G (k + 1)

theorem main : H1 → H2 → type_of% @Erdos640.erdos_640 := by
  intro hbase hstep k hk
  have hall : ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      (N : ℕ∞) ≤ G.chromaticNumber → Erdos640.HasHighChromaticOddCycle G (3 + j) := by
    intro j
    induction j with
    | zero => simpa [H1] using hbase
    | succ j ih => exact hstep (3 + j) (by omega) ih
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 3 + j := ⟨k - 3, by omega⟩
  exact hall j

end OMA.R_Erdos640_erdos_640_R2
