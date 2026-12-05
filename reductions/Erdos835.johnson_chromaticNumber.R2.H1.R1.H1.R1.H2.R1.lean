import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1

-- Reduction Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2.R1 of step
-- Erdos835.johnson_chromaticNumber.R2.H1.R1.H1.R1.H2
-- Credit: @PetrouilFan

/-!
# Two-point non-existence via antipodal colorings

The step asks that for large `k` with `k+1` prime there is no proper two-point
coloring with common missing colors. The parent reduction already proves the
bridge `two_point_iff`, identifying the two-point system with an antipodal
coloring of the full middle layer `Fin (2*k)`.

`H1` is the separable open core: no such antipodal coloring exists under the
same gates. `H2` packages the upstream-proved bridge. The glue applies the core
and transports its conclusion across the bridge with `not_congr`.
-/

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1

open Classical
open Finset SimpleGraph

/-- Open core: no antipodal coloring of the middle layer at prime color count. -/
def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k → (k + 1).Prime →
    ¬ ∃ C : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) ∧
      (∀ S, S.card = k → C Sᶜ = C S)

/-- Upstream-proved bridge: antipodal and two-point colorings are equivalent. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Odd (k+1) →
    ((∃ C : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) ∧
      (∀ S, S.card = k → C Sᶜ = C S)) ↔
    (∃ (c d : Finset (Fin (2*k - 2)) → Fin (k+1)),
      (∀ S T, S.card = k-1 → T.card = k-1 → (S ∩ T).card + 1 = k-1 → c S ≠ c T) ∧
      (∀ S, S.card = k-1 → c S ≠ c Sᶜ) ∧
      (∀ T S : Finset (Fin (2*k - 2)), T.card = k-2 → S.card = k-1 → T ⊆ S →
        c S ≠ d T ∧ c Sᶜ ≠ d T)))

/-- The bridge hypothesis is already proved by the parent reduction. -/
theorem bridge_from_parent : H2 := by
  intro k hk hodd
  exact OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1.two_point_iff hk hodd

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1.H2 := by
  intro hcore hbridge k hk16 hprime
  have hodd : Odd (k+1) := Nat.odd_iff.mpr
    ((Nat.Prime.mod_two_eq_one_iff_ne_two hprime).mpr (by omega))
  exact (not_congr (hbridge k (by omega) hodd)).mp (hcore k hk16 hprime)

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1
