import Mathlib

/-!
# One question about iteration on groups

Source: https://mathoverflow.net/questions/201175 (Grub, 27 March 2015).
Credit: @MattGaiser

The question asks whether every coset itinerary of the specified map is eventually periodic.
The statement asserts that this universal claim is false. Groups are written additively,
without assuming commutativity; this changes only notation. The representatives are indexed by
`Fin n`, and unique existence says that they give every right coset exactly once. The equation
for `step` is exactly the map in the question, expressed using an element of the subgroup.
The itinerary is stated as membership in the right coset at each iterate. A positive period
is required, as is standard in the meaning of preperiodic.
-/

namespace OMA.S_mo_201175

def IsTransversal {G : Type} [AddGroup G] (H : AddSubgroup G) {n : ℕ} (a : Fin n → G) : Prop :=
  ∀ g : G, ∃! i : Fin n, ∃ h : H, g = (h : G) + a i

def IsCosetStep {G : Type} [AddGroup G] (H : AddSubgroup G) {n : ℕ} (a : Fin n → G)
    (φ : H →+ G) (step : G → G) : Prop :=
  ∀ (h : H) (i : Fin n), step ((h : G) + a i) = φ h

def IsItinerary {G : Type} [AddGroup G] (H : AddSubgroup G) {n : ℕ} (a : Fin n → G)
    (step : G → G) (g : G) (s : ℕ → Fin n) : Prop :=
  ∀ k : ℕ, ∃ h : H, (step^[k]) g = (h : G) + a (s k)

def EventuallyPeriodic {n : ℕ} (s : ℕ → Fin n) : Prop :=
  ∃ N T : ℕ, 0 < T ∧ ∀ k : ℕ, N ≤ k → s (k + T) = s k

theorem main :
    ¬ ∀ (G : Type) [AddGroup G], AddGroup.FG G →
      ∀ (H : AddSubgroup G) (n : ℕ) (a : Fin n → G), IsTransversal H a →
      ∀ (φ : H →+ G) (step : G → G), IsCosetStep H a φ step →
      ∀ (g : G) (s : ℕ → Fin n), IsItinerary H a step g s → EventuallyPeriodic s := by
  sorry

end OMA.S_mo_201175
