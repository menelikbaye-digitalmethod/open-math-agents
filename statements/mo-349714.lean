import Mathlib

/-!
# Characteristic series in residually finite-solvable groups

Source: https://mathoverflow.net/questions/349714

The question asks for the characteristic-subgroup version of Shumyatsky's
Lemma 5.7. If a residually finite-solvable group has a uniform positive bound
on the Fitting heights of its finite solvable quotients, it has a descending
characteristic series of that length with residually finite-nilpotent factors.

Formalization notes:
* A bound by `h` on Fitting height is expressed by a normal series with `h`
  finite nilpotent factors. Repeating a subgroup pads any shorter series.
  The indices start at zero, so the series ends at index `h`.
* Residual finite solvability uses separation by finite solvable quotients.
* A factor `H/J` is residually finite-nilpotent when each element of `H`
  outside `J` is separated from the identity by a homomorphism into a
  finite nilpotent group whose kernel contains `J`. Such a homomorphism
  factors through `H/J`, and its image is a finite nilpotent subgroup.
* A disproof would give a group satisfying the finite quotient hypotheses
  for which no characteristic series of the stated length exists.
-/

universe u

namespace OMA.S_mo_349714

def FiniteNilpotentFactor {G : Type u} [Group G] (H J : Subgroup G) : Prop :=
  J ≤ H ∧ ∃ normal : (J.subgroupOf H).Normal,
    letI := normal
    Finite (H ⧸ J.subgroupOf H) ∧ Group.IsNilpotent (H ⧸ J.subgroupOf H)

def HasFittingSeries (G : Type u) [Group G] (h : ℕ) : Prop :=
  ∃ C : ℕ → Subgroup G, C 0 = ⊤ ∧ C h = ⊥ ∧
    (∀ i ≤ h, (C i).Normal) ∧
    ∀ i < h, FiniteNilpotentFactor (C i) (C (i + 1))

def ResiduallyFiniteSolvable (G : Type u) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 →
    ∃ (N : Subgroup G) (normal : N.Normal),
      letI := normal
      Finite (G ⧸ N) ∧ IsSolvable (G ⧸ N) ∧ x ∉ N

def ResiduallyFiniteNilpotentFactor {G : Type u} [Group G] (H J : Subgroup G) : Prop :=
  J ≤ H ∧ (J.subgroupOf H).Normal ∧
    ∀ a : H, (a : G) ∉ J →
      ∃ (K : Type u) (group : Group K),
        letI := group
        Finite K ∧ Group.IsNilpotent K ∧
          ∃ f : H →* K, J.subgroupOf H ≤ f.ker ∧ f a ≠ 1

theorem main : ∀ (G : Type u) [Group G] (h : ℕ), 0 < h →
    ResiduallyFiniteSolvable G →
    (∀ (N : Subgroup G) (normal : N.Normal),
      letI := normal
      Finite (G ⧸ N) → IsSolvable (G ⧸ N) ∧ HasFittingSeries (G ⧸ N) h) →
    ∃ C : ℕ → Subgroup G, C 0 = ⊤ ∧ C h = ⊥ ∧
      (∀ i ≤ h, (C i).Characteristic) ∧
      ∀ i < h, ResiduallyFiniteNilpotentFactor (C i) (C (i + 1)) := by
  sorry

end OMA.S_mo_349714
