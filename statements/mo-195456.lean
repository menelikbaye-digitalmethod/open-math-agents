import Mathlib

/-! # Bruhat decomposition of G/Q
https://mathoverflow.net/questions/195456

We use root coordinates for the two Borels (multiplication in any ordering of
all their roots, followed by the torus), and a matrix realization adapted to a
flag with stabilizer Q. The Weyl representatives are lifts in G; the indexing
of distinct cells is by cosets of the Levi Weyl group, not by that subgroup.
-/
namespace OMA.S_mo_195456

variable {G R : Type*} [Group G]
abbrev RootMaps (G R : Type*) [Group G] := R → Multiplicative ℂ →* G

def word (u : RootMaps G R) (l : List R) (z : R → ℂ) : G :=
  (l.map fun r => u r (Multiplicative.ofAdd (z r))).prod

def cell (B Q : Subgroup G) (w : G) : Set (G ⧸ Q) :=
  {x | ∃ b ∈ B, (QuotientGroup.mk (b*w) : G ⧸ Q) = x}

/-- Root coordinates for a Borel with root list `roots`. `invAct` is the action
of the inverse Weyl representative on root labels. -/
structure Chart (u : RootMaps G R) (B T : Subgroup G) (w : G) where
  roots : List R
  invAct : Equiv.Perm R
  inside : ∀ r ∈ roots, (u r).range ≤ B
  factor : ∀ l, l.Perm roots → ∀ b ∈ B, ∃ z d, d ∈ T ∧ b = word u l z * d
  transport : ∀ r x, w⁻¹ * u r x * w ∈ (u (invAct r)).range
  torus : ∀ d ∈ T, w⁻¹ * d * w ∈ T

/-- Retain exactly roots sent by w⁻¹ to negative roots outside the Levi. -/
def surviving {u : RootMaps G R} {B T : Subgroup G} {w : G}
    (c : Chart u B T w) (positive levi : R → Bool) : List R :=
  c.roots.filter fun r => !(positive (c.invAct r) || levi (c.invAct r))

abbrev CGL (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.GeneralLinearGroup ι ℂ

theorem main : ∀ {G R ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (u : RootMaps G R) (B Bminus T Q : Subgroup G) (w v : G)
    (c : Chart u B T w) (e : Chart u Bminus T v) (positive levi : R → Bool)
    (ρ : G →* CGL ι) (block : ι → ℕ), Function.Injective ρ → T ≤ Q →
    (∀ r, (u r).range ≤ Q ↔ (positive r || levi r) = true) →
    (∀ g, g ∈ Q ↔ ∀ i j, block j < block i → (ρ g).val i j = 0) →
    let A := fun z => word u (surviving c positive levi) z * w
    let D := fun y => word u (surviving e positive levi) y * v
    cell B Q w = {x | ∃ z, (QuotientGroup.mk (A z) : G ⧸ Q) = x} ∧
    cell B Q w ∩ cell Bminus Q v = {x | ∃ z y,
      (QuotientGroup.mk (A z) : G ⧸ Q) = x ∧ ∀ i j, block j < block i →
        (∑ k, ((ρ (D y))⁻¹).val i k * (ρ (A z)).val k j) = 0} := by sorry
end OMA.S_mo_195456
