import Mathlib

/-! Source: https://mathoverflow.net/questions/507683 -/

namespace OMA.S_mo_507683

def wordSizes {G : Type} [Group G] (S : Finset G) (g : G) : Set ℕ :=
  {n | ∃ w : List G, (∀ x ∈ w, x ∈ S) ∧ w.prod = g ∧ w.length = n}

noncomputable def wordLength {G : Type} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf (wordSizes S g)

def leftCoset {G : Type} [Group G] (H : Subgroup G) (g : G) : Set G :=
  {x | g⁻¹ * x ∈ H}

def doubleCoset {G : Type} [Group G] (H : Subgroup G) (g : G) : Set G :=
  {x | ∃ a ∈ H, ∃ b ∈ H, a * g * b = x}

def Hecke {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ g, (leftCoset H '' doubleCoset H g).Finite

def shortest {G : Type} [Group G] (S : Finset G) (H : Subgroup G) (g : G) : Set G :=
  {x | x ∈ doubleCoset H g ∧ ∀ y ∈ leftCoset H x, wordLength S x ≤ wordLength S y}

/-- The displacement is bounded for every choice of a shortest representative
of each left coset. The supremum includes all ties between shortest representatives. -/
noncomputable def displacement {G : Type} [Group G] (S : Finset G) (H : Subgroup G)
    (g : G) : ℕ :=
  sSup ((fun x => wordLength S (x⁻¹ * g)) '' shortest S H g)

noncomputable def growth {G : Type} [Group G] (S : Finset G) (H : Subgroup G)
    (n : ℕ) : ℕ :=
  sSup (displacement S H '' {g | wordLength S g = n})

theorem main : ∃ (G : Type) (grp : Group G), letI := grp
    Countable G ∧ ∃ (S : Finset G) (H : Subgroup G),
      (∀ g ∈ S, g⁻¹ ∈ S) ∧ (∀ g, (wordSizes S g).Nonempty) ∧ Hecke H ∧
      ∃ C d : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → growth S H n ≤ C * (n + 1) ^ d := by sorry

end OMA.S_mo_507683
