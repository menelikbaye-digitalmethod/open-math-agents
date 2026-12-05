import Mathlib

/-!
# Minimum total Euclidean spoke length for a strict planar hub

Source: https://mathoverflow.net/questions/378752/
The original answer used angular range minima for pairs of rays. The sorted-slope
algorithm needs two prefix/suffix minima per possible middle ray and one
antipodal-pair candidate. The strict test includes the four-spoke degeneracy.
The eight-point cut concerns the union of spokes over all feasible hubs.
-/

namespace OMA.S_mo_378752

abbrev Point := ℝ × ℝ

def evaluate {V : Type*} (pt : V → Point) (c j : V) (a b : ℝ) : ℝ :=
  a * ((pt j).1 - (pt c).1) + b * ((pt j).2 - (pt c).2)

def SurroundsAt {V : Type*} (pt : V → Point) (c : V) (S : Finset V) : Prop :=
  ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → ∃ j ∈ S, 0 < evaluate pt c j a b

noncomputable def length {V : Type*} (pt : V → Point) (c j : V) : ℝ :=
  Real.sqrt (((pt j).1 - (pt c).1)^2 + ((pt j).2 - (pt c).2)^2)

noncomputable def cost {V : Type*} (pt : V → Point) (c : V) (S : Finset V) : ℝ :=
  ∑ j ∈ S, length pt c j

def UniqueOptimum {V : Type*} (pt : V → Point) (c : V) (S : Finset V) : Prop :=
  c ∉ S ∧ SurroundsAt pt c S ∧ ∀ T, c ∉ T → SurroundsAt pt c T →
    T = S ∨ cost pt c S < cost pt c T

noncomputable def ordinate {V : Type*} (pt : V → Point) (c j : V) : ℝ :=
  ((pt j).2 - (pt c).2) / ((pt j).1 - (pt c).1)

noncomputable def plusRays {V : Type*} (pt : V → Point) (c : V) (T : Finset V) : Finset ℝ :=
  (T.filter (fun j => (pt c).1 < (pt j).1)).image (ordinate pt c)

noncomputable def minusRays {V : Type*} (pt : V → Point) (c : V) (T : Finset V) : Finset ℝ :=
  (T.filter (fun j => (pt j).1 < (pt c).1)).image (ordinate pt c)

def Surrounds (P M : Finset ℝ) : Prop :=
  ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
    (∃ t ∈ P, 0 < a + b*t) ∨ (∃ t ∈ M, a + b*t < 0)

noncomputable def rayCost (wp wm : ℝ → ℝ) (P M : Finset ℝ) : ℝ :=
  (∑ x ∈ P, wp x) + ∑ x ∈ M, wm x

def BestEnds (S : Finset ℝ) (w : ℝ → ℝ) (y l r : ℝ) : Prop :=
  l ∈ S ∧ r ∈ S ∧ l < y ∧ y < r ∧
    (∀ x ∈ S, x < y → w l ≤ w x) ∧ (∀ x ∈ S, y < x → w r ≤ w x)

def BestLines (S : Finset ℝ) (w : ℝ → ℝ) (l r : ℝ) : Prop :=
  l ∈ S ∧ r ∈ S ∧ l < r ∧ ∀ x ∈ S, ∀ z ∈ S, x < z → w l + w r ≤ w x + w z

def Candidate (P M : Finset ℝ) (wp wm : ℝ → ℝ) (A B : Finset ℝ) : Prop :=
  (∃ y ∈ M, ∃ l r, BestEnds P wp y l r ∧ A = {l,r} ∧ B = {y}) ∨
  (∃ y ∈ P, ∃ l r, BestEnds M wm y l r ∧ A = {y} ∧ B = {l,r}) ∨
  (∃ l r, BestLines (P ∩ M) (fun x => wp x + wm x) l r ∧ A = {l,r} ∧ B = {l,r})

theorem main :
    (∀ (n : ℕ) (pt : Fin n → Point) (c : Fin n) (T : Finset (Fin n)),
      (∀ j ∈ T, (pt j).1 ≠ (pt c).1) →
      (SurroundsAt pt c T ↔ Surrounds (plusRays pt c T) (minusRays pt c T))) ∧
    (∀ (P M : Finset ℝ) (wp wm : ℝ → ℝ),
      (∀ x, 0 ≤ wp x) → (∀ x, 0 ≤ wm x) →
      ∀ (X Y : Finset ℝ), X ⊆ P → Y ⊆ M → Surrounds X Y →
        ∃ A B, Candidate P M wp wm A B ∧ Surrounds A B ∧
          rayCost wp wm A B ≤ rayCost wp wm X Y) ∧
    (∃ (pt : Fin 8 → Point) (S : Fin 8 → Finset (Fin 8)) (cut : Fin 8 → Bool),
      Function.Injective pt ∧
      (∀ c, UniqueOptimum pt c (S c) ∨ (S c = ∅ ∧ ∀ T, ¬SurroundsAt pt c T)) ∧
      (∀ c j, j ∈ S c → cut c = cut j) ∧
      (∃ c j, j ∈ S c ∧ cut c = true) ∧ (∃ c j, j ∈ S c ∧ cut c = false)) := by
  sorry

end OMA.S_mo_378752
