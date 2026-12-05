import Mathlib

/-!
# Simultaneously avoiding translation-invariant three-variable equations
Source: https://mathoverflow.net/questions/369240.

Over a finite field, divide by the coefficient of the third variable to
normalize each nondegenerate equation as z = (1-t)x + ty, with t ≠ 0,1.
The formulas concern solutions to each equation separately. The alternating
sum counts admissible k-subsets exactly from unions of forbidden triples,
so its positivity determines the exact maximum cardinality. A second result
shows why increasing the number of projectively distinct equations alone
need not yield a stronger bound, even in arbitrarily high dimension.
-/

namespace OMA.S_mo_369240

open scoped Classical
noncomputable section

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev Point (F : Type) (n : ℕ) := Fin n → F

def third {F : Type} [Field F] {n : ℕ} (t : F) (x y : Point F n) : Point F n :=
  fun i => (1 - t) * x i + t * y i

def avoids {F : Type} [Field F] {n : ℕ} (T : Finset F) (S : Finset (Point F n)) : Prop :=
  ∀ t ∈ T, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → third t x y ∉ S

def edges {F : Type} [Field F] [Fintype F] (n : ℕ) (T : Finset F) :
    Finset (Finset (Point F n)) :=
  T.biUnion fun t => Finset.univ.biUnion fun x : Point F n =>
    (Finset.univ.erase x).image fun y => {x, y, third t x y}

def exactCount {F : Type} [Field F] [Fintype F] (n k : ℕ) (T : Finset F) : ℤ :=
  ∑ U ∈ (edges n T).powerset, (-1 : ℤ) ^ U.card *
    (let used := (U.biUnion id).card
     if used ≤ k then (((Fintype.card F ^ n - used).choose (k - used) : ℕ) : ℤ) else 0)

/-- Existence at each cardinality, and six distinct normalized equations
over F₁₁ giving exactly the same admissible sets as one equation. -/
theorem main : (∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (T : Finset F),
    0 ∉ T → 1 ∉ T →
    ((∃ S : Finset (Point F n), S.card = k ∧ avoids T S) ↔ 0 < exactCount n k T)) ∧
  (∀ (n : ℕ) (S : Finset (Point (ZMod 11) n)),
    avoids ({3,4,5,7,8,9} : Finset (ZMod 11)) S ↔ avoids {3} S) := by
  sorry

end

end OMA.S_mo_369240
