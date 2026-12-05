import Mathlib

/-!
# Sum capacity of a very weak interference channel

Source: https://math.stackexchange.com/questions/4690736
Credit: @romechenko

The post identifies the Han–Kobayashi sum rate with the maximum sum of
the two mutual informations over product input distributions. For the
capacity side we use Ahlswede's multiletter characterization
(https://www.math.uni-bielefeld.de/ahlswede/homepage/public/18.pdf):
take the supremum of that rate per use over product laws on input
blocks of all positive lengths. The two input blocks are independent
of each other, and each may have dependent coordinates.
All rates use natural logarithms.
-/

namespace OMA.S_mse_4690736

open scoped BigOperators

def IsLaw {A : Type*} [Fintype A] (p : A → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

noncomputable def pushMass {Ω A : Type*} [Fintype Ω]
    (p : Ω → ℝ) (a : Ω → A) (x : A) : ℝ := by
  classical
  exact ∑ w, if a w = x then p w else 0

noncomputable def entropy {Ω A : Type*} [Fintype Ω] [Fintype A]
    (p : Ω → ℝ) (a : Ω → A) : ℝ :=
  -∑ x, pushMass p a x * Real.log (pushMass p a x)

noncomputable def mutualInfo {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (p : Ω → ℝ) (a : Ω → A) (b : Ω → B) : ℝ :=
  entropy p a + entropy p b - entropy p (fun w => (a w, b w))

noncomputable def mutualInfoGiven {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (p : Ω → ℝ) (a : Ω → A) (b : Ω → B) (c : Ω → C) : ℝ :=
  entropy p (fun w => (a w, c w)) + entropy p (fun w => (b w, c w)) -
    entropy p c - entropy p (fun w => (a w, b w, c w))

abbrev Channel (X₁ X₂ Y₁ Y₂ : Type*) := X₁ × X₂ → Y₁ × Y₂ → ℝ

variable {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]

def IsChannel (W : Channel X₁ X₂ Y₁ Y₂) : Prop :=
  ∀ x, IsLaw (W x)

def swapUsers (W : Channel X₁ X₂ Y₁ Y₂) : Channel X₂ X₁ Y₂ Y₁ :=
  fun x y => W (x.2, x.1) (y.2, y.1)

/-- The first of the two very-weak-interference inequalities. Swapping the
users gives the second inequality. -/
def WeakInDirection (W : Channel X₁ X₂ Y₁ Y₂) : Prop :=
  ∀ (m : ℕ) (p : Fin m × X₁ → ℝ) (q : X₂ → ℝ), IsLaw p → IsLaw q →
    let law : (Fin m × X₁) × (X₂ × (Y₁ × Y₂)) → ℝ :=
      fun z => p z.1 * q z.2.1 * W (z.1.2, z.2.1) z.2.2
    mutualInfoGiven law (fun z => z.1.1) (fun z => z.2.2.2) (fun z => z.2.1) ≤
      mutualInfo law (fun z => z.1.1) (fun z => z.2.2.1)

noncomputable def rateSum (W : Channel X₁ X₂ Y₁ Y₂) (p : X₁ → ℝ) (q : X₂ → ℝ) : ℝ :=
  let law : (X₁ × X₂) × (Y₁ × Y₂) → ℝ := fun z => p z.1.1 * q z.1.2 * W z.1 z.2
  mutualInfo law (fun z => z.1.1) (fun z => z.2.1) +
    mutualInfo law (fun z => z.1.2) (fun z => z.2.2)

def blockChannel (W : Channel X₁ X₂ Y₁ Y₂) (n : ℕ) :
    Channel (Fin n → X₁) (Fin n → X₂) (Fin n → Y₁) (Fin n → Y₂) :=
  fun x y => ∏ i : Fin n, W (x.1 i, x.2 i) (y.1 i, y.2 i)

noncomputable def hanKobayashiSum (W : Channel X₁ X₂ Y₁ Y₂) : ℝ :=
  sSup {r | ∃ (p : X₁ → ℝ) (q : X₂ → ℝ), IsLaw p ∧ IsLaw q ∧ r = rateSum W p q}

noncomputable def sumCapacity (W : Channel X₁ X₂ Y₁ Y₂) : ℝ :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ ∃ (p : (Fin n → X₁) → ℝ) (q : (Fin n → X₂) → ℝ),
    IsLaw p ∧ IsLaw q ∧ r = rateSum (blockChannel W n) p q / (n : ℝ)}

theorem main :
    ∀ (X₁ X₂ Y₁ Y₂ : Type)
      [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
      [Nonempty X₁] [Nonempty X₂] [Nonempty Y₁] [Nonempty Y₂],
      ∀ W : Channel X₁ X₂ Y₁ Y₂,
        IsChannel W → WeakInDirection W → WeakInDirection (swapUsers W) →
        hanKobayashiSum W = sumCapacity W := by
  sorry

end OMA.S_mse_4690736
