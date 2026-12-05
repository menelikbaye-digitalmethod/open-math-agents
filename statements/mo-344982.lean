import Mathlib

/-!
# Cross information versus Wasserstein distance
Source: https://mathoverflow.net/questions/344982
Credit: @laurilehtinen

The prompt allows arbitrary optimization families. Two finite families on the
integer line refute its implications. Their signed expectation differences
also realize the stated Wasserstein objectives. Information uses natural logs.
-/
namespace OMA.S_mo_344982

open Finset
noncomputable section

def mass {s k : ℕ} (x : Fin s → Fin k) (v : Fin k) : ℚ :=
  ((univ.filter fun i => x i = v).card : ℚ) / s

def likelihoodRatio {s a b : ℕ} (x : Fin s → Fin a) (y : Fin s → Fin b) (i : Fin s) : ℚ :=
  (((univ.filter fun j => x j = x i ∧ y j = y i).card : ℚ) / s) /
    (mass x (x i) * mass y (y i))

def information {s a b : ℕ} (x : Fin s → Fin a) (y : Fin s → Fin b) : ℝ :=
  (∑ i, Real.log (likelihoodRatio x y i : ℝ)) / s

def fair {s : ℕ} (x : Fin s → Fin 2) : Prop := ∀ v, mass x v = 1/2

def bit (i : Fin 8) : Fin 2 := ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

def mean {s k : ℕ} (x : Fin s → Fin k) : ℝ := (∑ i, (x i).val : ℝ) / s

def IsPlan {k : ℕ} (p q : Fin k → ℚ) (w : Fin k → Fin k → ℝ) : Prop :=
  (∀ i j, 0 ≤ w i j) ∧ (∀ i, ∑ j, w i j = (p i : ℝ)) ∧ (∀ j, ∑ i, w i j = (q j : ℝ))

def cost {k : ℕ} (w : Fin k → Fin k → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j * |(i.val : ℝ) - j.val|

/-- Minimum over all real couplings of the two integer-valued marginals. -/
def Wasserstein {k : ℕ} (p q : Fin k → ℚ) (d : ℝ) : Prop :=
  IsLeast {c | ∃ w, IsPlan p q w ∧ cost w = c} d

theorem main :
    (∀ {s a : ℕ}, 0 < s → ∀ (x : Fin s → Fin a) (y : Fin s → Fin 2),
      fair y → information x y ≤ Real.log 2) ∧
    (∀ i j, Nat.dist (bit i).val (bit j).val ≤ Nat.dist i.val j.val) ∧
    (∃ x y : Fin 16 → Fin 8,
      (∀ j, mass x j = 1/8 ∧ mass y j = 1/8) ∧ fair (bit ∘ x) ∧ fair (bit ∘ y) ∧
      information x (bit ∘ y) = Real.log 2 ∧ information y (bit ∘ x) = Real.log 2 ∧
      information x (bit ∘ x) = Real.log 2 ∧
      information x y = Real.log 4 ∧ information x x = Real.log 8 ∧
      information (bit ∘ x) (bit ∘ y) = 0 ∧ information (bit ∘ x) (bit ∘ x) = Real.log 2 ∧
      Wasserstein (mass x) (mass y) 0 ∧ mean (bit ∘ x) - mean (bit ∘ y) = 0) ∧
    (∃ x y₀ y₁ : Fin 4 → Fin 3,
      information x y₀ = 0 ∧ information x y₁ = Real.log 2 ∧
      Wasserstein (mass x) (mass y₀) 0 ∧ Wasserstein (mass x) (mass y₁) 1 ∧
      mean x - mean y₀ = 0 ∧ mean x - mean y₁ = 1) := by
  sorry

end
end OMA.S_mo_344982
