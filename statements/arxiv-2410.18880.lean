import Mathlib

/-!
# Can we spot a fake?

Source: https://arxiv.org/abs/2410.18880, Mendelson–Paouris–Vershynin, §5.5.
Credit: @marcusbuffett

The conjectured comparison is the universal lower bound for the detectability
radius by a positive constant times the focused Gaussian width. The other
direction is Theorem 5.3. The extended nonnegative reals express both quantities,
including unbounded sets, without assigning a finite value to an infinite width
or radius. On origin-symmetric sets, the support function equals the supremum
of the absolute inner products.
-/

namespace OMA.S_arxiv_2410_18880

open MeasureTheory ProbabilityTheory
open scoped ENNReal

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def gauss (n : ℕ) : Measure (Vec n) :=
  Measure.pi fun _ => gaussianReal 0 1

def dot {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i

def Symmetric {n : ℕ} (T : Set (Vec n)) : Prop :=
  ∀ ⦃t⦄, t ∈ T → -t ∈ T

def detectable {n : ℕ} (T : Set (Vec n)) (r : ℝ) : Prop :=
  ∃ A : Set (Vec n), MeasurableSet A ∧
    ENNReal.ofReal (9 / 10 : ℝ) ≤ gauss n A ∧
    gauss n {x | ∃ t ∈ T, x + r • t ∈ A} ≤ ENNReal.ofReal (1 / 10 : ℝ)

noncomputable def radius {n : ℕ} (T : Set (Vec n)) : ℝ≥0∞ :=
  ⨆ r : {r : ℝ // 0 < r ∧ ¬detectable T r}, ENNReal.ofReal r.val

noncomputable def width {n : ℕ} (S : Set (Vec n)) : ℝ≥0∞ :=
  ∫⁻ x, ⨆ s : S, ENNReal.ofReal |dot x s.val| ∂gauss n

noncomputable def focusedWidth {n : ℕ} (T : Set (Vec n)) : ℝ≥0∞ :=
  ⨅ S : {S : Set (Vec n) // Symmetric S ∧ ∀ t ∈ T, ∃ s ∈ S, 1 ≤ dot t s},
    width S.val

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (T : Set (Vec n)), Symmetric T →
      ENNReal.ofReal c * focusedWidth T ≤ radius T := by
  sorry

end OMA.S_arxiv_2410_18880
