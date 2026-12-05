import Mathlib

/-!
# The top two prime divisors conditioned on a prime near the fourth root
Source: https://mathoverflow.net/questions/334159
Credit: @RGerhardt-Pressmind.
-/
namespace OMA.S_mo_334159

open Filter Topology MeasureTheory
noncomputable def prob (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 2 X).filter P).card : ℝ)
noncomputable def size (n p : ℕ) : ℝ := Real.log p / Real.log n
def mid (ε x : ℝ) : Prop := (1 : ℝ)/4-ε < x ∧ x < 1/4+ε
def hits (ε : ℝ) (n : ℕ) : Prop := ∃ p ∈ n.primeFactors, mid ε (size n p)
noncomputable def cutoff (s t : ℝ) (n : ℕ) : Prop :=
  (∀ p ∈ n.primeFactors, size n p ≤ s) ∧
  ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, t < size n p → t < size n q → p=q
/-- The first k coordinates of the uniform stick-breaking construction. -/
noncomputable def piece {k : ℕ} (u : Fin k → ℝ) (i : Fin k) : ℝ :=
  u i * ∏ j ∈ Finset.Iio i, (1-u j)
noncomputable def mass (k : ℕ) (P : (Fin k → ℝ) → Prop) : ℝ :=
  (volume {u : Fin k → ℝ | (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) ∧ P (piece u)}).toReal
def pcuts {k : ℕ} (s t : ℝ) (v : Fin k → ℝ) : Prop :=
  (∀ i, v i ≤ s) ∧ ∀ i j, t < v i → t < v j → i=j
def phits {k : ℕ} (ε : ℝ) (v : Fin k → ℝ) : Prop := ∃ i, mid ε (v i)
noncomputable def sample (sf : Bool) (n : ℕ) : Prop := sf = true → Squarefree n
theorem main : ∀ ε s t : ℝ, 0 < ε → ε < 1/4 → 0 < s → 0 < t →
  ∃ A B D : ℝ, 0 < D ∧
    Tendsto (fun k => mass k (pcuts s t)) atTop (𝓝 A) ∧
    Tendsto (fun k => mass k (fun v => pcuts s t v ∧ phits ε v)) atTop (𝓝 B) ∧
    Tendsto (fun k => mass k (phits ε)) atTop (𝓝 D) ∧
    ∀ sf : Bool,
      Tendsto (fun X => prob (fun n => sample sf n ∧ cutoff s t n) X /
        prob (sample sf) X) atTop (𝓝 A) ∧
      Tendsto (fun X => prob (fun n => sample sf n ∧ cutoff s t n ∧ hits ε n) X /
        prob (fun n => sample sf n ∧ hits ε n) X) atTop (𝓝 (B/D)) := by
  sorry

end OMA.S_mo_334159
