import Mathlib

namespace OMA.S_arxiv_2305_11749

abbrev Edges (n : ℕ) := Finset (Finset (Fin n))

def IsTripleSystem {n : ℕ} (E : Edges n) : Prop :=
  ∀ s ∈ E, s.card = 3

def Contains {m n : ℕ} (F : Edges m) (H : Edges n) : Prop :=
  ∃ e : Fin m ↪ Fin n, ∀ s ∈ F, s.map e ∈ H

def UniformlyDense {n : ℕ} (H : Edges n) (d μ : ℝ) : Prop := by
  classical
  exact ∀ U : Finset (Fin n),
    d * (U.card.choose 3 : ℝ) - μ * (n : ℝ) ^ 3 ≤
      ((H.filter (fun s => s ⊆ U)).card : ℝ)

noncomputable def UniformTuran {m : ℕ} (F : Edges m) : ℝ :=
  sSup {d : ℝ | d ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ μ : ℝ, 0 < μ → ∀ n₀ : ℕ,
    ∃ n ≥ n₀, ∃ H : Edges n, IsTripleSystem H ∧ ¬ Contains F H ∧ UniformlyDense H d μ}

def FitsTwoColors {m : ℕ} (F : Edges m) : Prop :=
  ∃ (e : Fin m ≃ Fin m) (χ : Fin m → Fin m → Bool),
    ∀ i j k : Fin m, i < j → j < k → ({e i, e j, e k} : Finset (Fin m)) ∈ F →
      χ i j = χ j k ∧ χ i j ≠ χ i k

inductive Color
  | red | blue | green | violet | cyan | black

def FitsSixColors {m : ℕ} (F : Edges m) : Prop :=
  ∃ (e : Fin m ≃ Fin m) (cut : Fin m) (χ : Fin m → Fin m → Color),
    ∀ i j k : Fin m, i < j → j < k → ({e i, e j, e k} : Finset (Fin m)) ∈ F →
      let colors := (χ i j, χ j k, χ i k)
      colors = (Color.blue, Color.violet, Color.red) ∨
      (k ≤ cut ∧ colors = (Color.green, Color.cyan, Color.blue)) ∨
      (j < cut ∧ cut < k ∧ colors = (Color.green, Color.black, Color.red))

/-- Theorem 1.4, the quarter-density criterion from the two source palettes. -/
theorem main :
    ∀ (m : ℕ) (F : Edges m), IsTripleSystem F → ¬ FitsTwoColors F → FitsSixColors F →
      UniformTuran F = (1 : ℝ) / 4 := by
  sorry

end OMA.S_arxiv_2305_11749
