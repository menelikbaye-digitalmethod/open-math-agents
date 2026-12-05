import Mathlib

/-! MathOverflow 202896. Under the independent, identically distributed rows
of the question's expectation formula, the row distribution need not be
uniform. There are at most ℓ+1-k possible starts in each row. -/
namespace OMA.S_mo_202896

def windows {a l : ℕ} (k : ℕ) (s : Fin l → Fin a) : Finset (Fin k → Fin a) :=
  Finset.univ.image (fun j : Fin (l+1-k) => fun i : Fin k =>
    s ⟨j.val+i.val, by have := j.isLt; have := i.isLt; omega⟩)

noncomputable def occurrence {a l k : ℕ} (μ : (Fin l → Fin a) → ℝ)
    (w : Fin k → Fin a) : ℝ :=
  ∑ s, if w ∈ windows k s then μ s else 0

theorem main : ∀ (a l k r : ℕ) (μ : (Fin l → Fin a) → ℝ), 0 < a →
    (∀ s, 0 ≤ μ s) → (∑ s, μ s) = 1 →
    let N := (a : ℝ)^k
    let W := ((l+1-k : ℕ) : ℝ)
    (∑ w : Fin k → Fin a, (1 - (1-occurrence μ w)^r)) ≤
      N * (1 - (max 0 (1-W/N))^r) := by sorry

end OMA.S_mo_202896
