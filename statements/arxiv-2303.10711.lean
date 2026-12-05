import Mathlib

/-! Tzouvaras, arXiv:2303.10711, Definition 4.1 and Question 4.7.
The sample space consists of all labeled structures of a finite relational
language on an n-element set, with uniform weight. -/
namespace OMA.S_arxiv_2303_10711
open FirstOrder Filter
open scoped Topology
noncomputable section
open scoped Classical

def signature {k : ℕ} (arity : Fin k → ℕ) : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun r => {i : Fin k // arity i = r}

abbrev Table {k : ℕ} (arity : Fin k → ℕ) (n : ℕ) :=
  (i : Fin k) → (Fin (arity i) → Fin n) → Bool

abbrev interpretation {k n} {a : Fin k → ℕ} (M : Table a n) :
    (signature a).Structure (Fin n) where
  funMap := fun f => nomatch f
  RelMap := fun r xs => M r.1 (fun j => xs (Fin.cast r.2 j)) = true

def extent {k n} {a : Fin k → ℕ} (φ : (signature a).Formula Unit) (M : Table a n) : ℕ :=
  letI := interpretation M
  ∑ x : Fin n, if φ.Realize (fun _ => x) then 1 else 0

def degree {k} {a : Fin k → ℕ} (φ : (signature a).Formula Unit) (n : ℕ) : ℝ :=
  (∑ M : Table a n, if n < 2 * extent φ M then (1 : ℝ) else 0) / Fintype.card (Table a n)

theorem main : ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, a i ≠ 1) →
    ∀ φ : (signature a).Formula Unit,
    Tendsto (degree φ) atTop (𝓝 0) ∨ Tendsto (degree φ) atTop (𝓝 1) := by sorry

end
end OMA.S_arxiv_2303_10711

