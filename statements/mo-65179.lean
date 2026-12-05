import Mathlib

/-!
# Length of the maximum-mean cycle in a Gaussian complete digraph

Source: https://mathoverflow.net/questions/65179
Credit: @evstki

The independent normals are indexed by unordered pairs. Negating the value gives
the reverse orientation. Cycles are simple and directed. Rotating the list of
vertices preserves its value; reversing it generally changes the value.
The source asks for probabilities, particularly for fixed k and for even n with
k = n/2. It proposes no limiting value. Below the finite-n answer is specified
by an explicit sequence of rational counts using only integer comparisons, and
the two large-n questions by their proposed limits.
-/

namespace OMA.S_mo_65179

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def weight {n : ℕ} {R : Type} [Zero R] [Neg R]
    (w : Edge n → R) (i j : Fin n) : R :=
  if h : i < j then w ⟨(i,j), h⟩
  else if h : j < i then -w ⟨(j,i), h⟩ else 0

def cycleSum {n k : ℕ} {R : Type} [AddCommMonoid R] [Neg R]
    (w : Edge n → R) (c : Fin k ↪ Fin n) : R :=
  ∑ i, weight w (c i) (c (finRotate k i))

/-- Cross multiplication compares means without rounding. -/
def wins {n k : ℕ} {R : Type} [AddCommMonoid R] [Neg R] [LE R]
    (w : Edge n → R) (c : Fin k ↪ Fin n) : Prop :=
  ∀ j, 3 ≤ j → j ≤ n → ∀ d : Fin j ↪ Fin n,
    k • cycleSum w d ≤ j • cycleSum w c

noncomputable def probability (n k : ℕ) : ℝ :=
  (Measure.pi (fun _ : Edge n => gaussianReal 0 1)).real
    {w | 3 ≤ k ∧ ∃ c : Fin k ↪ Fin n, wins w c}

def gridWeight {n m : ℕ} (v : Edge n → Fin (2*m+1)) (e : Edge n) : ℤ :=
  (v e : ℕ) - (m : ℤ)

/-- Integer points of the radius-m Euclidean ball. -/
def ball (n m : ℕ) : Finset (Edge n → Fin (2*m+1)) :=
  Finset.univ.filter (fun v => ∑ e, (gridWeight v e)^2 ≤ (m : ℤ)^2)

/-- Follow vertices 0,1,...,k-1 and return to 0. -/
def canonical {n k : ℕ} (h : k ≤ n) : Fin k ↪ Fin n :=
  ⟨Fin.castLE h, fun _ _ eq => Fin.ext (congrArg (fun i : Fin n => i.val) eq)⟩

noncomputable def approximation (n k m : ℕ) (h : k ≤ n) : ℝ := by
  classical
  let pts := ball n m
  let good := pts.filter fun v => wins (gridWeight v) (canonical h)
  exact ((n.choose k * (k-1).factorial : ℕ) : ℝ) * good.card / pts.card

theorem main :
    (∀ n k (hk : 3 ≤ k) (hn : k ≤ n),
      Tendsto (fun m => approximation n k m hn) atTop (𝓝 (probability n k))) ∧
    (∀ k, 3 ≤ k → Tendsto (fun n => probability n k) atTop (𝓝 0)) ∧
    Tendsto (fun k => probability (2*k) k) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_65179
