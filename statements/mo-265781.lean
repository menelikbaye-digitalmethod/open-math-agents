import Mathlib

/-!
# Mixing of simple random walk at polynomial expected degree

Source: https://mathoverflow.net/questions/265781
Spectral reference: Hoffman, Kahle and Paquette, https://arxiv.org/abs/1201.0425

Sample the unordered pairs of vertices independently with probability
p = n^(a - 1). After k steps the worst-start total variation distance
tends to zero in probability if a k > 1, and it tends to one if a k < 1.
The upper bound uses the O((n p)^(-1/2)) nontrivial eigenvalue bound.
For the lower bound the support after k steps has at most (max degree)^k
vertices, each with stationary mass O(1/n) with high probability.
-/

namespace OMA.S_mo_265781

abbrev Edge (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}
abbrev Sample (n : ℕ) := Edge n → Bool

def adjacent {n : ℕ} (G : Sample n) (i j : Fin n) : Bool :=
  if h : i < j then G ⟨(i, j), h⟩
  else if h : j < i then G ⟨(j, i), h⟩ else false

def degree {n : ℕ} (G : Sample n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => adjacent G i j = true)).card

noncomputable def walk {n : ℕ} (G : Sample n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if degree G i = 0 then
      if i = j then 1 else 0
    else if adjacent G i j then (degree G i : ℝ)⁻¹ else 0

noncomputable def stationary {n : ℕ} (G : Sample n) (j : Fin n) : ℝ :=
  (degree G j : ℝ) / (∑ i : Fin n, (degree G i : ℝ))

noncomputable def distance {n : ℕ} (G : Sample n) (k : ℕ) (i : Fin n) : ℝ :=
  (∑ j : Fin n, |(walk G ^ k) i j - stationary G j|) / 2

noncomputable def probability (n : ℕ) (p : ℝ) (event : Sample n → Prop) : ℝ := by
  classical
  exact ∑ G : Sample n,
    (if event G then (∏ e : Edge n, (if G e then p else 1 - p)) else 0)

theorem main :
    ∀ (a : ℝ), 0 < a → a < 1 → ∀ (k : ℕ) (ε : ℝ), 0 < ε →
      (1 < a * (k : ℝ) →
        Filter.Tendsto
          (fun n : ℕ => probability n ((n : ℝ) ^ (a - 1))
            (fun G => ∀ i : Fin n, 0 < degree G i ∧ distance G k i < ε))
          Filter.atTop (nhds 1)) ∧
      (a * (k : ℝ) < 1 →
        Filter.Tendsto
          (fun n : ℕ => probability n ((n : ℝ) ^ (a - 1))
            (fun G => ∀ i : Fin n, 0 < degree G i ∧ 1 - ε < distance G k i))
          Filter.atTop (nhds 1)) := by
  sorry

end OMA.S_mo_265781
