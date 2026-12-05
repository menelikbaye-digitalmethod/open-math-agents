import Mathlib

/-!
# Directed Borodin–Kostochka conjectures

Source: https://arxiv.org/html/2507.10266, Conjectures 7 and 11.
The degree bound in Conjecture 7 is written after squaring. A color
class must contain no directed cycle, including a cycle of length two.
A biclique here has both directed arcs between every pair of vertices.
-/

namespace OMA.S_arxiv_2507_10266

abbrev Digraph (n : ℕ) := Fin n → Fin n → Prop

noncomputable def outDegree {n : ℕ} (D : Digraph n) (v : Fin n) : ℕ :=
  {w | D v w}.ncard

noncomputable def inDegree {n : ℕ} (D : Digraph n) (v : Fin n) : ℕ :=
  {w | D w v}.ncard

def next {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def IsCycle {n m : ℕ} (D : Digraph n) (e : Fin m ↪ Fin n) : Prop :=
  ∀ i, D (e i) (e (next i))

def DiColorable {n : ℕ} (D : Digraph n) (k : ℕ) : Prop :=
  ∃ f : Fin n → Fin k, ∀ m : ℕ, 2 ≤ m →
    ∀ e : Fin m ↪ Fin n, IsCycle D e → ∃ i j, f (e i) ≠ f (e j)

def IsBiclique {n m : ℕ} (D : Digraph n) (e : Fin m ↪ Fin n) : Prop :=
  ∀ i j, i ≠ j → D (e i) (e j)

def ContainsObstruction {n : ℕ} (D : Digraph n) (Δ : ℕ) : Prop :=
  ∃ (e : Fin (Δ - 2) ↪ Fin n) (c : Fin 3 ↪ Fin n),
    IsBiclique D e ∧ IsCycle D c ∧
      ∀ i j, e i ≠ c j ∧ D (e i) (c j) ∧ D (c j) (e i)

theorem main :
    ∀ (n Δ : ℕ) (D : Digraph n), (∀ v, ¬ D v v) → 9 ≤ Δ →
      (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
      ¬ ContainsObstruction D Δ →
      ((∀ v, inDegree D v * outDegree D v ≤ Δ ^ 2) →
        DiColorable D (Δ - 1)) ∧
      ((∀ v, outDegree D v ≤ Δ) → (∃ v, outDegree D v = Δ) →
        DiColorable D (Δ - 1)) := by
  sorry

end OMA.S_arxiv_2507_10266
