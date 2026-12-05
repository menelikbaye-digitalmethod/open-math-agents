import Mathlib

/-!
# Uniform cycle removal from a complete graph

Source: https://mathoverflow.net/questions/160481
Credit: @romechenko

Cycles are counted by their edge sets, so a rotation or a reversal
has no effect on their sampling weight. The stopping-time distribution
and terminal component statistics are finite recurrences. Degree parity
forces an edgeless outcome when the initial number of vertices is odd.
-/

open scoped BigOperators

namespace OMA.S_mo_160481

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def edge {n : ℕ} (a b : Fin n) : Fin n × Fin n := (min a b, max a b)

def complete (n : ℕ) : Edges n :=
  Finset.univ.filter fun e => e.1 < e.2

def successor {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def cycles {n : ℕ} (G : Edges n) : Finset (Edges n) := by
  classical
  exact G.powerset.filter fun C =>
    ∃ k : ℕ, 3 ≤ k ∧ ∃ c : Fin k → Fin n, Function.Injective c ∧
      C = Finset.univ.image (fun i => edge (c i) (c (successor i)))

noncomputable def transition {n : ℕ} (G H : Edges n) : ℚ :=
  let choices := cycles G
  if choices = ∅ then if H = G then 1 else 0
  else ((choices.filter fun C => H = G \ C).card : ℚ) / choices.card

noncomputable def average {n : ℕ} (statistic : Edges n → ℚ) : ℕ → Edges n → ℚ
  | 0, G => statistic G
  | t + 1, G =>
    let choices := cycles G
    if choices = ∅ then statistic G
    else (∑ C ∈ choices, average statistic t (G \ C)) / choices.card

noncomputable def pathWeight {n t : ℕ} (G : Edges n) (p : Fin (t + 1) → Edges n) : ℚ :=
  if p 0 = G then ∏ i : Fin t, transition (p i.castSucc) (p i.succ) else 0

def degree {n : ℕ} (G : Edges n) (v : Fin n) : ℕ :=
  (G.filter fun e => e.1 = v ∨ e.2 = v).card

def reachable {n : ℕ} (G : Edges n) (a b : Fin n) : Prop :=
  Relation.ReflTransGen (fun u v => edge u v ∈ G) a b

noncomputable def componentSize {n : ℕ} (G : Edges n) (v : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (reachable G v)).card

noncomputable def components {n : ℕ} (G : Edges n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin n => ∀ w, reachable G v w → v ≤ w)).card

theorem main :
    (∀ (n t : ℕ) (statistic : Edges n → ℚ),
      average statistic t (complete n) =
        ∑ p : Fin (t + 1) → Edges n, pathWeight (complete n) p * statistic (p (Fin.last t))) ∧
    (∀ (n : ℕ) (p : Fin (n.choose 2 / 3 + 1) → Edges n),
      let t := n.choose 2 / 3
      let H := p (Fin.last t)
      0 < pathWeight (complete n) p →
        cycles H = ∅ ∧
        (∀ v, degree H v % 2 = (n - 1) % 2) ∧
        components H = n - H.card ∧
        (Odd n → H = ∅) ∧
        (Even n → ∀ v, Even (componentSize H v))) := by
  sorry

end OMA.S_mo_160481
