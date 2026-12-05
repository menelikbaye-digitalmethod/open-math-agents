import Mathlib

/-! # What is the definition of a discharge rule?
Source: https://mathoverflow.net/questions/96494

A local pattern formulation for vertex discharging: a rule consists of a
finite connected configuration with a marked oriented edge, local tests
(e.g. degree bounds or charge conditions), and an amount. At each matching
occurrence, send the stated amount from the marked tail to the marked head.
Here occurrences are labelled embeddings; the matching convention is thus
part of the definition. Different rules can be applied additively.
-/
namespace OMA.S_mo_96494

structure Rule (P : Type*) [Fintype P] where
  pattern : SimpleGraph P
  connected : pattern.Connected
  tail : P
  head : P
  edge : pattern.Adj tail head
  test : (P → ℕ) → (P → ℝ) → Prop
  amount : ℝ
  nonneg : 0 ≤ amount

variable {P V : Type*} [Fintype P] [Fintype V]

/-- Match the induced pattern and test degrees and initial charges of its vertices. -/
noncomputable def IsMatch (r : Rule P) (G : SimpleGraph V) (c : V → ℝ) (f : P → V) : Prop := by
  classical
  exact Function.Injective f ∧ (∀ i j, r.pattern.Adj i j ↔ G.Adj (f i) (f j)) ∧
    r.test (fun i => G.degree (f i)) (fun i => c (f i))

noncomputable def occurrences (r : Rule P) (G : SimpleGraph V) (c : V → ℝ) : Finset (P → V) := by
  classical
  exact Finset.univ.filter (IsMatch r G c)

noncomputable def afterRule (r : Rule P) (G : SimpleGraph V) (c : V → ℝ) (v : V) : ℝ := by
  classical
  exact c v + ∑ f ∈ occurrences r G c,
    ((if v = f r.head then r.amount else 0) - (if v = f r.tail then r.amount else 0))

/-- Firing at all matching occurrences simultaneously conserves total charge. -/
theorem main : ∀ (P V : Type*) [Fintype P] [Fintype V] (r : Rule P) (G : SimpleGraph V) (c : V → ℝ),
    (∑ v, afterRule r G c v) = ∑ v, c v := by sorry

end OMA.S_mo_96494
