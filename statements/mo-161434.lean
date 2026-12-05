import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE

/-!
# Computable presentations of orders of isolated paths

Source: https://mathoverflow.net/questions/161434
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

A PAC tree is a computable binary tree without dead ends whose infinite paths are all
computable. The first question asks whether its isolated paths in lexicographic order
have a computable presentation. A computable subset of the natural numbers as the
presentation domain allows for finite orders as well.
-/

namespace OMA.S_mo_161434

/-- A finite word is an initial segment of the infinite binary sequence. -/
def Extends (p : ℕ → Bool) (w : List Bool) : Prop :=
  ∀ i : Fin w.length, w[i] = p i

def IsPath (T : Set (List Bool)) (p : ℕ → Bool) : Prop :=
  ∀ n : ℕ, List.ofFn (fun i : Fin n => p i) ∈ T

def IsPAC (T : Set (List Bool)) : Prop :=
  ComputablePred (fun w => w ∈ T) ∧
  (∀ w v : List Bool, w <+: v → v ∈ T → w ∈ T) ∧
  (∀ w ∈ T, ∃ b : Bool, w ++ [b] ∈ T) ∧
  ∀ p : ℕ → Bool, IsPath T p → Computable p

/-- An isolated path is the unique path extending some finite prefix. -/
def IsIsolatedPath (T : Set (List Bool)) (p : ℕ → Bool) : Prop :=
  IsPath T p ∧ ∃ w : List Bool, Extends p w ∧
    ∀ q : ℕ → Bool, IsPath T q → Extends q w → q = p

def LexLess (p q : ℕ → Bool) : Prop :=
  ∃ n : ℕ, (∀ i < n, p i = q i) ∧ p n = false ∧ q n = true

theorem main : ∀ T : Set (List Bool), IsPAC T →
    ∃ (D : Set ℕ) (less : ℕ × ℕ → Prop),
      ComputablePred (fun n => n ∈ D) ∧ ComputablePred less ∧
      ∃ e : {p : ℕ → Bool // IsIsolatedPath T p} ≃ D,
        ∀ p q, LexLess p.val q.val ↔ less ((e p).val, (e q).val) := by
  sorry

end OMA.S_mo_161434
