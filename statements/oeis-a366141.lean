import Mathlib

/-!
# OEIS A366141: Boolean relation matrices with constant Frobenius blocks

Source: https://oeis.org/A366141

Credit: @max-otc

Claim: for each fixed k, T(n,k)/T(n,n-k) tends to 1 as n tends to infinity.
Conventions: an n×n Boolean matrix is `Fin n → Fin n → Bool`. The diagonal blocks of the Frobenius normal form are the strongly connected components (mutual reachability, including singleton components). The matrix is admissible when every block (component × component) is constant. T(n,k) counts admissible matrices with exactly k diagonal blocks equal to 1. Each such block is counted once, via the least index of its component having a 1 on the diagonal.
-/

namespace OMA.S_oeis_a366141

/-- Reachability in the digraph of the matrix `r` (reflexive-transitive closure). -/
def Reach {n : ℕ} (r : Fin n → Fin n → Bool) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => r a b = true) i j

/-- Same strongly connected component. -/
def SameComp {n : ℕ} (r : Fin n → Fin n → Bool) (i j : Fin n) : Prop :=
  Reach r i j ∧ Reach r j i

/-- All blocks of the Frobenius normal form (all component pairs) are constant (0-blocks or 1-blocks). -/
def Ok {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  ∀ i j i' j' : Fin n, SameComp r i i' → SameComp r j j' → r i j = r i' j'

/-- Number of diagonal 1-blocks: components with a 1 on the diagonal, counted by least element. -/
noncomputable def numOnes {n : ℕ} (r : Fin n → Fin n → Bool) : ℕ :=
  Set.ncard {i : Fin n | r i i = true ∧ ∀ j, SameComp r i j → i ≤ j}

/-- T(n,k) as in A366141. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {r : Fin n → Fin n → Bool | Ok r ∧ numOnes r = k}

theorem main : ∀ k : ℕ, Filter.Tendsto (fun n : ℕ => (T n k : ℝ) / (T n (n - k) : ℝ))
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a366141
