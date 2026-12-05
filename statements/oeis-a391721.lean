import Mathlib

/-!
# Restricted size Ramsey numbers r*(P_3, C_n) (OEIS A391721)

Source: https://oeis.org/A391721
Credit: @max-otc

Claim (Cyman and Dzido conjecture): a(n) = 2n - 2 for all n ≥ 10, where a(n) = r*(P_3, C_n) is the
least number of edges of a spanning subgraph F of K_r, r = R(P_3, C_n), such that every red/blue
coloring of the edges of F has a red P_3 or a blue C_n.
Conventions: offset n ≥ 3; P_3 is the path on 3 vertices; the Ramsey number R is defined as the least
N such that K_N arrows (P_3, C_n); F ranges over simple graphs on Fin r.
-/

namespace OMA.S_oeis_a391721

/-- A graph contains a path on 3 vertices (a vertex with two distinct neighbours). -/
def HasP3 {V : Type} (R : SimpleGraph V) : Prop :=
  ∃ v a b : V, a ≠ b ∧ R.Adj v a ∧ R.Adj v b

/-- A graph contains a cycle of length n (as a not necessarily induced subgraph). -/
def HasCycle {V : Type} (n : ℕ) (B : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Set.InjOn f (Set.Iio n) ∧ ∀ i < n, B.Adj (f i) (f ((i + 1) % n))

/-- F arrows (P_3, C_n): every red subgraph R of F has a red P_3 or F minus R has a blue C_n. -/
def Arrows {V : Type} (F : SimpleGraph V) (n : ℕ) : Prop :=
  ∀ R : SimpleGraph V, R ≤ F → HasP3 R ∨ HasCycle n (F \ R)

/-- The Ramsey number R(P_3, C_n). -/
noncomputable def ramsey (n : ℕ) : ℕ :=
  sInf {N : ℕ | Arrows (⊤ : SimpleGraph (Fin N)) n}

/-- The restricted size Ramsey number r*(P_3, C_n). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : SimpleGraph (Fin (ramsey n)), F.edgeSet.ncard = m ∧ Arrows F n}

theorem main : ∀ n : ℕ, 10 ≤ n → a n = 2 * n - 2 := by
  sorry

end OMA.S_oeis_a391721
