import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Erdős Problem 558

Source: https://www.erdosproblems.com/558 ([Er81c])
Credit: @ThomasRbr

## The problem

Let R_k(G) denote the minimal m such that if the edges of K_m are k-coloured then there is a
monochromatic copy of G. Determine R_k(K_{s,t}), where K_{s,t} is the complete bipartite graph with
s vertices in one component and t in the other.

The source page records: Chung and Graham [ChGr75] prove general lower and upper bounds and
determined R_k(K_{2,2}) = (1 + o(1)) k^2. Alon, Rónyai and Szabó [ARS99] proved
R_k(K_{3,3}) = (1 + o(1)) k^3, and that if s ≥ (t - 1)! + 1 then R_k(K_{s,t}) ≍ k^t.
This is #27 in Ramsey Theory in the graphs problem collection.

## Formalization notes

* A k-colouring of the edges of K_m is a map `c : Sym2 (Fin m) → Fin k`; its values on the
  diagonal (loops) play no role below.
* A monochromatic copy of K_{s,t} in colour i is a pair of disjoint vertex sets S, T with |S| = s,
  |T| = t such that every edge s(u, v) with u ∈ S, v ∈ T has colour i (a subgraph copy: edges
  inside S or inside T are unconstrained).
* `R k s t` is the least m for which every k-colouring of K_m has such a copy, as `sInf`. The first
  conjunct of `main` states that this least m exists for all k, s, t ≥ 1 (finite Ramsey theorem),
  so `R k s t` is not the junk value `sInf ∅ = 0`; the property is monotone in m.
* A brute-force check with this definition gives R_1(K_{2,2}) = 4, R_2(K_{1,2}) = 3 (= R(P_3, P_3)),
  R_2(K_{2,2}) = 6 (= R(C_4, C_4)) and R_k(K_{1,1}) = 2, the known values.
* The source asks to determine R_k(K_{s,t}), an open-ended question. As for other open-ended
  problems, `main` states the recorded asymptotic results, as k → ∞ with s, t fixed:
  R_k(K_{2,2}) ~ k^2 and R_k(K_{3,3}) ~ k^3 (`Asymptotics.IsEquivalent`), and R_k(K_{s,t}) ≍ k^t
  (`Asymptotics.IsTheta`) whenever t ≥ 1 and s ≥ (t - 1)! + 1. The explicit two-sided bounds of
  Chung and Graham are not stated, because the source does not give the range of s, t in which
  they hold (the upper bound (t - 1)(k + k^(1/s))^s fails for t = 1, for instance).
-/

namespace OMA.S_erdos_558

open Filter Asymptotics

/-- The colouring `c` has a monochromatic copy of K_{s,t}. -/
def HasMonoKst {m k : ℕ} (c : Sym2 (Fin m) → Fin k) (s t : ℕ) : Prop :=
  ∃ i : Fin k, ∃ S T : Finset (Fin m), Disjoint S T ∧ S.card = s ∧ T.card = t ∧
    ∀ u ∈ S, ∀ v ∈ T, c s(u, v) = i

/-- Every k-colouring of the edges of K_m has a monochromatic copy of K_{s,t}. -/
def Forces (k s t m : ℕ) : Prop :=
  ∀ c : Sym2 (Fin m) → Fin k, HasMonoKst c s t

/-- R_k(K_{s,t}): the least such m. -/
noncomputable def R (k s t : ℕ) : ℕ := sInf {m : ℕ | Forces k s t m}

theorem main :
    (∀ k s t : ℕ, 1 ≤ k → 1 ≤ s → 1 ≤ t → Forces k s t (R k s t)) ∧
    ((fun k : ℕ => (R k 2 2 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 2)) ∧
    ((fun k : ℕ => (R k 3 3 : ℝ)) ~[atTop] (fun k : ℕ => (k : ℝ) ^ 3)) ∧
    (∀ s t : ℕ, 1 ≤ t → (t - 1).factorial + 1 ≤ s →
      (fun k : ℕ => (R k s t : ℝ)) =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ t)) := by
  sorry

end OMA.S_erdos_558
