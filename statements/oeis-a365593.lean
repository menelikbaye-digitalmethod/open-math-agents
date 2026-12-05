import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# OEIS A365593: Asymptotic ratio of Frobenius-block-constant Boolean relations to labeled DAGs

Source: https://oeis.org/A365593
Conjecture (Geoffrey Critzer, Sep 30 2023):
  `lim_{n → ∞} a(n) / (A003024(n) * 2^n) = 1`,
  where `a(n)` is the number of `n × n` Boolean relation matrices such that every block of its
  Frobenius normal form is either a `0` block or a `1` block, and `A003024(n)` is the number of
  labeled acyclic digraphs (DAGs) on `n` vertices.

Formalization notes:
* Offset 0 (`a(n)`: `1, 2, 13, 219, 9322, 982243, ...`; `A003024(n)`: `1, 1, 3, 25, 543, ...`).
* An `n × n` Boolean relation matrix is represented as `R : Fin n → Fin n → Bool`.
* Two vertices `u, v : Fin n` lie in the same strongly connected component (`SameSCC R u v`) iff
  each is reachable from the other via directed paths (`Relation.ReflTransGen`).
* Every block of the Frobenius normal form of `R` (the blocks `C₁ × C₂` indexed by pairs of
  strongly connected components) is a `0` block or a `1` block iff `R` is constant on every
  product `C₁ × C₂`: `∀ u₁ u₂ v₁ v₂, SameSCC R u₁ u₂ → SameSCC R v₁ v₂ → R u₁ v₁ = R u₂ v₂`.
  Verified directly by exhaustive enumeration over all `2^(n^2)` matrices for `n = 0..4`
  (`1, 2, 13, 219, 9322`) and via the e.g.f. `D(exp(x) - 1 + x)` against all 15 OEIS DATA terms.
* `IsDAG R` holds iff `R` has no directed cycles (`∀ u, ¬ Relation.TransGen (fun x y => R x y = true) u u`),
  matching `A003024` (`1, 1, 3, 25, 543, ...`).
-/

namespace OMA.S_oeis_a365593

/-- Directed reachability in a Boolean relation `R : Fin n → Fin n → Bool`. -/
def Reachable {n : ℕ} (R : Fin n → Fin n → Bool) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => R x y = true) u v

/-- Equivalence relation of belonging to the same strongly connected component of `R`. -/
def SameSCC {n : ℕ} (R : Fin n → Fin n → Bool) (u v : Fin n) : Prop :=
  Reachable R u v ∧ Reachable R v u

/-- Every block of the Frobenius normal form of `R` is either a `0` block or a `1` block,
i.e., `R` is constant on each product `C₁ × C₂` of strongly connected components. -/
def IsFrobeniusBlockConst {n : ℕ} (R : Fin n → Fin n → Bool) : Prop :=
  ∀ u₁ u₂ v₁ v₂ : Fin n, SameSCC R u₁ u₂ → SameSCC R v₁ v₂ → R u₁ v₁ = R u₂ v₂

/-- `R` is an acyclic directed graph (DAG) on `Fin n` (no directed cycles, including self-loops). -/
def IsDAG {n : ℕ} (R : Fin n → Fin n → Bool) : Prop :=
  ∀ u : Fin n, ¬ Relation.TransGen (fun x y => R x y = true) u u

open scoped Classical in
/-- OEIS A365593(n): number of `n × n` Boolean relation matrices whose Frobenius normal form
blocks are all `0` blocks or `1` blocks. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (IsFrobeniusBlockConst (n := n))).card

open scoped Classical in
/-- OEIS A003024(n): number of labeled acyclic digraphs (DAGs) on `n` vertices. -/
noncomputable def dagCount (n : ℕ) : ℕ :=
  (Finset.univ.filter (IsDAG (n := n))).card

/-- Conjecture (OEIS A365593, Geoffrey Critzer): `lim_{n → ∞} a(n) / (A003024(n) * 2^n) = 1`. -/
theorem main :
    Filter.Tendsto
      (fun n : ℕ => (a n : ℝ) / ((dagCount n : ℝ) * (2 : ℝ) ^ n))
      Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_oeis_a365593
