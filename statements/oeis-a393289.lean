import Mathlib

/-!
# Genus of the n-path complement graph (OEIS A393289)

Source: https://oeis.org/A393289
Credit: @max-otc

Conjecture: a(n) = ceiling((n^2 - 9n + 14)/12) for all n ≥ 8, except a(10) = 3.
Conventions: vertices Fin n; i ~ j iff i ≠ j and |i - j| ≠ 1 (complement of the path P_n).
The genus is the minimum g over orientable rotation systems (a cyclic order on the neighbours
of each vertex) with V - E + F = 2 - 2g, where F is the number of face orbits of the
dart map (u,v) ↦ (v, σ_v u). For n ≥ 8 the graph is connected with all degrees ≥ 2.
-/

namespace OMA.S_oeis_a393289

/-- Adjacency in the complement of the path on Fin n. -/
def adj (n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val

open Classical in
/-- A rotation system: at each vertex a cyclic permutation whose support is exactly the neighbours. -/
def IsRot (n : ℕ) (σ : Fin n → Equiv.Perm (Fin n)) : Prop :=
  ∀ v, (σ v).IsCycle ∧ (σ v).support = Finset.univ.filter (fun u => adj n v u)

/-- Darts (ordered adjacent pairs). -/
abbrev Dart (n : ℕ) := {p : Fin n × Fin n // adj n p.1 p.2}

/-- Number of faces: orbits of the face-tracing map (u,v) ↦ (v, σ_v u) on darts. -/
noncomputable def faces (n : ℕ) (σ : Fin n → Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quot (fun p q : Dart n => q.1 = (p.1.2, σ p.1.2 p.1.1)))

/-- Genus: least g such that some rotation system has 2V - D + 2F = 4 - 4g (D = number of darts). -/
noncomputable def genus (n : ℕ) : ℕ :=
  sInf {g : ℕ | ∃ σ : Fin n → Equiv.Perm (Fin n), IsRot n σ ∧
    2 * (n : ℤ) - (Nat.card (Dart n) : ℤ) + 2 * (faces n σ : ℤ) = 4 - 4 * (g : ℤ)}

theorem main : ∀ n : ℕ, 8 ≤ n →
    (genus n : ℤ) = if n = 10 then 3 else ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉ := by
  sorry

end OMA.S_oeis_a393289
