import Mathlib

/-!
# The number of distinct rooted rotor-routing actions of a divisor

Source: https://mathoverflow.net/questions/285327/measuring-the-failure-of-basepoint-independence-of-the-rotor-routing-model-for-n
Credit: @romechenko

Use the rooted torsors from Chan, Church, and Grochow (arXiv:1308.2677).
For a ribbon graph, the roots are its vertices, the group is its critical
group, and the common action set is its spanning trees. The first part
works for any such family of regular actions on the same finite set.
-/

namespace OMA.S_mo_285327

open scoped BigOperators

abbrev RootActions (V A T : Type*) [AddCommGroup A] :=
  V → (A →+ Additive (Equiv.Perm T))

noncomputable def distinctRootActions {V A T : Type*} [AddCommGroup A]
    (ρ : RootActions V A T) (a : A) : ℕ :=
  Nat.card (Set.range (fun v => ρ v a))

/-- Agreement requirements for one root partition and additional pairs of roots. -/
def agreeingDivisors {V A T : Type*} [AddCommGroup A] (ρ : RootActions V A T)
    (r : Setoid V) (extra : Finset (V × V)) : Set A :=
  {a | (∀ u v, r.r u v → ρ u a = ρ v a) ∧ ∀ p ∈ extra, ρ p.1 a = ρ p.2 a}

/-- Inclusion-exclusion across the equalizers for pairs in different classes. -/
noncomputable def exactPatternCount {V A T : Type*} [Fintype V] [AddCommGroup A]
    (ρ : RootActions V A T) (r : Setoid V) : ℤ := by
  classical
  let cross := (Finset.univ : Finset (V × V)).filter (fun p => ¬ r.r p.1 p.2)
  exact ∑ J ∈ cross.powerset, (-1 : ℤ) ^ J.card * (Nat.card (agreeingDivisors ρ r J) : ℤ)

/--
For a two-vertex ribbon graph with m parallel edges, the spanning trees are
the individual edges. The divisor of one vertex minus the other rotates the
edge at one root and inversely rotates it at the other.
-/
def edgeBundleAction {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (k : ℤ) (root : Fin 2) :
    Equiv.Perm (Fin m) :=
  if root = 0 then σ ^ k else τ ^ (-k)

theorem main :
    (∀ {V A T : Type*} [Fintype V] [AddCommGroup A] [Finite A]
      (ρ : RootActions V A T),
      (∀ (a : A) (k : ℤ), distinctRootActions ρ (k • a) ≤ distinctRootActions ρ a) ∧
      (∀ a b : A, AddSubgroup.zmultiples a = AddSubgroup.zmultiples b →
        distinctRootActions ρ a = distinctRootActions ρ b) ∧
      (∀ (t₀ : T) (label : V → A ≃ T),
        (∀ v a, (Additive.toMul (ρ v a)) t₀ = label v a) →
        ∀ (u v : V) (a : A), (ρ u a = ρ v a ↔
          ∀ x : A, (label u).symm (label v (x + a)) = (label u).symm (label v x) + a)) ∧
      (∀ r : Setoid V,
        exactPatternCount ρ r =
          (Nat.card {a : A // ∀ u v, r.r u v ↔ ρ u a = ρ v a} : ℤ))) ∧
    (∀ (m : ℕ) (σ τ : Equiv.Perm (Fin m)), 0 < m → orderOf σ = m → orderOf τ = m →
      ∃ d : ℕ, 0 < d ∧ d ∣ m ∧ ∀ k : ℤ,
        Nat.card (Set.range (edgeBundleAction σ τ k)) = if (d : ℤ) ∣ k then 1 else 2) ∧
    (∀ (m : ℕ) (σ : Equiv.Perm (Fin m)), 0 < m → orderOf σ = m →
      ∀ k : ℤ, Nat.card (Set.range (edgeBundleAction σ σ k)) =
        if (m : ℤ) ∣ 2 * k then 1 else 2) := by
  sorry

end OMA.S_mo_285327
