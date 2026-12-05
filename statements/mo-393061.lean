import Mathlib
/-! # What goes wrong with this alternate proof of Dirichlet's Theorem?
https://mathoverflow.net/questions/393061

Monomial form of the proposed upper bound over ℂ, even allowing degree m.
For the power primaries xᵢ^(dᵢ), coordinatewise Euclidean division gives a
free secondary basis indexed by the invariant exponents in the residue box.
The invariant exponents of total degree at most m index a basis of the RHS.
-/
namespace OMA.S_mo_393061
noncomputable def weight (m a : ℕ) {n : ℕ} (i : Fin n) : ZMod m :=
  (Nat.nth Nat.Prime i.val : ℕ) - (a : ZMod m)
def invariant (m a : ℕ) {n : ℕ} (e : Fin n → ℕ) : Prop :=
  ∑ i, e i • weight m a i = 0
def secondary (m a : ℕ) {n : ℕ} (d : Fin n → ℕ) := {e : ∀ i, Fin (d i) // invariant m a (fun i => (e i).val)}
def low (m a n : ℕ) := {e : Fin n → Fin (m+1) // invariant m a (fun i => (e i).val) ∧ ∑ i, (e i).val ≤ m}
theorem main : ∀ m a n : ℕ, 1 < m → 0 < a → 0 < n → Nat.Coprime m a →
    AddSubgroup.closure (Set.range (@weight m a n)) = ⊤ →
    ∀ d : Fin n → ℕ, (∀ i, 0 < d i ∧ d i • weight m a i = 0 ∧ (weight m a i = 0 → d i = 1)) →
    Nat.card (secondary m a d) ≤ Nat.card (low m a n) := by sorry
end OMA.S_mo_393061
