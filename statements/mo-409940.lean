import Mathlib
/-! When is Tw(C) {ω}-filtered? https://mathoverflow.net/questions/409940
A sufficient condition: C is a one-object finite group. Its twisted-arrow groupoid is equivalent to the group (the stabilizer of the identity arrow), so its Set-valued colimits are orbit sets. The two assertions are injectivity and surjectivity of the orbit / chain-limit comparison, expressed on representatives. -/
namespace OMA.S_mo_409940
universe u v
theorem main : ∀ (G : Type u) [Group G] [Finite G] (X : Nat → Type v) [∀ n, MulAction G (X n)]
    (p : ∀ n, X (n+1) → X n), (∀ n (g : G) (x : X (n+1)), p n (g • x) = g • p n x) →
    (∀ (x y : ∀ n, X n), (∀ n, p n (x (n+1)) = x n) → (∀ n, p n (y (n+1)) = y n) →
      (∀ n, ∃ g : G, g • x n = y n) → ∃ g : G, ∀ n, g • x n = y n) ∧
    (∀ (x : ∀ n, X n), (∀ n, ∃ g : G, g • p n (x (n+1)) = x n) →
      ∃ y : ∀ n, X n, (∀ n, p n (y (n+1)) = y n) ∧ ∀ n, ∃ g : G, g • x n = y n) := by sorry
end OMA.S_mo_409940
