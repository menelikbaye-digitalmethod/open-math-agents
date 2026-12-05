import Mathlib
/-! # Finite properties of finite models of first order theories
https://mathoverflow.net/questions/283378 -/
namespace OMA.S_mo_283378
open FirstOrder FirstOrder.Language
 theorem main : ∀ (L : Language) (T : L.Theory),
  (∀ n : ℕ, ∃ s : ℕ, ∃ f : Fin s → L.Formula (Fin n),
    ∀ (M : Type) [Finite M] [Nonempty M] [L.Structure M] [T.Model M]
      (p : L.Formula (Fin n)), ∃ i, ∀ x : Fin n → M, (f i).Realize x ↔ p.Realize x) ↔
  (∀ n : ℕ, ∃ k : ℕ, ∃ g : Fin k → L.Formula (Fin n),
    ∀ (M : Type) [Finite M] [Nonempty M] [L.Structure M] [T.Model M]
      (x y : Fin n → M), (∀ i, (g i).Realize x ↔ (g i).Realize y) →
      ∀ p : L.Formula (Fin n), p.Realize x ↔ p.Realize y) := by sorry
end OMA.S_mo_283378
