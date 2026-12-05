import Mathlib
/-! # Is there a category theoretic definition of a cryptographic commitment scheme?
https://mathoverflow.net/questions/459324

Use proof-relevant spans of types. The left leg is split by honest commitment. A fiber over a pair of endpoints is a verified inclusion proof. Serial composition is pullback of spans; independent composition is product.
-/
namespace OMA.S_mo_459324
universe u
structure Scheme (M C : Type u) where
  P : Type u
  msg : P → M
  dst : P → C
  honest : M → P
  correct : Function.LeftInverse msg honest

def Fiber {M C : Type u} (S : Scheme M C) (m : M) (c : C) := {p : S.P // S.msg p = m ∧ S.dst p = c}

def Binding {M C : Type u} (S : Scheme M C) := ∀ p q : S.P, S.dst p = S.dst q → S.msg p = S.msg q

theorem main :
  (∀ (M C W : Type u) (commit : M → W × C) (verify : M → W → C → Bool),
    (∀ m, verify m (commit m).1 (commit m).2 = true) →
    ∃ S : Scheme M C, (∀ m, S.dst (S.honest m) = (commit m).2) ∧
      ∀ m c, Nonempty (Fiber S m c ≃ {w : W // verify m w c = true})) ∧
  (∀ {A B C : Type u} (S : Scheme A B) (T : Scheme B C),
    ∃ U : Scheme A C, (∀ a, U.dst (U.honest a) = T.dst (T.honest (S.dst (S.honest a)))) ∧
      (∀ a c, Nonempty (Fiber U a c ≃ Σ b, Fiber S a b × Fiber T b c)) ∧
      (Binding S → Binding T → Binding U)) ∧
  (∀ {A B C D : Type u} (S : Scheme A B) (T : Scheme C D),
    ∃ U : Scheme (A × C) (B × D), (∀ x, U.dst (U.honest x) = (S.dst (S.honest x.1), T.dst (T.honest x.2))) ∧
      (∀ x y, Nonempty (Fiber U x y ≃ Fiber S x.1 y.1 × Fiber T x.2 y.2)) ∧
      (Binding S → Binding T → Binding U)) := by sorry
end OMA.S_mo_459324
