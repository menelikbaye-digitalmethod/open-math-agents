import Mathlib
/-! # Does V=L imply transitive containment over Z?
https://mathoverflow.net/questions/173405 -/
namespace OMA.S_mo_173405
universe u
variable {U : Type u} (e : U → U → Prop)
open scoped Classical
def Sub (x y : U) := ∀ z, e z x → e z y
def Trans (x : U) := ∀ y, e y x → Sub e y x
def PairCode (p i x : U) := ∃ s, e s p ∧ (∀ z, e z s ↔ z = i) ∧ ∃ d, e d p ∧ (∀ z, e z d ↔ z = i ∨ z = x) ∧ (∀ z, e z p ↔ z = s ∨ z = d)
def At (g i x : U) := ∃ p, e p g ∧ PairCode e p i x
def Ord (a : U) := Trans e a ∧ (∀ i, e i a → Trans e i) ∧ ∀ i j, e i a → e j a → i = j ∨ e i j ∨ e j i
def Succ (j i : U) := ∀ k, e k i ↔ k = j ∨ e k j
def Natural (a : U) := Ord e a ∧ ∀ i, (i = a ∨ e i a) → (¬ ∃ z, e z i) ∨ ∃ j, e j i ∧ Succ e j i
/- The internal finite-variable cylindric algebra presentation of formulas. D is the full assignment space; unary tuples are represented by their very entry. -/
def EvalAt (n s i v : U) := if (∀ k, e k n → k = i) then s = v else At (e := e) s i v


def Space (m n D : U) := (∀ s, e s D ↔ (if (∃ i, ∀ k, e k n ↔ k = i) then e s m else ((∀ p, e p s → ∃ i v, e i n ∧ e v m ∧ PairCode e p i v) ∧ ∀ i, e i n → ∃! v, At (e := e) s i v)))
def Atom (m n s : U) (r : U) := (e r n ∧ EvalAt e n s r r)
def AtomRel (m n D R : U) := ∃ i, e i n ∧ ((∃ j, e j n ∧ ∀ s, e s R ↔ e s D ∧ ∃ v w, EvalAt e n s i v ∧ EvalAt e n s j w ∧ e v w) ∨ (∃ j, e j n ∧ ∀ s, e s R ↔ e s D ∧ ∃ v, EvalAt e n s i v ∧ EvalAt e n s j v) ∨ (∃ p, e p m ∧ ∀ s, e s R ↔ e s D ∧ EvalAt e n s i p) ∨ (∃ p, e p m ∧ ∀ s, e s R ↔ e s D ∧ ∃ v, EvalAt e n s i v ∧ e v p))
def Closed (m n D F : U) := (∀ R, AtomRel e m n D R → e R F) ∧ (∀ R, e R F → ∀ T, (∀ s, e s T ↔ e s D ∧ ¬ e s R) → e T F) ∧ (∀ R Q, e R F → e Q F → ∀ T, (∀ s, e s T ↔ e s R ∧ e s Q) → e T F) ∧ ∀ R i, e R F → e i n → ∀ T, (∀ s, e s T ↔ e s D ∧ ∃ t, e t R ∧ ∀ j, e j n → j ≠ i → ∀ v, EvalAt e n s j v ↔ EvalAt e n t j v) → e T F
def DefSub (m x : U) := ∃ n i D R, Natural e n ∧ e i n ∧ Space e m n D ∧ Sub e R D ∧ (∀ F, Closed e m n D F → e R F) ∧ ∀ z, e z x ↔ ∃ s, e s R ∧ EvalAt e n s i z
def Hier (a g : U) := Ord e a ∧ (∀ i, e i a → ∃! m, At e g i m) ∧ ∀ i m, e i a → At e g i m → (∀ j b, e j i → Succ e j i → At e g j b → ∀ x, e x m ↔ DefSub e b x) ∧ ((¬ ∃ j, e j i ∧ Succ e j i) → ∀ x, e x m ↔ ∃ j, e j i ∧ ∃ b, At e g j b ∧ e x b)
theorem main : ∀ (U : Type u) (e : U → U → Prop),
  (∀ a b, (∀ z, e z a ↔ e z b) → a = b) →
  (∃ o n, (∀ k, ¬ e k o) ∧ ∀ k, e k n ↔ k = o) →
  (∀ s, (∃ x, e x s) → ∃ x, e x s ∧ ∀ y, e y x → ¬ e y s) →
  (∀ a g, ∃ s, ∀ i, e i s ↔ e i a ∧ ∃ m, At e g i m ∧ ¬ Trans e m) →
  (∀ t b, ∃ d, ∀ z, e z d ↔ e z t ∧ e z b) →
  (∀ t x, ∃ c, ∀ y, e y c ↔ e y t ∧ ∀ b, Sub e b t → Trans e b → Sub e x b → e y b) →
  (∀ x, ∃ a g i m, Hier e a g ∧ e i a ∧ At e g i m ∧ e x m) →
  ∀ x, (∃ t, e x t ∧ Trans e t) ∧ ∃ c, Trans e c ∧ Sub e x c ∧ ∀ b, Trans e b → Sub e x b → Sub e c b := by sorry
end OMA.S_mo_173405
