import Mathlib

/-! # O-Minimal sentences in L_{ω₁,ω}?
https://mathoverflow.net/questions/207694 -/
namespace OMA.S_mo_207694
/-- Pure order infinitary formulas in a finite context. On linear orders equality is definable. -/
inductive Form : ℕ → Type
  | lt {n} : Fin n → Fin n → Form n
  | neg {n} : Form n → Form n
  | allOf {n} : (ℕ → Form n) → Form n
  | ex {n} : Form (n+1) → Form n

def Holds {A : Type*} [LT A] : {n : ℕ} → Form n → (Fin n → A) → Prop
  | _, .lt i j, a => a i < a j
  | _, .neg f, a => ¬ Holds f a
  | _, .allOf f, a => ∀ k, Holds (f k) a
  | _, .ex f, a => ∃ x, Holds f (Fin.snoc a x)

def Diagram {A B : Type*} [LT A] [LT B] {n : ℕ} (a : Fin n → A) (b : Fin n → B) : Prop := ∀ i j, a i < a j ↔ b i < b j
def Piece {A : Type*} [LT A] (s : Set A) : Prop := (∃ a : A, s = {a}) ∨ ∃ l r : Option A, s = {x | (∀ a ∈ l, a < x) ∧ (∀ b ∈ r, x < b)}
/-- The models of the dense linear order without endpoints axioms have the one-point extension property, their tuple order diagrams determine infinitary truth, and every infinitary unary definable set with parameters is a finite union of points and open intervals. -/
theorem main :
    (∀ {A B : Type} [LinearOrder A] [LinearOrder B] [DenselyOrdered B] [NoMinOrder B] [NoMaxOrder B] [Nonempty B] {n : ℕ} (a : Fin n → A) (b : Fin n → B), Diagram a b → ∀ x, ∃ y, Diagram (Fin.snoc a x) (Fin.snoc b y)) ∧
    (∀ {A B : Type} [LinearOrder A] [LinearOrder B] [DenselyOrdered A] [DenselyOrdered B] [NoMinOrder A] [NoMaxOrder A] [NoMinOrder B] [NoMaxOrder B] [Nonempty A] [Nonempty B] {n : ℕ} (f : Form n) (a : Fin n → A) (b : Fin n → B), Diagram a b → (Holds f a ↔ Holds f b)) ∧
    (∀ {A : Type} [LinearOrder A] [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A] {n : ℕ} (f : Form (n+1)) (a : Fin n → A), ∃ c : Finset (Set A), (∀ s ∈ c, Piece s) ∧ {x | Holds f (Fin.snoc a x)} = ⋃ s ∈ c, s) := by sorry
end OMA.S_mo_207694
