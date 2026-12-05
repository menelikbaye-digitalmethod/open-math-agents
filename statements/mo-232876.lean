import Mathlib
/-! # How long does it take for the action of the braid monoids on Laver tables to become trivial?
https://mathoverflow.net/questions/232876

Use zero-based entries and encode a word of length k by its k successive adjacent moves. -/
namespace OMA.S_mo_232876
abbrev A (m : ℕ) := Fin (2^m)
def Laver (m : ℕ) (f : A m → A m → A m) : Prop :=
  (∀ x, (f x 0).val = (x.val+1) % (2^m)) ∧
  ∀ x y z, f x (f y z) = f (f x y) (f x z)
inductive Move {m : ℕ} (f : A m → A m → A m) : List (A m) → List (A m) → Prop
| head (a b) (s) : Move f (a::b::s) (f a b::a::s)
| tail (a) {s t} : Move f s t → Move f (a::s) (a::t)
inductive Word {m : ℕ} (f : A m → A m → A m) : ℕ → List (A m) → List (A m) → Prop
| nil (s) : Word f 0 s s
| cons {k s t u} : Move f s t → Word f k t u → Word f (k+1) s u
/-- Uniform upper bound on every length qualifying for T(n,m). -/
theorem main : ∀ (n m : ℕ) (f : A m → A m → A m), Laver m f → ∀ k s t,
  s.length = n+1 → Word f k s t → (∀ a ∈ t, a.val+1 < 2^m) → k < (2^m)^(n+1) := by sorry
end OMA.S_mo_232876
