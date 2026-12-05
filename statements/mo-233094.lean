import Mathlib
/-! # On the curvature tensor with certain conditions
https://mathoverflow.net/questions/233094

Local frame component formulation. A vector field is represented by its coefficient
functions in the given orthonormal frame. `D a` is covariant differentiation along
frame vector a; `br a b` gives differentiation along their bracket. Parallelness
means differentiation preserves the X subbundle (including along the bracket).
The covariant curvature components are the coordinates of the connection commutator.
-/
namespace OMA.S_mo_233094
abbrev I (n m : ℕ) := Fin n ⊕ Fin m
abbrev Field (P : Type) (n m : ℕ) := I n m → P → ℝ
def frame {P : Type} {n m : ℕ} (a : I n m) : Field P n m := fun b _ => if a = b then 1 else 0
def InX {P : Type} {n m : ℕ} (s : Field P n m) := ∀ j p, s (.inr j) p = 0
def curv {P : Type} {n m : ℕ} (D : I n m → Field P n m → Field P n m)
    (br : I n m → I n m → Field P n m → Field P n m) (a b c d : I n m) (p : P) : ℝ :=
    D a (D b (frame c)) d p - D b (D a (frame c)) d p - br a b (frame c) d p

theorem main : ∀ (n m : ℕ), 3 ≤ n → 3 ≤ m → ∀ (P : Type) [Nonempty P]
    (D : I n m → Field P n m → Field P n m)
    (br : I n m → I n m → Field P n m → Field P n m),
    (∀ a s, InX s → InX (D a s)) → (∀ a b s, InX s → InX (br a b s)) →
    let R := curv D br
    (∀ a b c d p, R a b c d p = -R b a c d p) →
    (∀ a b c d p, R a b c d p = -R a b d c p) →
    (∀ a b c d p, R a b c d p = R c d a b p) →
    (∀ i j k d p, R (.inl i) (.inl j) (.inl k) d p = 0) →
    (∀ i j k d p, R (.inr i) (.inr j) (.inr k) d p = 0) →
    (∀ (f : Fin m → Fin n → P → ℝ) (g : Fin n → Fin m → P → ℝ),
    (∀ i j d p, R (.inr i) (.inl j) (.inl j) d p = f i j p * frame (.inr i) d p) →
    (∀ i j d p, R (.inl i) (.inr j) (.inr j) d p = g i j p * frame (.inl i) d p) →
    (∀ i j k, k ≠ j → ∀ d p, R (.inr i) (.inl j) (.inl k) d p = 0) →
    (∀ i j k, k ≠ j → ∀ d p, R (.inl i) (.inr j) (.inr k) d p = 0) →
    (∀ a b c d p, R a b c d p + R b c a d p + R c a b d p = 0) →
    ∀ a b c d p, R a b c d p = 0) := by sorry
end OMA.S_mo_233094
