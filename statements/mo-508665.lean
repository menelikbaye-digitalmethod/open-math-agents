import Mathlib
/-! # SL(n) without associativity
https://mathoverflow.net/questions/508665

The ordinary matrix construction fails already at GL(2): over the
commutative semifield below, bijective matrices are not closed under multiplication.
The two coordinates of F represent F₉ = F₃[i], i² = -1.
The map t is multiplication by 1+i after Frobenius cubing. -/
namespace OMA.S_mo_508665

def act {K : Type} [AddCommGroup K] (m : K → K → K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (i : Fin n) : K :=
  ∑ j, m (A i j) (v j)
def prodM {K : Type} [AddCommGroup K] (m : K → K → K) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => ∑ k, m (A i k) (B k j)
abbrev K := (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)
abbrev F := ZMod 3 × ZMod 3
def f (a b : F) : F :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def t (a : F) : F := (a.1 + a.2, a.1 - a.2)
def m (a b : K) : K :=
  (f a.1 b.1 + t (f a.2 b.2), f a.1 b.2 + f a.2 b.1)
def e : K := ((1, 0), 0)
def CommSemifield (K : Type) [AddCommGroup K] (e : K) (m : K → K → K) : Prop :=
  e ≠ 0 ∧ (∀ x, m e x = x) ∧ (∀ x y, m x y = m y x) ∧
  (∀ x y z, m x (y + z) = m x y + m x z) ∧
  (∀ x ≠ 0, Function.Bijective (m x))
theorem main : CommSemifield K e m ∧
    ∃ A B : Matrix (Fin 2) (Fin 2) K,
      Function.Bijective (act m A) ∧ Function.Bijective (act m B) ∧
      ¬ Function.Bijective (act m (prodM m A B)) := by sorry
end OMA.S_mo_508665
