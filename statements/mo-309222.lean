import Mathlib

namespace OMA.S_mo_309222

universe u

abbrev EvenPow : ℕ → Type u → Type u
  | 0, X => X
  | n + 1, X => Set (Set (EvenPow n X))

def evenMap {X Y : Type u} (f : X → Y) : (n : ℕ) → EvenPow n X → EvenPow n Y
  | 0 => f
  | n + 1 => fun q => (fun s => (evenMap f n) ⁻¹' s) ⁻¹' q

abbrev OddPow (n : ℕ) (X : Type u) := Set (EvenPow n X)

def oddMap {X Y : Type u} (f : X → Y) (n : ℕ) : OddPow n Y → OddPow n X :=
  Set.preimage (evenMap f n)

def EvenHom (i j : ℕ) :=
  { t : (X : Type u) → EvenPow i X → EvenPow j X //
    ∀ (X Y : Type u) (f : X → Y) (v : EvenPow i X),
      t Y (evenMap f i v) = evenMap f j (t X v) }

def OddHom (i j : ℕ) :=
  { t : (X : Type u) → OddPow i X → OddPow j X //
    ∀ (X Y : Type u) (f : X → Y) (v : OddPow i Y),
      t X (oddMap f i v) = oddMap f j (t Y v) }

theorem main : ∀ i j : ℕ, Finite (EvenHom.{u} i j) ∧ Finite (OddHom.{u} i j) := by sorry

end OMA.S_mo_309222
