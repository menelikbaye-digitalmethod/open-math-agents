import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
Source: https://mathoverflow.net/questions/332434

Binary Hamming graphs in dimension 4m have an explicit resolving family
with 3m+1 landmarks (751 for dimension 1000). We group the bits in fours.
The extra landmark is all zero. In each block the three other landmarks
mark the fourth bit and two of the first three bits, skipping one in turn.
-/
namespace OMA.S_mo_332434

abbrev Block := Fin 4 → Bool
abbrev Word (m : ℕ) := Fin m → Block

def differences (x y : Block) : ℕ := ∑ k, if x k = y k then 0 else 1

def distance {m : ℕ} (x y : Word m) : ℕ := ∑ i, differences (x i) (y i)

def mask (j : Fin 3) (k : Fin 4) : Bool := decide (k.val ≠ j.val)

def landmark {m : ℕ} (a : Option (Fin m × Fin 3)) : Word m :=
  match a with
  | none => fun _ _ => false
  | some (i, j) => fun b => if b = i then mask j else fun _ => false

theorem main :
    ∀ m : ℕ, Function.Injective (fun x : Word m =>
      fun a : Option (Fin m × Fin 3) => distance x (landmark a)) := by
  sorry

end OMA.S_mo_332434
