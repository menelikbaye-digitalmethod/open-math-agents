import Mathlib
/-! # Ramsey's theorem for the first uncountable ordinal
https://mathoverflow.net/questions/292102

A sufficient regularity condition: the pair colouring extends continuously to the square,
including the diagonal. In fact an entire final segment is homogeneous.
-/
namespace OMA.S_mo_292102
abbrev I := Set.Iio (Ordinal.omega.{0} 1)
theorem main : ∀ c : I × I → Bool, Continuous c → ∃ a : I, ∃ b : Bool,
    ∀ x y : I, a ≤ x → x < y → c (x,y) = b := by sorry
end OMA.S_mo_292102
