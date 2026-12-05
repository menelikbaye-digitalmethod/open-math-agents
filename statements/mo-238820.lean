import Mathlib

/-!
# On non-vanishing of Milnor K-groups for infinite fields

Source: https://mathoverflow.net/questions/238820
Credit: @futurum-dev

For n ≥ 2, must the Milnor K-group of an infinite field be nonzero?
The answer is no. In fact, there is one infinite field for which all these groups vanish.
-/

namespace OMA.S_mo_238820

abbrev TensorPower (K : Type) [Field K] (n : ℕ) :=
  PiTensorProduct ℤ (fun _ : Fin n => Additive Kˣ)

/-- The degree-n part of the Steinberg ideal in the tensor algebra of the units. -/
def relations (K : Type) [Field K] (n : ℕ) : Submodule ℤ (TensorPower K n) :=
  Submodule.span ℤ {t | ∃ f : Fin n → Additive Kˣ, t = PiTensorProduct.tprod ℤ f ∧
    ∃ i j : Fin n, j.val = i.val + 1 ∧
      ((f i).toMul : K) + ((f j).toMul : K) = 1}

abbrev MilnorK (K : Type) [Field K] (n : ℕ) := TensorPower K n ⧸ relations K n

theorem main : ∃ (K : Type) (_ : Field K), Infinite K ∧
    ∀ n ≥ 2, Subsingleton (MilnorK K n) := by sorry

end OMA.S_mo_238820
