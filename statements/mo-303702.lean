import Mathlib

/-!
# Specialization map on geometric points
Source: https://mathoverflow.net/questions/303702

Counterexample on the proper smooth model `ℙ¹` over `ℤ_[p]`. We use the
coordinate description `ℙ¹(F) = F ∪ {∞}` for a field `F` (`WithTop F`).
An integral affine section `[a:1]` specializes to `[a mod p:1]`, and on
these coordinates the Galois action is the extension fixing infinity.
-/
namespace OMA.S_mo_303702

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)],
    let K := AlgebraicClosure (Padic p)
    let k := AlgebraicClosure (ZMod p)
    let gen := fun a : PadicInt p => ((algebraMap (Padic p) K (a : Padic p) : K) : WithTop K)
    let sp := fun a : PadicInt p => ((algebraMap (ZMod p) k (PadicInt.toZMod a) : k) : WithTop k)
    ∃ a b : PadicInt p, sp a = sp b ∧
      ∀ g : K ≃ₐ[Padic p] K, WithTop.map g (gen a) ≠ gen b := by
  sorry

end OMA.S_mo_303702
