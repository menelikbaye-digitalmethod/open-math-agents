import Mathlib

/-!
# Generators of the symmetric powers of the group ring ideal of an abelian group

Source: https://mathoverflow.net/questions/250426
Credit: @Andyi955

Let `A` be an abelian group, `R = ℤ[A]` its group ring, and `I` the kernel of the additive
homomorphism `R → ℤ × A` sending `[r]` to `(1, r)` (which is an ideal of `R`). For each `h : ℕ`,
let `𝕊^h I = ℚ ⊗_ℤ Sym^h_ℤ(I)` denote the `h`-th symmetric power of `I` (viewed as an abelian
group), tensored with `ℚ`.

In MathOverflow #250426, Daniil Rudenko proves via an explicit identity that for `h = 2`, the
elements `([a] + [b] - [c] - [d])^2` with `a + b = c + d` generate `𝕊^2 I`, and asks (Question 2)
whether the elements `([a] + [b] - [c] - [d])^h` with `a + b = c + d` generate `𝕊^h I` for
`h > 2`.

## Encoding

* We write the abelian group `A` additively (`[AddCommGroup A]`), so the group ring `ℤ[A]` is
  `AddMonoidAlgebra ℤ A` with basis elements `[a] = AddMonoidAlgebra.single a 1`, and the relation
  `ab = cd` is `a + b = c + d`.
* `augMap A : AddMonoidAlgebra ℤ A →ₗ[ℤ] ℤ × A` is the `ℤ`-linear map sending `[a]` to `(1, a)`,
  defined via `Finsupp.linearCombination ℤ (fun a : A => ((1 : ℤ), a))`.
* `augKer A : Submodule ℤ (AddMonoidAlgebra ℤ A)` is `LinearMap.ker (augMap A)`, the kernel `I`
  viewed as a `ℤ`-module (abelian group).
* For `a b c d : A` with `habcd : a + b = c + d`, `quadElem A a b c d habcd : augKer A` is the
  element `[a] + [b] - [c] - [d]` of `I`.
* The `h`-th symmetric power of `I` tensored with `ℚ` is `ℚ ⊗[ℤ] Sym[ℤ]^h (augKer A)` using
  Mathlib's `SymmetricPower`, and the `h`-th symmetric power of `u ∈ I` in `𝕊^h I` is
  `(1 : ℚ) ⊗ₜ[ℤ] (⨂ₛ[ℤ] (_ : Fin h), u)`.
* Generation of `𝕊^h I` as a `ℚ`-vector space is expressed as
  `Submodule.span ℚ (quadPowerSet A h) = ⊤`.
-/

namespace OMA.S_mo_250426

open scoped TensorProduct

/-- The `ℤ`-linear map `ℤ[A] → ℤ × A` sending `[a]` to `(1, a)`. -/
noncomputable def augMap (A : Type*) [AddCommGroup A] :
    AddMonoidAlgebra ℤ A →ₗ[ℤ] ℤ × A :=
  ((Finsupp.linearCombination ℤ (fun a : A => ((1 : ℤ), a))).toAddMonoidHom.comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom).toIntLinearMap

/-- The kernel `I = ker(ℤ[A] → ℤ × A)`, viewed as an abelian group (`ℤ`-module). -/
noncomputable def augKer (A : Type*) [AddCommGroup A] :
    Submodule ℤ (AddMonoidAlgebra ℤ A) :=
  LinearMap.ker (augMap A)

/-- For `a + b = c + d` in `A`, the element `[a] + [b] - [c] - [d]` in `I`. -/
noncomputable def quadElem (A : Type*) [AddCommGroup A] (a b c d : A)
    (habcd : a + b = c + d) : augKer A :=
  ⟨AddMonoidAlgebra.single a (1 : ℤ) + AddMonoidAlgebra.single b 1 -
      AddMonoidAlgebra.single c 1 - AddMonoidAlgebra.single d 1, by
    change augMap A _ = 0
    simp only [map_sub, map_add, augMap, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddMonoidAlgebra.coeffAddEquiv_apply,
      AddMonoidAlgebra.coeff_single, LinearMap.toAddMonoidHom_coe,
      Finsupp.linearCombination_single, one_smul]
    exact Prod.ext (by simp) (by simp [habcd])⟩

/-- The set of `h`-th symmetric powers `([a] + [b] - [c] - [d])^h` in `ℚ ⊗_ℤ Sym^h_ℤ(I)`
for all `a, b, c, d ∈ A` satisfying `a + b = c + d`. -/
def quadPowerSet (A : Type*) [AddCommGroup A] (h : ℕ) :
    Set (ℚ ⊗[ℤ] Sym[ℤ]^h (augKer A)) :=
  {x | ∃ (a b c d : A) (habcd : a + b = c + d),
    x = (1 : ℚ) ⊗ₜ[ℤ] (⨂ₛ[ℤ] (_ : Fin h), quadElem A a b c d habcd)}

/-- **MathOverflow #250426 (Question 2)**: For every abelian group `A` and every integer `h > 2`,
the elements `([a] + [b] - [c] - [d])^h` with `a + b = c + d` span `ℚ ⊗_ℤ Sym^h_ℤ(I)` over `ℚ`. -/
theorem main :
    ∀ (A : Type) [AddCommGroup A] (h : ℕ), 2 < h →
      Submodule.span ℚ (quadPowerSet A h) = ⊤ := by
  sorry

end OMA.S_mo_250426
