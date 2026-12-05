import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# MathOverflow 358529: On properties of an Artinian ring as a bimodule

Source: https://mathoverflow.net/questions/358529
Credit: @scipher888

Question: Let `A` be a two-sided Artinian ring and `n ≥ 1`. Does `A` being an `n`-syzygy
as an `A`-bimodule (condition c) imply that `A` has dominant dimension at least `n`
(condition a)? (Since (a) ⇒ (b) ⇒ (c) always holds, this asks whether (a), (b), (c) are
equivalent for all two-sided Artinian rings.)
-/

namespace OMA.S_mo_358529

open scoped TensorProduct

/-- The left `A ⊗[ℤ] Aᵐᵒᵖ`-module structure on `A` given by `(a ⊗ b) • x = a * x * b.unop`. -/
noncomputable def bimoduleAction (A : Type) [Ring A] :
    Module (A ⊗[ℤ] Aᵐᵒᵖ) A :=
  let mulL : A →ₐ[ℤ] Module.End ℤ A :=
    { toFun := fun a => LinearMap.mulLeft ℤ a
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp [mul_assoc]
      map_zero' := by ext x; simp
      map_add' := fun a b => by ext x; simp [add_mul]
      commutes' := fun r => by ext x; simp }
  let mulR : Aᵐᵒᵖ →ₐ[ℤ] Module.End ℤ A :=
    { toFun := fun b => LinearMap.mulRight ℤ b.unop
      map_one' := by ext x; simp
      map_mul' := fun b c => by ext x; simp [mul_assoc]
      map_zero' := by ext x; simp
      map_add' := fun b c => by ext x; simp [mul_add]
      commutes' := fun r => by ext x; simp [Int.cast_comm] }
  let φ : (A ⊗[ℤ] Aᵐᵒᵖ) →ₐ[ℤ] Module.End ℤ A :=
    Algebra.TensorProduct.lift mulL mulR (fun a b => by ext x; simp [mulL, mulR, mul_assoc])
  Module.compHom A φ.toRingHom

/-- `A` has dominant dimension at least `n`: there exists an exact sequence
`0 → A → I_0 → I_1 → ... → I_{n-1}` with every `I_k` projective and injective. -/
def HasDomDimGe (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ (K : Fin (n + 1) → Type) (_ : ∀ i, AddCommGroup (K i)) (_ : ∀ i, Module A (K i))
    (I : Fin n → Type) (_ : ∀ i, AddCommGroup (I i)) (_ : ∀ i, Module A (I i))
    (_ : ∀ i, Module.Projective A (I i)) (_ : ∀ i, Module.Injective A (I i))
    (ι : ∀ i : Fin n, K i.castSucc →ₗ[A] I i)
    (π : ∀ i : Fin n, I i →ₗ[A] K i.succ),
    Nonempty (K 0 ≃ₗ[A] A) ∧
    ∀ i : Fin n, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

/-- `A` is an `n`-syzygy as an `A`-bimodule (left `A ⊗[ℤ] Aᵐᵒᵖ`-module): there exists an
exact sequence `0 → A → P_0 → P_1 → ... → P_{n-1}` with every `P_k` projective. -/
def IsBimoduleSyzygy (A : Type) [Ring A] (n : ℕ) : Prop :=
  letI : Module (A ⊗[ℤ] Aᵐᵒᵖ) A := bimoduleAction A
  ∃ (K : Fin (n + 1) → Type) (_ : ∀ i, AddCommGroup (K i))
    (_ : ∀ i, Module (A ⊗[ℤ] Aᵐᵒᵖ) (K i))
    (P : Fin n → Type) (_ : ∀ i, AddCommGroup (P i))
    (_ : ∀ i, Module (A ⊗[ℤ] Aᵐᵒᵖ) (P i))
    (_ : ∀ i, Module.Projective (A ⊗[ℤ] Aᵐᵒᵖ) (P i))
    (ι : ∀ i : Fin n, K i.castSucc →ₗ[A ⊗[ℤ] Aᵐᵒᵖ] P i)
    (π : ∀ i : Fin n, P i →ₗ[A ⊗[ℤ] Aᵐᵒᵖ] K i.succ),
    Nonempty (K 0 ≃ₗ[A ⊗[ℤ] Aᵐᵒᵖ] A) ∧
    ∀ i : Fin n, Function.Injective (ι i) ∧ Function.Surjective (π i) ∧
      LinearMap.ker (π i) = LinearMap.range (ι i)

theorem main :
    ∀ (A : Type) [Ring A] [IsArtinianRing A] [IsArtinianRing Aᵐᵒᵖ] (n : ℕ),
      1 ≤ n → IsBimoduleSyzygy A n → HasDomDimGe A n := by
  sorry

end OMA.S_mo_358529
