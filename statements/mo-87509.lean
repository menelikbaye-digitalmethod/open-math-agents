import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.Rat

/-!
# Generating set for abelianization of the mod $p$ commutator subgroup of a free group

Source: https://mathoverflow.net/questions/87509

The free group on `Fin n` maps to `Fin n → ZMod p` by taking the exponent sum of each
generator modulo `p`. This is the canonical map to first homology with `ZMod p` coefficients.
For its kernel `K`, first homology with rational coefficients is `ℚ ⊗[ℤ] Additive (Abelianization K)`.
The class of an element of `K` is the tensor of `1` with its abelianization class.
A primitive element belongs to a free group basis. The question asks whether the classes of
the `p`th powers of all primitive elements span this rational vector space for all `n` and
all primes `p`.
-/

namespace OMA.S_mo_87509

open scoped TensorProduct

/-- The homomorphism recording the exponent sums modulo `p`. -/
def modAb (n p : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → ZMod p) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

/-- The kernel of the modulo-`p` homology map. -/
abbrev K (n p : ℕ) := (modAb n p).ker

/-- First rational homology of the kernel. -/
abbrev V (n p : ℕ) := ℚ ⊗[ℤ] Additive (Abelianization (K n p))

/-- An element is primitive if it belongs to a free group basis. -/
def Primitive {n : ℕ} (x : FreeGroup (Fin n)) : Prop :=
  ∃ (ι : Type) (b : FreeGroupBasis ι (FreeGroup (Fin n))) (i : ι), b i = x

/-- The power of a free group element lies in the modulo-`p` homology kernel. -/
def powInK {n p : ℕ} (x : FreeGroup (Fin n)) : K n p :=
  ⟨x ^ p, by
    rw [MonoidHom.mem_ker, map_pow]
    apply Multiplicative.toAdd.injective
    change p • (modAb n p x).toAdd = 0
    funext i
    change p • (modAb n p x).toAdd i = (0 : ZMod p)
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩

/-- The image of a kernel element in its first rational homology. -/
def homologyClass {n p : ℕ} (x : K n p) : V n p :=
  (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of x)

theorem main :
    ∀ (n p : ℕ), Nat.Prime p →
      Submodule.span ℚ {v : V n p | ∃ x : FreeGroup (Fin n),
        Primitive x ∧ homologyClass (powInK (p := p) x) = v} = ⊤ := by
  sorry

end OMA.S_mo_87509
