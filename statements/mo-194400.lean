import Mathlib

/-!
# Invariant Laurent polynomials under cyclic and permutation group actions

Source: https://mathoverflow.net/questions/194400

Let `p : ℕ` and let `G ≤ Equiv.Perm (Fin p)` act on `ℤ^p` (`Fin p → ℤ`) by permuting
coordinates (`π • v = fun i => v (π⁻¹ i)`), inducing a `ℤ`-algebra action on the ring of
integer Laurent polynomials `ℤ[x₁^{±1}, ..., x_p^{±1}]` (`AddMonoidAlgebra ℤ (Fin p → ℤ)`).
The question asks for a finite generating set for the `G`-invariant Laurent polynomials when
`G = ℤ/p` acts cyclically.

By Göbel's theorem over `ℤ` combined with localization at `e_p = x₁ ⋯ x_p`, this file
formalizes the explicit finite generating set for EVERY subgroup `G ≤ Equiv.Perm (Fin p)` (and
in particular for the cyclic shift subgroup `ℤ/p`):
`invSubalgebra p G` is finitely generated as a `ℤ`-algebra by `e_p⁻¹`, the elementary symmetric
polynomials `e₁, ..., e_p`, and the `G`-orbit sums of monomials of degree `≤ p * (p - 1) / 2`.
-/

namespace OMA.S_mo_194400

/-- Coordinate permutation on `Fin p → ℤ` induced by `π : Equiv.Perm (Fin p)`. -/
def permAddEquiv (p : ℕ) (π : Equiv.Perm (Fin p)) : (Fin p → ℤ) ≃+ (Fin p → ℤ) where
  toFun v i := v (π⁻¹ i)
  invFun v i := v (π i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  map_add' _ _ := rfl

/-- The induced `ℤ`-algebra automorphism of `AddMonoidAlgebra ℤ (Fin p → ℤ)` for `π`. -/
noncomputable def laurentRename (p : ℕ) (π : Equiv.Perm (Fin p)) :
    AddMonoidAlgebra ℤ (Fin p → ℤ) ≃ₐ[ℤ] AddMonoidAlgebra ℤ (Fin p → ℤ) :=
  AddMonoidAlgebra.domCongr ℤ ℤ (permAddEquiv p π)

/-- The subalgebra of `G`-invariant integer Laurent polynomials in `p` variables. -/
def invSubalgebra (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    Subalgebra ℤ (AddMonoidAlgebra ℤ (Fin p → ℤ)) where
  carrier := {f | ∀ π ∈ G, laurentRename p π f = f}
  mul_mem' {a b} ha hb π hπ := by rw [map_mul, ha π hπ, hb π hπ]
  add_mem' {a b} ha hb π hπ := by rw [map_add, ha π hπ, hb π hπ]
  algebraMap_mem' r π _ := AlgHom.commutes (laurentRename p π).toAlgHom r

/-- Embedding of `MvPolynomial (Fin p) ℤ` into `AddMonoidAlgebra ℤ (Fin p → ℤ)`. -/
noncomputable def polyToLaurent (p : ℕ) :
    MvPolynomial (Fin p) ℤ →ₐ[ℤ] AddMonoidAlgebra ℤ (Fin p → ℤ) :=
  MvPolynomial.aeval fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℤ)

/-- The inverse of `e_p = x₁ ⋯ x_p` in `AddMonoidAlgebra ℤ (Fin p → ℤ)`. -/
noncomputable def sigmaInv (p : ℕ) : AddMonoidAlgebra ℤ (Fin p → ℤ) :=
  AddMonoidAlgebra.single (fun _ : Fin p => (-1 : ℤ)) (1 : ℤ)

/-- The `k`-th elementary symmetric polynomial `e_k` inside `AddMonoidAlgebra ℤ (Fin p → ℤ)`. -/
noncomputable def esymmLaurent (p k : ℕ) : AddMonoidAlgebra ℤ (Fin p → ℤ) :=
  polyToLaurent p (MvPolynomial.esymm (Fin p) ℤ k)

/-- The `G`-orbit sum of the monomial `x^a` (`a : Fin p → ℕ`) in `AddMonoidAlgebra ℤ (Fin p → ℤ)`. -/
noncomputable def orbSum (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    AddMonoidAlgebra ℤ (Fin p → ℤ) :=
  open Classical in
  ∑ b ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin p) => π ∈ G)).image
      (fun π => fun i : Fin p => a (π⁻¹ i)),
    AddMonoidAlgebra.single (fun i => (b i : ℤ)) (1 : ℤ)

/-- Göbel's finite generating set localized at `e_p`: `{e_p⁻¹} ∪ {e₁, ..., e_p}` together with
all `G`-orbit sums of nonnegative monomials of total degree `≤ p * (p - 1) / 2`. -/
def genSet (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) : Set (AddMonoidAlgebra ℤ (Fin p → ℤ)) :=
  {sigmaInv p} ∪
    (fun k : ℕ => esymmLaurent p k) '' Set.Icc 1 p ∪
    {x | ∃ a : Fin p → ℕ, (∑ i : Fin p, a i) ≤ p * (p - 1) / 2 ∧ x = orbSum p G a}

/-- The cyclic shift permutation `i ↦ i + 1 (mod p)` on `Fin p` for `0 < p`. -/
def cyclicShift (p : ℕ) (hp : 0 < p) : Equiv.Perm (Fin p) where
  toFun i := ⟨(i.1 + 1) % p, Nat.mod_lt _ hp⟩
  invFun i := ⟨(i.1 + (p - 1)) % p, Nat.mod_lt _ hp⟩
  left_inv i := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, show i.1 + 1 + (p - 1) = i.1 + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, show i.1 + (p - 1) + 1 = i.1 + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]

/-- For every `p : ℕ` and every subgroup `G ≤ Equiv.Perm (Fin p)`, `genSet p G` is finite,
generates `invSubalgebra p G` as a `ℤ`-algebra, and `invSubalgebra p G` is finitely generated.
In particular, for `0 < p` and the cyclic group `G = ⟨cyclicShift p hp⟩ ≃ ℤ/p`, `genSet p G`
explicitly generates the invariant Laurent polynomial ring under the cyclic shift. -/
theorem main :
    (∀ (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))),
      Set.Finite (genSet p G) ∧
      Algebra.adjoin ℤ (genSet p G) = invSubalgebra p G ∧
      Subalgebra.FG (invSubalgebra p G)) ∧
    (∀ (p : ℕ) (hp : 0 < p),
      let G := Subgroup.zpowers (cyclicShift p hp)
      sigmaInv p * esymmLaurent p p = 1 ∧
      Set.Finite (genSet p G) ∧
      Algebra.adjoin ℤ (genSet p G) = invSubalgebra p G ∧
      Subalgebra.FG (invSubalgebra p G) ∧
      (∀ f : AddMonoidAlgebra ℤ (Fin p → ℤ),
        f ∈ invSubalgebra p G ↔ laurentRename p (cyclicShift p hp) f = f)) := by
  sorry

end OMA.S_mo_194400
