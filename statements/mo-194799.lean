import Mathlib

/-!
# Is $\mathcal{K}(H)$ an injective $\mathcal{B}(H)$-module?

Source: https://mathoverflow.net/questions/194799
Credit: @jwr404

Let `H` be a complex Hilbert space, `B(H) = H →L[ℂ] H`, and `K(H) ⊆ B(H)` the right Banach
`B(H)`-module of compact operators on `H` (with right action `x · a = x ∘ a`). Using the
standard characterization stated in the post (Fact #1), `K(H)` is an injective right Banach
`B(H)`-module if and only if the right `B(H)`-module map `ρ : K(H) → B(B(H), K(H))`,
`ρ(x)(a) = x ∘ a`, admits a bounded `ℂ`-linear left inverse `τ : B(B(H), K(H)) → K(H)` that is
a morphism of right `B(H)`-modules (where `(T · a)(b) = T(a ∘ b)`).
-/

namespace OMA.S_mo_194799

/-- The submodule `K(H)` of compact operators on a complex Hilbert space `H`. -/
def compactOps (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := {T | IsCompactOperator T}
  add_mem' hT hS := hT.add hS
  zero_mem' := isCompactOperator_zero
  smul_mem' c _ hT := hT.smul c

/-- The canonical map `ρ(x)(a) = x ∘ a` from `K(H)` to `B(B(H), K(H))`. -/
noncomputable def rho {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : compactOps H) : (H →L[ℂ] H) →L[ℂ] compactOps H :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨x.1 * a, x.2.comp_clm a⟩
      map_add' := fun a b => Subtype.ext (mul_add x.1 a b)
      map_smul' := fun c a => Subtype.ext (mul_smul_comm c x.1 a) }
    ‖x.1‖
    (fun a => ContinuousLinearMap.opNorm_comp_le x.1 a)

/-- The right `B(H)`-module action `(T · a)(b) = T(a ∘ b)` on `B(B(H), K(H))`. -/
noncomputable def rightAct {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : (H →L[ℂ] H) →L[ℂ] compactOps H) (a : H →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] compactOps H :=
  T.comp (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) a)

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∃ τ : ((H →L[ℂ] H) →L[ℂ] compactOps H) →L[ℂ] compactOps H,
        (∀ x : compactOps H, τ (rho x) = x) ∧
        (∀ (T : (H →L[ℂ] H) →L[ℂ] compactOps H) (a : H →L[ℂ] H),
          (τ (rightAct T a)).1 = (τ T).1 * a) := by
  sorry

end OMA.S_mo_194799
