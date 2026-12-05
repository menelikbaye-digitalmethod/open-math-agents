import Mathlib

/-!
# Is every generator of Z(Spin_n^ε(q)) a square element in Spin_n^ε(q)?

Source: https://mathoverflow.net/questions/355150

Let `F` be a finite field of size `q`, `n = 2 * m ≥ 6` (`m ≥ 3`), `ε ∈ {1, -1}`, and
`q ^ m ≡ ε [ZMOD 4]` (so `q` is odd). Let `(V, Q)` be a nondegenerate `2 * m`-dimensional
quadratic space over `F` of Witt type `ε` (having a totally isotropic `m`-dimensional
subspace iff `ε = 1`).

We formalize `Spin_n^ε(q)` via `spinGroup Q`, its canonical double-cover
homomorphism `spinHom Q hQ : spinGroup Q →* (V ≃ₗ[F] V)`, and `Ω_n^ε(q)` as
its image `omegaGroup Q hQ := MonoidHom.range (spinHom Q hQ)`.

Part A characterizes `Z(Spin_n^ε(q))` (order `4`, cyclic `C_4` iff `Odd m`) and shows that
a generator `z` of `Z(Spin_n^ε(q))` (and more generally any `z ∈ Z(Spin_n^ε(q))` outside
`ker(spinHom)`) is a square in `Spin_n^ε(q)` if and only if `q ^ m ≡ ε [ZMOD 8]`, whereas
the elements in `ker(spinHom)` (`±1`) are always squares in `Spin_n^ε(q)`.

Part B shows `Z(Ω_n^ε(q)) ≅ C_2` with unique order-2 element `z₀` (`-id`), and `z₀` is a
square in `Ω_n^ε(q)` if and only if `q ^ m ≡ ε [ZMOD 8]`.
-/

namespace OMA.S_mo_355150

/-- Conjugation action of `spinGroup Q` on vectors `V`, yielding the canonical
double cover `Spin(Q) →* GL(V)` whose image is `Ω(Q)`. -/
noncomputable def spinHom {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V)
    (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft) :
    spinGroup Q →* (V ≃ₗ[F] V) :=
  have hι : Function.Injective (CliffordAlgebra.ι Q) := by
    intro v w hvw
    rw [← sub_eq_zero]
    apply hQ (v - w)
    intro u
    have h0 : CliffordAlgebra.ι Q (v - w) = 0 := by rw [map_sub, hvw, sub_self]
    have hmul : algebraMap F (CliffordAlgebra Q) (QuadraticMap.polar Q (v - w) u) = 0 := by
      rw [← CliffordAlgebra.ι_mul_ι_add_swap, h0, zero_mul, mul_zero, add_zero]
    have hpolar : QuadraticMap.polar Q (v - w) u = 0 :=
      (RingHom.injective (algebraMap F (CliffordAlgebra Q))) (by simpa using hmul)
    change (⅟(2 : F) • QuadraticMap.polar Q (v - w) u) = 0
    rw [hpolar, smul_zero]
  let act (x : spinGroup Q) : V →ₗ[F] V :=
    { toFun := fun y =>
        Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
          (Q := Q) (x := spinGroup.toUnits x) x.2 y)
      map_add' := fun y₁ y₂ => hι (by
        have h1 := Classical.choose_spec (spinGroup.conjAct_smul_ι_mem_range_ι
          (Q := Q) (x := spinGroup.toUnits x) x.2 y₁)
        have h2 := Classical.choose_spec (spinGroup.conjAct_smul_ι_mem_range_ι
          (Q := Q) (x := spinGroup.toUnits x) x.2 y₂)
        have h12 := Classical.choose_spec (spinGroup.conjAct_smul_ι_mem_range_ι
          (Q := Q) (x := spinGroup.toUnits x) x.2 (y₁ + y₂))
        calc
          CliffordAlgebra.ι Q (Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
              (Q := Q) (x := spinGroup.toUnits x) x.2 (y₁ + y₂)))
              = ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q (y₁ + y₂) := h12
          _ = ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q y₁ +
              ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q y₂ := by
                rw [map_add, smul_add]
          _ = CliffordAlgebra.ι Q (Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
                (Q := Q) (x := spinGroup.toUnits x) x.2 y₁)) +
              CliffordAlgebra.ι Q (Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
                (Q := Q) (x := spinGroup.toUnits x) x.2 y₂)) :=
                congrArg₂ (· + ·) h1.symm h2.symm
          _ = CliffordAlgebra.ι Q (Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
                (Q := Q) (x := spinGroup.toUnits x) x.2 y₁) +
              Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
                (Q := Q) (x := spinGroup.toUnits x) x.2 y₂)) := (map_add _ _ _).symm)
      map_smul' := fun c y => hι (by
        have h1 := Classical.choose_spec (spinGroup.conjAct_smul_ι_mem_range_ι
          (Q := Q) (x := spinGroup.toUnits x) x.2 y)
        have hc := Classical.choose_spec (spinGroup.conjAct_smul_ι_mem_range_ι
          (Q := Q) (x := spinGroup.toUnits x) x.2 (c • y))
        calc
          CliffordAlgebra.ι Q (Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
              (Q := Q) (x := spinGroup.toUnits x) x.2 (c • y)))
              = ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q (c • y) := hc
          _ = c • (ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q y) := by
                rw [map_smul, smul_comm]
          _ = c • CliffordAlgebra.ι Q (Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
                (Q := Q) (x := spinGroup.toUnits x) x.2 y)) :=
                congrArg (c • ·) h1.symm
          _ = CliffordAlgebra.ι Q ((RingHom.id F) c •
              Classical.choose (spinGroup.conjAct_smul_ι_mem_range_ι
                (Q := Q) (x := spinGroup.toUnits x) x.2 y)) := by
                rw [RingHom.id_apply, map_smul]) }
  have hact_spec : ∀ (x : spinGroup Q) (y : V),
      CliffordAlgebra.ι Q (act x y) =
        ConjAct.toConjAct (spinGroup.toUnits x) • CliffordAlgebra.ι Q y := fun x y =>
    Classical.choose_spec (spinGroup.conjAct_smul_ι_mem_range_ι
      (Q := Q) (x := spinGroup.toUnits x) x.2 y)
  { toFun := fun x =>
      { toFun := act x
        invFun := act x⁻¹
        map_add' := (act x).map_add
        map_smul' := (act x).map_smul
        left_inv := fun y => hι (by
          rw [hact_spec x⁻¹, hact_spec x, map_inv, map_inv, inv_smul_smul])
        right_inv := fun y => hι (by
          rw [hact_spec x, hact_spec x⁻¹, map_inv, map_inv, smul_inv_smul]) }
    map_one' := LinearEquiv.ext fun y => hι (by
      change CliffordAlgebra.ι Q (act 1 y) = CliffordAlgebra.ι Q y
      rw [hact_spec 1 y]
      simp)
    map_mul' := fun x₁ x₂ => LinearEquiv.ext fun y => hι (by
      change CliffordAlgebra.ι Q (act (x₁ * x₂) y) = CliffordAlgebra.ι Q (act x₁ (act x₂ y))
      rw [hact_spec (x₁ * x₂) y, hact_spec x₁ (act x₂ y), hact_spec x₂ y,
        map_mul, map_mul, mul_smul]) }

/-- The subgroup `Ω(Q) ≤ GL(V)` defined as the image of `spinGroup Q`
under `spinHom`. -/
noncomputable def omegaGroup {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V)
    (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft) :
    Subgroup (V ≃ₗ[F] V) :=
  (spinHom Q hQ).range

/-- Exact characterization of Parts A and B of MathOverflow 355150. -/
theorem main :
    ∀ (F : Type*) [Field F] [Fintype F]
      (m : ℕ) (hm : 3 ≤ m) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
      (hqm : ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 4])
      [Invertible (2 : F)]
      (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (hdim : Module.finrank F V = 2 * m)
      (Q : QuadraticForm F V)
      (hQ : (QuadraticMap.associated (R := F) Q).SeparatingLeft)
      (htype : (∃ S : Submodule F V, Module.finrank F S = m ∧ ∀ v ∈ S, Q v = 0) ↔ ε = 1),
      (Nat.card (Subgroup.center (spinGroup Q)) = 4 ∧
        ((∃ z : spinGroup Q,
            Subgroup.zpowers z = Subgroup.center (spinGroup Q)) ↔ Odd m) ∧
        (∀ z : spinGroup Q,
          Subgroup.zpowers z = Subgroup.center (spinGroup Q) →
          ((∃ g : spinGroup Q, g * g = z) ↔
            ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8])) ∧
        (∀ z ∈ Subgroup.center (spinGroup Q),
          (∃ g : spinGroup Q, g * g = z) ↔
            (spinHom Q hQ z = 1 ∨ ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8]))) ∧
      (∃ z₀ : omegaGroup Q hQ,
        z₀ ∈ Subgroup.center (omegaGroup Q hQ) ∧
        orderOf z₀ = 2 ∧
        (∀ z ∈ Subgroup.center (omegaGroup Q hQ), z = 1 ∨ z = z₀) ∧
        ((∃ g : omegaGroup Q hQ, g * g = z₀) ↔
          ((Fintype.card F : ℤ) ^ m) ≡ ε [ZMOD 8])) := by
  sorry

end OMA.S_mo_355150
