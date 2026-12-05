import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3

-- Credit: @theopavlove
-- H1 is the algebraic input: coordinates on the 3-torsion and the determinant
-- part of the Weil pairing over the field of third roots of unity.
-- H2 is the residual eigenform extraction: deplete at the excluded primes,
-- use the Hecke relations away from them and lift the residual eigensystem by
-- Deligne–Serre. A coefficient congruence for an arbitrary form is not itself
-- a characteristic-zero eigenform hypothesis.
-- H3 is the modularity lift, with a normalized Hecke eigenform witness and the
-- p = 3 Taylor–Wiles condition expressed by absence of invariant lines after
-- scalar extension. The proof below derives the latter test from the given
-- witnesses, without classifying the subgroups of SL₂(𝔽₃).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1

open Matrix

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ e : (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker ≃+
      (Fin 2 → ZMod 3),
    ∃ R : Field.absoluteGaloisGroup ℚ → Matrix (Fin 2) (Fin 2) (ZMod 3),
      (∀ (σ : Field.absoluteGaloisGroup ℚ)
          (x : (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker)
          (hx : E.galoisRepresentation.ρ σ x ∈
            (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker),
        e ⟨E.galoisRepresentation.ρ σ x, hx⟩ = R σ *ᵥ e x) ∧
      (∀ σ, (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w) → (R σ).det = 1)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), (p = 3 ∨ p = 5) →
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = p ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (p : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧
      (∀ l n : ℕ, l.Prime → 1 ≤ n →
        a (l * n) + (if l ∣ N ∨ ¬l ∣ n then 0 else (l : ℂ) * a (n / l)) = a l * a n) ∧
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (p : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧
      ∃ c : ℕ → integralClosure ℤ ℂ,
        (∀ n : ℕ, 1 ≤ n → (c n : ℂ) = a n) ∧
        ∀ n : ℕ, 1 ≤ n → n.Coprime M → c n - (E.LFunction n : integralClosure ℤ ℂ) ∈ P

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), (p = 3 ∨ p = 5) →
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = p ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (p = 3 →
      ∃ e : (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker ≃+
        (Fin 2 → ZMod 3),
      ∃ R : Field.absoluteGaloisGroup ℚ → Matrix (Fin 2) (Fin 2) (ZMod 3),
        (∀ (σ : Field.absoluteGaloisGroup ℚ)
            (x : (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker)
            (hx : E.galoisRepresentation.ρ σ x ∈
              (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker),
          e ⟨E.galoisRepresentation.ρ σ x, hx⟩ = R σ *ᵥ e x) ∧
        ∀ L : Submodule (AlgebraicClosure (ZMod 3)) (Fin 2 → AlgebraicClosure (ZMod 3)),
          Module.finrank (AlgebraicClosure (ZMod 3)) L = 1 →
          ∃ σ, (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w) ∧
            ∃ v ∈ L, (R σ).map (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) *ᵥ v ∉ L) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧
      (∀ l n : ℕ, l.Prime → 1 ≤ n →
        a (l * n) + (if l ∣ N ∨ ¬l ∣ n then 0 else (l : ℂ) * a (n / l)) = a l * a n) ∧
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (p : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧
      ∃ c : ℕ → integralClosure ℤ ℂ,
        (∀ n : ℕ, 1 ≤ n → (c n : ℂ) = a n) ∧
        ∀ n : ℕ, 1 ≤ n → n.Coprime M → c n - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem det_sub_mul_ne_zero (A B : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hA : A.det = 1) (hB : B.det = 1) (hAB : A * B ≠ B * A) :
    (A * B - B * A).det ≠ 0 := by
  revert A B hA hB hAB
  decide

theorem no_common_eigenvector {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (A B : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hA : A.det = 1) (hB : B.det = 1) (hAB : A * B ≠ B * A)
    (v : Fin 2 → K) (a b : K)
    (ha : A.map (algebraMap (ZMod 3) K) *ᵥ v = a • v)
    (hb : B.map (algebraMap (ZMod 3) K) *ᵥ v = b • v) : v = 0 := by
  let f := algebraMap (ZMod 3) K
  let C := (A * B - B * A).map f
  have hdet : C.det ≠ 0 := by
    change (f.mapMatrix (A * B - B * A)).det ≠ 0
    rw [← f.map_det]
    exact (map_ne_zero f).mpr (det_sub_mul_ne_zero A B hA hB hAB)
  have hv : C *ᵥ v = 0 := by
    change (f.mapMatrix A) *ᵥ v = a • v at ha
    change (f.mapMatrix B) *ᵥ v = b • v at hb
    change (f.mapMatrix (A * B - B * A)) *ᵥ v = 0
    simp only [map_sub, map_mul, sub_mulVec, ← mulVec_mulVec, ha, hb,
      mulVec_smul, smul_smul, mul_comm b a, sub_self]
  exact (mulVec_injective_of_det_ne_zero hdet) (hv.trans (mulVec_zero C).symm)

theorem no_common_invariant_line {K : Type*} [Field K] [Algebra (ZMod 3) K]
    (A B : Matrix (Fin 2) (Fin 2) (ZMod 3))
    (hA : A.det = 1) (hB : B.det = 1) (hAB : A * B ≠ B * A)
    (L : Submodule K (Fin 2 → K)) (hL : Module.finrank K L = 1)
    (hAL : ∀ v ∈ L, A.map (algebraMap (ZMod 3) K) *ᵥ v ∈ L)
    (hBL : ∀ v ∈ L, B.map (algebraMap (ZMod 3) K) *ᵥ v ∈ L) : False := by
  have hne : L ≠ ⊥ := by
    intro e
    subst L
    rw [finrank_bot] at hL
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have he : L = K ∙ v := eq_span_singleton_of_mem_of_finrank_eq_one hL hv hv0
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (he ▸ hAL v hv)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (he ▸ hBL v hv)
  exact hv0 (no_common_eigenvector A B hA hB hAB v a b ha.symm hb.symm)

theorem galois_preserves_three (E : WeierstrassCurve.Affine ℚ)
    (σ : Field.absoluteGaloisGroup ℚ) (x : E.galoisRepresentation.V)
    (hx : x ∈ (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker) :
    E.galoisRepresentation.ρ σ x ∈
      (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker := by
  change (3 : ℕ) • x = 0 at hx
  change (3 : ℕ) • E.galoisRepresentation.ρ σ x = 0
  rw [← map_nsmul, hx, map_zero]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H2 := by
  intro hCoord hEigen hLift E inst p hp hirr hNonabelian hCongruence
  refine hLift E p hp hirr ?_ (hEigen E p hp hirr hCongruence)
  intro hp3
  obtain ⟨e, R, hcompat, hdet⟩ := hCoord E
  obtain ⟨σ, τ, hfix, x, hx, hneq⟩ := hNonabelian hp3
  have hσ : ∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.toAlgHom w = w :=
    fun w hw => (hfix w hw).1
  have hτ : ∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → τ.toAlgHom w = w :=
    fun w hw => (hfix w hw).2
  have hAB : R σ * R τ ≠ R τ * R σ := by
    intro h
    apply hneq
    let k := (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker
    have hxker : x ∈ k := by
      change (3 : ℕ) • x = 0
      exact hx
    let x₀ : k := ⟨x, hxker⟩
    let xσ : k := ⟨E.galoisRepresentation.ρ σ x, galois_preserves_three E σ x hxker⟩
    let xτ : k := ⟨E.galoisRepresentation.ρ τ x, galois_preserves_three E τ x hxker⟩
    let xστ : k := ⟨E.galoisRepresentation.ρ σ xτ, galois_preserves_three E σ xτ xτ.property⟩
    let xτσ : k := ⟨E.galoisRepresentation.ρ τ xσ, galois_preserves_three E τ xσ xσ.property⟩
    have hσx : e xσ = R σ *ᵥ e x₀ := hcompat σ x₀ _
    have hτx : e xτ = R τ *ᵥ e x₀ := hcompat τ x₀ _
    have hστ : e xστ = R σ *ᵥ e xτ := hcompat σ xτ _
    have hτσ : e xτσ = R τ *ᵥ e xσ := hcompat τ xσ _
    have hEq : xστ = xτσ := e.injective (by rw [hστ, hτσ, hσx, hτx, mulVec_mulVec, mulVec_mulVec, h])
    exact congrArg Subtype.val hEq
  refine ⟨e, R, hcompat, ?_⟩
  intro L hL
  by_contra! no
  exact no_common_invariant_line (R σ) (R τ) (hdet σ hσ) (hdet τ hτ) hAB L hL
    (no σ hσ) (no τ hτ)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1
