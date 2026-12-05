import OMAStatements.S_mo_354277

/-!
Elementary standard linear Poisson example: over Q[x,y], {x,y}=y and I=(y).
The induced quotient bracket is zero; no classification or novelty is claimed.
Source: HCH, MathOverflow354277, CC BY-SA (unrefereed, no DOI).
Statement and definitions: @ChaloupeMusic, PR91806.
Independent Lean code, including coefficientwise mixed-partial commutation,
Jacobi, both derivation identities, and a forced nonzero structure coefficient.
Mathlib partial derivatives: Shing Tak Lam and Yury Kudryashov
(copyright Johannes Hölzl), Apache-2.0 software.
-/

namespace D8Poisson
open MvPolynomial OMA.S_mo_354277

abbrev P := MvPolynomial (Fin 2) ℚ

lemma pd_comm (i j : Fin 2) (a : P) : pderiv i (pderiv j a)=pderiv j (pderiv i a) := by
  classical
  by_cases hij : i=j
  · rw [hij]
  apply MvPolynomial.ext
  intro m
  simp only [coeff_pderiv]
  simp [Finsupp.add_apply,Finsupp.single_apply,hij,Ne.symm hij,
    add_assoc,add_comm,add_left_comm,mul_assoc,mul_comm,mul_left_comm]

noncomputable def bracket : P →ₗ[ℚ] P →ₗ[ℚ] P where
  toFun a := {
    toFun b := X 1 * (pderiv 0 a * pderiv 1 b-pderiv 1 a * pderiv 0 b)
    map_add' := by
      intro b c
      simp only [map_add]
      ring
    map_smul' := by
      intro r b
      simp only [Derivation.map_smul,RingHom.id_apply]
      simp only [MvPolynomial.smul_eq_C_mul]
      ring }
  map_add' := by
    intro a c
    apply LinearMap.ext
    intro b
    change X 1*(pderiv 0 (a+c)*pderiv 1 b-pderiv 1 (a+c)*pderiv 0 b) =
      X 1*(pderiv 0 a*pderiv 1 b-pderiv 1 a*pderiv 0 b) +
      X 1*(pderiv 0 c*pderiv 1 b-pderiv 1 c*pderiv 0 b)
    simp only [map_add]
    ring
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro b
    change X 1*(pderiv 0 (r • a)*pderiv 1 b-pderiv 1 (r • a)*pderiv 0 b) =
      r • (X 1*(pderiv 0 a*pderiv 1 b-pderiv 1 a*pderiv 0 b))
    simp only [Derivation.map_smul,RingHom.id_apply]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

lemma bracket_apply (a b : P) :
    bracket a b=X 1*(pderiv 0 a*pderiv 1 b-pderiv 1 a*pderiv 0 b) := rfl

lemma alternating (a : P) : bracket a a=0 := by
  simp only [bracket_apply]
  ring

lemma jacobi (a b c : P) :
    bracket a (bracket b c)+bracket b (bracket c a)+bracket c (bracket a b)=0 := by
  simp [bracket_apply,pderiv_mul,map_sub]
  rw [pd_comm 1 0 a,pd_comm 1 0 b,pd_comm 1 0 c]
  ring

lemma leibniz_right (a b c : P) : bracket a (b*c)=bracket a b*c+b*bracket a c := by
  simp only [bracket_apply]
  simp only [pderiv_mul]
  ring

lemma leibniz_left (a b c : P) : bracket (a*b) c=bracket a c*b+a*bracket b c := by
  simp only [bracket_apply]
  simp only [pderiv_mul]
  ring

lemma poisson : IsPoissonBracket ℚ P bracket :=
  ⟨alternating,jacobi,leibniz_right,leibniz_left⟩

end D8Poisson

namespace D8Poisson
open MvPolynomial OMA.S_mo_354277

noncomputable def generators : Fin 1 → P := fun _ => X 1

noncomputable def structureCoeff (i : Fin 2) (_j _k : Fin 1) : P := if i=0 then 1 else 0

lemma poisson_ideal : IsPoissonIdeal bracket (Ideal.span (Set.range generators)) := by
  intro a ha b
  have hy : (X 1 : P)∈Ideal.span (Set.range generators) :=
    Ideal.subset_span ⟨0,rfl⟩
  rw [bracket_apply]
  exact Ideal.mul_mem_right _ _ hy

lemma structure_family : IsStructureFamily bracket generators structureCoeff := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [generators,structureCoeff,bracket_apply]

lemma forced_nonzero (Z : Fin 2 → Fin 1 → Fin 1 → P)
    (hZ : IsStructureFamily bracket generators Z) : ∃ i j k, Z i j k≠0 := by
  refine ⟨0,0,0,?_⟩
  intro hz
  have h := hZ 0 0
  have hy : (X 1 : P)=0 := by
    simpa [generators,bracket_apply,hz] using h
  exact (MvPolynomial.X_ne_zero (1 : Fin 2)) hy

lemma full :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (n m : ℕ)
      (br : MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K)
      (f : Fin m → MvPolynomial (Fin n) K),
      IsPoissonBracket K (MvPolynomial (Fin n) K) br ∧
      IsPoissonIdeal br (Ideal.span (Set.range f)) ∧
      (∃ Z, IsStructureFamily br f Z) ∧
      ∀ Z, IsStructureFamily br f Z → ∃ i j k, Z i j k≠0 := by
  exact ⟨ℚ,inferInstance,inferInstance,2,1,bracket,generators,poisson,
    poisson_ideal,⟨structureCoeff,structure_family⟩,forced_nonzero⟩

end D8Poisson


theorem OMA.solution : type_of% @OMA.S_mo_354277.main := by
  exact D8Poisson.full
