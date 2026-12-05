import OMAStatements.S_mo_417354
import Mathlib

namespace OMA.P_mo_417354

open Matrix

/-- The transvection `1 + c E_{01}` as an element of `GL_2(F)`. -/
def tv {F : Type} [Field F] (c : F) : GL (Fin 2) F :=
  ⟨transvection 0 1 c, transvection 0 1 (-c),
    by rw [transvection_mul_transvection_same _ _ (by decide)]; simp,
    by rw [transvection_mul_transvection_same _ _ (by decide)]; simp⟩

/-- The homomorphism `c ↦ 1 + c E_{01}` from the additive group of `F`. -/
def T {F : Type} [Field F] : Multiplicative F →* GL (Fin 2) F where
  toFun c := tv (Multiplicative.toAdd c)
  map_one' := by ext : 1; simp [tv]
  map_mul' a b := by
    ext : 1
    simp [tv, transvection_mul_transvection_same _ _ (show (0 : Fin 2) ≠ 1 by decide)]

lemma trace_tv {F : Type} [Field F] (c : F) :
    Matrix.trace ((tv c : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 + 1 := by
  simp [tv, transvection]
  norm_num

/-- Conjugation of `1 + c E_{01}`. -/
lemma conj_tv {F : Type} [Field F] (g : GL (Fin 2) F) (c : F) :
    ((g * tv c * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      1 + c • ((g : Matrix (Fin 2) (Fin 2) F) * Matrix.single 0 1 1 *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) := by
  have hg : (g : Matrix (Fin 2) (Fin 2) F) * ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
      = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hs : Matrix.single (0 : Fin 2) (1 : Fin 2) c = c • Matrix.single 0 1 (1 : F) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  simp only [Units.val_mul, tv, transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    hg, hs, Matrix.mul_smul, Matrix.smul_mul]

lemma conj_single_ne_zero {F : Type} [Field F] (g : GL (Fin 2) F) :
    (g : Matrix (Fin 2) (Fin 2) F) * Matrix.single 0 1 1 *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ≠ 0 := by
  intro h
  have hgi : ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F)
      = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : F) = 0 := by
    have e := congrArg (fun M => ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
      (g : Matrix (Fin 2) (Fin 2) F)) h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at e
    rw [← e, Matrix.mul_assoc, Matrix.mul_assoc, hgi, Matrix.mul_one, ← Matrix.mul_assoc, hgi,
      Matrix.one_mul]
  have h01 := congrFun (congrFun this 0) 1
  simp at h01

/-- The general disproof: if `t ∉ K`, the representation `(a, b) ↦ 1 + (a + b t) E_{01}` cannot be
conjugated into `K`. -/
lemma not_conj {F : Type} [Field F] (K : Subfield F) (t : F) (ht : t ∉ K)
    (g : GL (Fin 2) F)
    (h : ∀ c ∈ ({1, t} : Set F) , ∀ i j : Fin 2,
      ((g * tv c * g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j ∈ K) : False := by
  set C := (g : Matrix (Fin 2) (Fin 2) F) * Matrix.single 0 1 1 *
        ((g⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) with hC
  have hne : C ≠ 0 := conj_single_ne_zero g
  obtain ⟨i, j, hij⟩ : ∃ i j, C i j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Matrix.ext hcon)
  have h1 := h 1 (by simp) i j
  have ht' := h t (by simp) i j
  rw [conj_tv] at h1 ht'
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, ← hC] at h1 ht'
  have hone : (1 : Matrix (Fin 2) (Fin 2) F) i j ∈ K := by
    rw [Matrix.one_apply]; split_ifs
    · exact K.one_mem
    · exact K.zero_mem
  have hCK : C i j ∈ K := by
    have := K.sub_mem h1 hone
    simpa using this
  have htCK : t * C i j ∈ K := by
    have := K.sub_mem ht' hone
    simpa using this
  apply ht
  have := K.div_mem htCK hCK
  rwa [mul_div_assoc, div_self hij, mul_one] at this

end OMA.P_mo_417354

open OMA.P_mo_417354 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417354.main) := by
  intro hmain
  let F := AlgebraicClosure (ZMod 2)
  let φ := algebraMap (ZMod 2) F
  let K : Subfield F := φ.fieldRange
  have hKfin : Finite K := by
    have : (K : Set F) = Set.range φ := RingHom.coe_fieldRange φ
    exact (this ▸ Set.finite_range φ : (K : Set F).Finite).to_subtype
  -- a root of X^2 + X + 1, which is not in the prime field
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F) (by
      have hd : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial F).degree = 2 := by
        compute_degree!
      rw [hd]; decide)
  have htK : t ∉ K := by
    rintro ⟨c, hc⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at ht
    rw [← hc] at ht
    have : φ (c ^ 2 + c + 1) = φ 0 := by
      rw [map_add, map_add, map_pow, map_one, map_zero]; exact ht
    have h0 := φ.injective this
    revert h0
    fin_cases c <;> decide
  let f : ZMod 2 × ZMod 2 →+ F :=
    { toFun := fun p => φ p.1 + φ p.2 * t
      map_zero' := by simp
      map_add' := by intro a b; simp only [Prod.fst_add, Prod.snd_add, map_add]; ring }
  let ρ : Multiplicative (ZMod 2 × ZMod 2) →* GL (Fin 2) F :=
    T.comp (AddMonoidHom.toMultiplicative f)
  have hρ : ∀ x, ρ x = tv (f (Multiplicative.toAdd x)) := fun x => rfl
  obtain ⟨g, hg⟩ := hmain (Multiplicative (ZMod 2 × ZMod 2)) F K hKfin 2 ρ (by
    intro x
    rw [hρ, trace_tv]
    exact K.add_mem K.one_mem K.one_mem)
  apply not_conj K t htK g
  intro c hc i j
  rcases hc with rfl | rfl
  · have := hg (Multiplicative.ofAdd (1, 0)) i j
    rw [hρ] at this
    simpa [f] using this
  · have := hg (Multiplicative.ofAdd (0, 1)) i j
    rw [hρ] at this
    simpa [f] using this
