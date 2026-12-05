import OMAStatements.S_mo_154658

namespace MO154658

open OMA.S_mo_154658
open MvPolynomial

abbrev P := MvPolynomial (Fin 2) ℂ

-- The substitution y ↦ y², x ↦ xy sends y^a x^b to y^(2a+b) x^b.
noncomputable def exponents : (Fin 2 →₀ ℕ) →+ (Fin 2 →₀ ℕ) where
  toFun m := Finsupp.single 0 (2 * m 0 + m 1) + Finsupp.single 1 (m 1)
  map_zero' := by simp
  map_add' m n := by
    ext i
    fin_cases i <;> simp [mul_add]
    omega

lemma exponents_injective : Function.Injective exponents := by
  intro m n h
  have h0 : 2 * m 0 + m 1 = 2 * n 0 + n 1 := by
    simpa [exponents] using congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
  have h1 : m 1 = n 1 := by
    simpa [exponents] using congrArg (fun a : Fin 2 →₀ ℕ => a 1) h
  ext i
  fin_cases i
  · change m 0 = n 0
    omega
  · exact h1

noncomputable def onPolynomials : P →ₐ[ℂ] P :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ exponents

lemma onPolynomials_injective : Function.Injective onPolynomials :=
  AddMonoidAlgebra.mapDomain_injective exponents_injective

lemma onPolynomials_X_zero : onPolynomials (X 0) = X 0 ^ 2 := by
  change AddMonoidAlgebra.mapDomain exponents
    (.single (Finsupp.single 0 1) 1) = (AddMonoidAlgebra.single (Finsupp.single 0 1) (1 : ℂ)) ^ 2
  simp only [AddMonoidAlgebra.mapDomain_single, pow_two, AddMonoidAlgebra.single_mul_single,
    mul_one]
  congr 1
  ext i
  fin_cases i <;> simp [exponents]

lemma onPolynomials_X_one : onPolynomials (X 1) = X 0 * X 1 := by
  change AddMonoidAlgebra.mapDomain exponents
    (.single (Finsupp.single 1 1) 1) = X 0 * X 1
  rw [AddMonoidAlgebra.mapDomain_single, X, X, ← single_eq_monomial, ← single_eq_monomial,
    AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  simp [exponents]

noncomputable def embeddingPolys : P →ₐ[ℂ] K 2 :=
  (IsScalarTower.toAlgHom ℂ P (K 2)).comp onPolynomials

lemma embeddingPolys_injective : Function.Injective embeddingPolys :=
  (IsFractionRing.injective P (K 2)).comp onPolynomials_injective

noncomputable def embedding : K 2 →ₐ[ℂ] K 2 :=
  IsFractionRing.liftAlgHom embeddingPolys_injective

lemma embedding_apply_polynomial (p : P) :
    embedding (algebraMap P (K 2) p) = algebraMap P (K 2) (onPolynomials p) :=
  IsFractionRing.lift_algebraMap embeddingPolys_injective p

lemma embedding_y : embedding (t 2 0) = t 2 0 ^ 2 := by
  simp only [t, embedding_apply_polynomial, onPolynomials_X_zero, map_pow]

lemma embedding_x : embedding (t 2 1) = t 2 0 * t 2 1 := by
  simp only [t, embedding_apply_polynomial, onPolynomials_X_one, map_mul]

noncomputable def swap : K 2 ≃ₐ[ℂ] K 2 :=
  IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1))

lemma swap_y : swap (t 2 0) = t 2 1 := by
  simp [swap, t]

lemma swap_x : swap (t 2 1) = t 2 0 := by
  simp [swap, t]

noncomputable abbrev x : K 2 := t 2 1
noncomputable abbrev y : K 2 := t 2 0
noncomputable abbrev f : K 2 := y + x ^ 2 / y
noncomputable def L : IntermediateField ℂ (K 2) := IntermediateField.adjoin ℂ {x, f}

lemma var_ne_zero (i : Fin 2) : t 2 i ≠ 0 := by
  simpa only [t, map_zero] using (IsFractionRing.injective P (K 2)).ne (MvPolynomial.X_ne_zero i)

lemma x_mem : x ∈ L := IntermediateField.mem_adjoin_pair_left ℂ x f
lemma f_mem : f ∈ L := IntermediateField.mem_adjoin_pair_right ℂ x f

lemma scalar_apply_var (c : ℂ) (σ : K 2 ≃ₐ[ℂ] K 2)
    (h : IsSubst 2 (Matrix.scalar (Fin 2) c) σ) (j : Fin 2) :
    σ (t 2 j) = algebraMap ℂ (K 2) c * t 2 j := by
  simpa [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite, ite_mul] using h j

lemma scalar_invariance (c : ℂ) (σ : K 2 ≃ₐ[ℂ] K 2)
    (h : IsSubst 2 (Matrix.scalar (Fin 2) c) σ) :
    ∀ z ∈ L, σ z ∈ L := by
  have hx := scalar_apply_var c σ h 1
  have hy := scalar_apply_var c σ h 0
  have hy0 : y ≠ 0 := var_ne_zero 0
  have hc : algebraMap ℂ (K 2) c ≠ 0 := by
    intro hz
    exact ((map_ne_zero σ).mpr hy0) (by simpa [hz] using hy)
  have hf : σ f = algebraMap ℂ (K 2) c * f := by
    change σ (y + x ^ 2 / y) = _
    rw [map_add, map_div₀, map_pow, hx, hy]
    field_simp [hy0, hc]
  have hle : L ≤ L.comap σ.toAlgHom := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    change σ z ∈ L
    rcases (show z = x ∨ z = f by simpa using hz) with rfl | rfl
    · rw [hx]
      exact L.mul_mem (L.algebraMap_mem c) x_mem
    · rw [hf]
      exact L.mul_mem (L.algebraMap_mem c) f_mem
  exact fun z hz => hle hz

lemma linear_mul_y_ne_x_sq (a b : ℂ) :
    (algebraMap ℂ (K 2) a * y + algebraMap ℂ (K 2) b * x) * y ≠ x ^ 2 := by
  intro h
  have hp : ((C a * X 0 + C b * X 1) * X 0 : P) = (X 1) ^ 2 := by
    apply IsFractionRing.injective P (K 2)
    simpa only [map_add, map_mul, map_pow, t, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply] using h
  have he := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℂ)) hp
  simp at he

lemma fixes_y (σ : K 2 ≃ₐ[ℂ] K 2)
    (g : Matrix (Fin 2) (Fin 2) ℂ) (hsub : IsSubst 2 g σ)
    (hx : σ x = x) (hf : σ f = f) : σ y = y := by
  have hy : y ≠ 0 := var_ne_zero 0
  have hσy : σ y ≠ 0 := (map_ne_zero σ).mpr hy
  change σ (y + x ^ 2 / y) = y + x ^ 2 / y at hf
  rw [map_add, map_div₀, map_pow, hx] at hf
  field_simp [hy, hσy] at hf
  have hproduct : (σ y - y) * (σ y * y - x ^ 2) = 0 := by
    linear_combination hf
  rcases mul_eq_zero.mp hproduct with h | h
  · exact sub_eq_zero.mp h
  · have hl := hsub 0
    rw [Fin.sum_univ_two] at hl
    rw [hl] at h
    exact (linear_mul_y_ne_x_sq (g 0 0) (g 1 0) (sub_eq_zero.mp h)).elim

lemma y_not_mem : y ∉ L := by
  -- Both generators have symmetric images under the embedding.
  let E := (FixedBy.intermediateField ℂ (K 2) swap).comap embedding
  have hx : embedding x = y * x := embedding_x
  have hy : embedding y = y ^ 2 := embedding_y
  have hf : embedding f = y ^ 2 + x ^ 2 := by
    change embedding (y + x ^ 2 / y) = _
    rw [map_add, map_div₀, map_pow, hx, hy]
    field_simp [var_ne_zero 0]
  have hLE : L ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    change swap (embedding z) = embedding z
    rcases (show z = x ∨ z = f by simpa using hz) with rfl | rfl
    · rw [hx, map_mul, swap_x, swap_y, mul_comm]
    · rw [hf, map_add, map_pow, map_pow, swap_x, swap_y, add_comm]
  intro h
  have he : swap (embedding y) = embedding y := hLE h
  rw [hy, map_pow, swap_y] at he
  have hp : (MvPolynomial.X 1 : P) ^ 2 = MvPolynomial.X 0 ^ 2 := by
    apply IsFractionRing.injective P (K 2)
    simpa only [map_pow, t] using he
  have hs := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℂ)) hp
  simp at hs

end MO154658

open MO154658

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154658.main) := by
  intro h
  obtain ⟨H, hlinear, hfield⟩ := h 2 (by norm_num) L scalar_invariance
  apply y_not_mem
  rw [hfield, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨g, hg⟩ := hlinear σ hσ
  have hx : x ∈ IntermediateField.fixedField H := hfield ▸ x_mem
  have hf : f ∈ IntermediateField.fixedField H := hfield ▸ f_mem
  exact fixes_y σ g hg
    ((IntermediateField.mem_fixedField_iff H x).mp hx σ hσ)
    ((IntermediateField.mem_fixedField_iff H f).mp hf σ hσ)
