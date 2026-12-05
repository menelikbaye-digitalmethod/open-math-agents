import OMAStatements.S_mo_309135

namespace OMA.P309135

open Matrix

abbrev T (n : ℕ) := { p : Fin n × Fin n // p.1 ≤ p.2 }

theorem card_T (n : ℕ) : Fintype.card (T n) = (n + 1).choose 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin n)), Sym2.card, Fintype.card_fin]

theorem hasEig_of_real {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (c : ℝ)
    (hv : v ≠ 0) (h : A *ᵥ v = c • v) :
    Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) (algebraMap ℝ ℂ c) := by
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun i => algebraMap ℝ ℂ (v i))
  rw [Module.End.hasEigenvector_iff]
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    funext i
    show (A.map (algebraMap ℝ ℂ) *ᵥ ((algebraMap ℝ ℂ) ∘ v)) i = _
    rw [← RingHom.map_mulVec (algebraMap ℝ ℂ) A v i, h]
    simp
  · intro h0
    apply hv
    funext i
    have := congrFun h0 i
    simpa using this

theorem sym_good {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.transpose = A) (h0 : A ≠ 0) :
    ∃ μ : ℂ, μ ≠ 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ := by
  have hH : A.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  have hne : hH.eigenvalues ≠ 0 := fun h => h0 (hH.eigenvalues_eq_zero_iff.1 h)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  refine ⟨algebraMap ℝ ℂ (hH.eigenvalues j), by simpa using hj, ?_⟩
  apply hasEig_of_real A _ _ ?_ (hH.mulVec_eigenvectorBasis j)
  intro h
  apply hH.eigenvectorBasis.orthonormal.ne_zero j
  ext i
  simpa using congrFun h i

theorem lower_noeig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, i ≤ j → A i j = 0)
    (μ : ℂ) (hμ : μ ≠ 0) :
    ¬ Module.End.HasEigenvalue (Matrix.toLin' (A.map (algebraMap ℝ ℂ))) μ := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff] at hv
  obtain ⟨hv1, hv2⟩ := hv
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv1
  apply hv2
  have key : ∀ k : ℕ, ∀ i : Fin n, i.val = k → v i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      have e := congrFun hv1 i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at e
      have hs : ∑ j, algebraMap ℝ ℂ (A i j) * v j = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rcases lt_or_ge j i with hji | hij
        · rw [ih j.val (by rw [← hi]; exact hji) j rfl, mul_zero]
        · rw [hA i j hij, map_zero, zero_mul]
      rw [hs] at e
      exact (mul_eq_zero.1 e.symm).resolve_left hμ
  funext i
  exact key i.val i rfl

noncomputable def ψ (n : ℕ) : (T n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun f := Matrix.of fun i j => if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩
  map_add' f g := by
    ext i j
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> rfl
  map_smul' c f := by
    ext i j
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> rfl

theorem ψ_inj (n : ℕ) : Function.Injective (ψ n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  funext p
  have := congrFun (congrFun hf p.1.1) p.1.2
  simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.zero_apply] at this
  rw [dif_pos p.2] at this
  exact this

theorem ψ_symm (n : ℕ) (f : T n → ℝ) : (ψ n f).transpose = ψ n f := by
  ext i j
  simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : j ≤ i <;> by_cases h2 : i ≤ j
  · have : i = j := le_antisymm h2 h1
    subst this
    rfl
  · rw [dif_pos h1, dif_neg h2]
  · rw [dif_neg h1, dif_pos h2]
  · exact absurd (le_of_not_ge h1) h2

def φ (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (T n → ℝ) where
  toFun A p := A p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end OMA.P309135

open OMA.P309135 in
theorem OMA.solution : type_of% @OMA.S_mo_309135.main := by
  intro n
  constructor
  · refine ⟨LinearMap.range (ψ n), ?_, ?_⟩
    · rintro A ⟨f, rfl⟩ h0
      exact sym_good _ (ψ_symm n f) h0
    · rw [LinearMap.finrank_range_of_inj (ψ_inj n), Module.finrank_fintype_fun_eq_card,
        card_T]
  · rintro d ⟨V, hV, rfl⟩
    have hinj : Function.Injective ((φ n).domRestrict V) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hne
      have hx0 : (x : Matrix (Fin n) (Fin n) ℝ) ≠ 0 := fun h => hne (Subtype.ext h)
      obtain ⟨μ, hμ, he⟩ := hV x x.2 hx0
      apply lower_noeig (x : Matrix (Fin n) (Fin n) ℝ) ?_ μ hμ he
      intro i j hij
      have := congrFun hx ⟨(i, j), hij⟩
      exact this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, card_T] at this
    exact this
