import OMAStatements.S_mo_220581

namespace OMA.P_mo_220581

open MvPolynomial OMA.S_mo_220581

/-- The six quadratic monomials in three variables. -/
noncomputable def q : Fin 6 → MvPolynomial (Fin 3) ℂ :=
  ![X 0 ^ 2, X 1 ^ 2, X 2 ^ 2, X 0 * X 1, X 0 * X 2, X 1 * X 2]

/-- Pullback of polynomials along the Veronese map. -/
noncomputable def phi : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := aeval q

theorem q_hom : ∀ i, (q i).IsHomogeneous 2 := by
  have h := isHomogeneous_X ℂ (σ := Fin 3)
  intro i
  fin_cases i
  · exact (h 0).pow 2
  · exact (h 1).pow 2
  · exact (h 2).pow 2
  · exact (h 0).mul (h 1)
  · exact (h 0).mul (h 2)
  · exact (h 1).mul (h 2)

theorem phi_eval (x : Fin 3 → ℂ) (p : MvPolynomial (Fin 6) ℂ) :
    eval x (phi p) = aeval (veronese x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [phi]
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    fin_cases i <;> simp [phi, q, veronese]

theorem mem_iff (d : ℕ) (p : MvPolynomial (Fin 6) ℂ) :
    p ∈ vanishingForms d ↔ p.IsHomogeneous d ∧ phi p = 0 := by
  simp only [vanishingForms, Submodule.mem_inf, mem_homogeneousSubmodule, Submodule.mem_iInf,
    LinearMap.mem_ker, AlgHom.toLinearMap_apply]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h x => ?_⟩
  · apply MvPolynomial.funext
    intro x
    rw [phi_eval, h x]
    simp
  · rw [← phi_eval, h, map_zero]

theorem surj_aux : ∀ d a b c : ℕ, a + b + c = 2 * d →
    ∃ p : MvPolynomial (Fin 6) ℂ, p.IsHomogeneous d ∧
      phi p = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
  intro d
  induction d with
  | zero =>
    intro a b c h
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    exact ⟨1, isHomogeneous_one _ _, by simp⟩
  | succ d ih =>
    intro a b c h
    have step : ∀ (k : Fin 6) (a' b' c' : ℕ), a' + b' + c' = 2 * d →
        q k * (X 0 ^ a' * X 1 ^ b' * X 2 ^ c') = X 0 ^ a * X 1 ^ b * X 2 ^ c →
        ∃ p : MvPolynomial (Fin 6) ℂ, p.IsHomogeneous (d + 1) ∧
          phi p = X 0 ^ a * X 1 ^ b * X 2 ^ c := by
      intro k a' b' c' h' e
      obtain ⟨p, hp, hpe⟩ := ih a' b' c' h'
      refine ⟨X k * p, ?_, ?_⟩
      · have := (isHomogeneous_X ℂ k).mul hp
        rwa [add_comm] at this
      · rw [map_mul, hpe, ← e]
        simp [phi]
    by_cases ha : 2 ≤ a
    · obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le' ha
      exact step 0 a' b c (by omega) (by simp [q]; ring)
    by_cases hb : 2 ≤ b
    · obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
      exact step 1 a b' c (by omega) (by simp [q]; ring)
    by_cases hc : 2 ≤ c
    · obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc
      exact step 2 a b c' (by omega) (by simp [q]; ring)
    have hd : d = 0 := by omega
    subst hd
    have h3 : (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 0 ∧ b = 1 ∧ c = 1) := by
      omega
    rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact step 3 0 0 0 rfl (by simp [q])
    · exact step 4 0 0 0 rfl (by simp [q])
    · exact step 5 0 0 0 rfl (by simp [q])

theorem surj (d : ℕ) (g : MvPolynomial (Fin 3) ℂ) (hg : g ∈ homogeneousSubmodule (Fin 3) ℂ (2 * d)) :
    ∃ p : MvPolynomial (Fin 6) ℂ, p.IsHomogeneous d ∧ phi p = g := by
  have key : homogeneousSubmodule (Fin 3) ℂ (2 * d) ≤
      (homogeneousSubmodule (Fin 6) ℂ d).map phi.toLinearMap := by
    have e : homogeneousSubmodule (Fin 3) ℂ (2 * d) =
        restrictSupport ℂ {m : Fin 3 →₀ ℕ | m.degree = 2 * d} :=
      homogeneousSubmodule_eq_finsupp_supported _ _ _
    rw [e, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    have hm' : m 0 + m 1 + m 2 = 2 * d := by
      have := hm
      rw [Set.mem_ofPred_eq, Finsupp.degree_eq_sum, Fin.sum_univ_three] at this
      exact this
    obtain ⟨p, hp, hpe⟩ := surj_aux d (m 0) (m 1) (m 2) hm'
    refine ⟨p, hp, ?_⟩
    show phi.toLinearMap p = monomial m 1
    rw [AlgHom.toLinearMap_apply, hpe, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_three]
    simp
  obtain ⟨p, hp, hpe⟩ := key hg
  exact ⟨p, hp, hpe⟩

theorem finrank_hom (n k : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin n) ℂ k) = (n + k - 1).choose k := by
  have e : homogeneousSubmodule (Fin n) ℂ k =
      restrictSupport ℂ {m : Fin n →₀ ℕ | m.degree = k} :=
    homogeneousSubmodule_eq_finsupp_supported _ _ _
  rw [e, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ _), Nat.card_coe_set_eq]
  have hs : {m : Fin n →₀ ℕ | m.degree = k} =
      ↑((Finset.univ : Finset (Fin n)).finsuppAntidiag k) := by
    ext f
    simp [Finsupp.degree_eq_sum]
  rw [hs, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

theorem key (d : ℕ) :
    Module.finrank ℂ (vanishingForms d) + (2 * d + 2).choose 2 = (d + 5).choose 5 := by
  have hmap : ∀ p ∈ homogeneousSubmodule (Fin 6) ℂ d,
      phi.toLinearMap p ∈ homogeneousSubmodule (Fin 3) ℂ (2 * d) :=
    fun p hp => IsHomogeneous.aeval hp q q_hom
  have : Module.Finite ℂ (homogeneousSubmodule (Fin 6) ℂ d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  have hk : (LinearMap.ker (phi.toLinearMap.restrict hmap)).map
      (homogeneousSubmodule (Fin 6) ℂ d).subtype = vanishingForms d := by
    ext p
    rw [mem_iff]
    constructor
    · rintro ⟨⟨y, hy⟩, hy2, rfl⟩
      exact ⟨hy, congrArg Subtype.val (LinearMap.mem_ker.1 hy2)⟩
    · rintro ⟨hp, e⟩
      exact ⟨⟨p, hp⟩, LinearMap.mem_ker.2 (Subtype.ext e), rfl⟩
  have hr : LinearMap.range (phi.toLinearMap.restrict hmap) = ⊤ := by
    apply LinearMap.range_eq_top.2
    rintro ⟨g, hg⟩
    obtain ⟨p, hp, e⟩ := surj d g hg
    exact ⟨⟨p, hp⟩, Subtype.ext e⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (phi.toLinearMap.restrict hmap)
  rw [hr, finrank_top, (Submodule.equivSubtypeMap _ _).finrank_eq, hk, finrank_hom,
    finrank_hom] at h1
  have e1 : (3 + 2 * d - 1).choose (2 * d) = (2 * d + 2).choose 2 := by
    rw [show 3 + 2 * d - 1 = 2 * d + 2 by omega, Nat.choose_symm_add]
  have e2 : (6 + d - 1).choose d = (d + 5).choose 5 := by
    rw [show 6 + d - 1 = d + 5 by omega, Nat.choose_symm_add]
  rw [e1, e2] at h1
  omega

end OMA.P_mo_220581

theorem OMA.solution : type_of% @OMA.S_mo_220581.main := by
  intro d
  exact OMA.P_mo_220581.key d
