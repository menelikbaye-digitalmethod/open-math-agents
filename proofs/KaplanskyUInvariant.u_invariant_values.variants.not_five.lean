import FormalConjectures.Paper.KaplanskyUInvariant

/-! The orthogonal basis and determinant construction follow Hayashi’s proof on main. Isotropy in dimension six is used twice. -/

open QuadraticMap QuadraticForm LinearMap.BilinForm LinearMap Module Matrix Fin

theorem OMA.solution : type_of% @KaplanskyUInvariant.u_invariant_values.variants.not_five := by
  rintro ⟨F, _, _, hmax, hub⟩
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hmax
  have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  have iso (P : QuadraticForm F (Fin 6 → F)) : ¬ P.Anisotropic := fun h => by
    have := hub (mem_anisotropicDims_iff.mpr ⟨P, h⟩); omega
  let B := associated (R := F) Q
  have hsymm := QuadraticForm.associated_isSymm F Q
  have hdet_u (u : Basis (Fin 5) F _) (hu : B.IsOrthoᵢ u) : (toMatrix u B).det = ∏ i, Q (u i) := by
    rw [← det_diagonal]; congr 1; ext i j; rcases eq_or_ne i j with rfl | h
    · simp [B, associated_eq_self_apply]
    · simp [hu h, h]
  have hrep (u : Basis (Fin 5) F _) (hu : B.IsOrthoᵢ u) y :=
    DFunLike.congr_fun (Q.basisRepr_eq_of_iIsOrtho u hu) y
  have hne (u : Basis (Fin 5) F _) i : Q (u i) ≠ 0 := fun h => u.ne_zero i (hQ _ h)
  obtain ⟨b, hb⟩ := finrank_fin_fun F ▸ exists_orthogonal_basis hsymm
  set d := ∏ i : Fin 5, Q (b i)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hne b i
  obtain ⟨z, hz, hQz⟩ := (not_anisotropic_iff_exists _).mp
    (iso (weightedSumSquares F (cons (-d) (Q ∘ b))))
  set x₀ := b.equivFun.symm (tail z)
  have hQx : Q x₀ = d * (z 0 * z 0) := (hrep b hb _).trans <| by
    rw [weightedSumSquares_apply, sum_univ_succ] at hQz
    simpa [weightedSumSquares_apply, tail] using eq_neg_of_add_eq_zero_right hQz
  have hz0 : z 0 ≠ 0 := fun h0 => hz <| funext <| Fin.cases h0 <| congr_fun <|
    b.equivFun.symm.map_eq_zero_iff.mp <| hQ x₀ (by simp [hQx, h0])
  have hx₀ : B x₀ x₀ ≠ 0 := by rw [associated_eq_self_apply, hQx]; simp [hd, hz0]
  have hW : finrank F (ker (B x₀)) = 4 := by
    have h := Dual.finrank_ker_add_one_of_ne_zero (f := B x₀) (fun h => hx₀ (by simp [h]))
    simpa using h
  obtain ⟨c', hc'⟩ := hW ▸ exists_orthogonal_basis (hsymm.domRestrict _)
  let c : Basis (Fin 5) F _ := Basis.mkFinCons x₀ c'
    (fun a x hx h => by simpa [mem_ker.mp hx, hx₀] using congrArg (B x₀) h)
    (fun x => ⟨-B x₀ x / B x₀ x₀, by simp [div_mul_cancel₀ _ hx₀]⟩)
  have hc : B.IsOrthoᵢ c := by
    rw [Basis.coe_mkFinCons]; intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> intro h
    · exact (h rfl).elim
    · exact (c' _).2
    · exact hsymm.isRefl _ _ (c' _).2
    · exact hc' (ne_of_apply_ne _ h)
  have hdet := congrArg det (toMatrix_mul_basis_toMatrix b c B)
  rw [det_mul, det_mul, det_transpose, hdet_u b hb, hdet_u c hc] at hdet
  conv_rhs at hdet => rw [prod_univ_five, show c 0 = x₀ by simp [c], hQx]
  set q := fun i => Q (c i)
  have hn i : q i ≠ 0 := hne c i
  set s := (b.toMatrix c).det / z 0
  have hs : q 1 * q 2 * q 3 * q 4 = s ^ 2 := by
    dsimp [s]; field_simp [hz0]; exact mul_left_cancel₀ hd (by linear_combination -hdet)
  have hs0 : s ≠ 0 := fun h => by simp [h, hn] at hs
  set u := q 2 / q 1; set v := q 3 / q 1; set k := q 0 / q 1
  have h5 (a b' g e t : F)
      (hz : a ^ 2 + u * b' ^ 2 + v * g ^ 2 + u * v * e ^ 2 + k * t ^ 2 = 0) :
      a = 0 ∧ b' = 0 ∧ g = 0 ∧ e = 0 ∧ t = 0 := by
    have h := congr_fun <| c.equivFun.symm.map_eq_zero_iff.mp <| hQ _ <| (hrep c hc
        ![t, a, b', g, e * (q 2 * q 3 / s)]).trans <| by
      simp [weightedSumSquares_apply, sum_univ_five]
      simp only [u, v, k] at hz
      field_simp [hn] at hz
      field_simp [hs0]
      exact mul_left_cancel₀ (hn 1) (by linear_combination s ^ 2 * hz + e ^ 2 * q 2 * q 3 * hs)
    exact ⟨h 1, h 2, h 3, by simpa [hn, hs0] using h 4, h 0⟩
  apply iso (weightedSumSquares F ![1, u, v, u * v, k, k * u])
  intro x hx
  simp [weightedSumSquares_apply, sum_univ_six, isValue] at hx
  let N := x 4 ^ 2 + u * x 5 ^ 2
  have hN := (h5 (x 0 * x 4 - u * x 1 * x 5) (x 0 * x 5 + x 1 * x 4)
    (x 2 * x 4 - u * x 3 * x 5) (x 2 * x 5 + x 3 * x 4) N
    (by linear_combination (norm := (dsimp [N]; ring)) N * hx)).2.2.2.2
  obtain ⟨h4, h5', -⟩ := h5 (x 4) (x 5) 0 0 0 (by simpa [N] using hN)
  obtain ⟨h0, h1, h2, h3, -⟩ := h5 (x 0) (x 1) (x 2) (x 3) 0
    (by simp [h4, h5'] at hx; linear_combination hx)
  ext i; fin_cases i <;> assumption
