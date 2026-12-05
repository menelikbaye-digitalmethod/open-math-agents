import OMAStatements.S_mo_300871
import Mathlib

/-!
Proof of mo-300871. Since `E` is injective it has a left inverse `F₀` (`F₀ E = 1`). The dual
frames are exactly the affine space `F₀ + S` with `S = {G | G E = 0}`: if `F E = 1` then
`Fᵀ` is injective automatically. The map `G ↦ G E` onto the `n × n` matrices is surjective
(`H = (H F₀) E`), so `dim S = nm - n² = n(m - n)`; fix a linear isomorphism
`e : S ≃ ℝ^{n(m-n)}`. Then `param v = F₀ + e⁻¹ v` and `coord F = e (P (F - F₀))` with the linear
projection `P G = G - G E F₀` onto `S` form a global chart; both maps are affine, hence smooth.
Credit: @yhay81
-/

open scoped Matrix.Norms.Elementwise

theorem OMA.solution : type_of% @OMA.S_mo_300871.main := by
  intro n m hnm E hE
  obtain ⟨g, hg⟩ := (Matrix.toLin' E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hE)
  set F0 : Matrix (Fin n) (Fin m) ℝ := LinearMap.toMatrix' g
  have hF0 : F0 * E = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', hg, Matrix.toLin'_one]
  let Mul : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun G => G * E
      map_add' := fun G H => Matrix.add_mul G H E
      map_smul' := fun c G => Matrix.smul_mul c G E }
  set S := LinearMap.ker Mul
  have hsurj : LinearMap.range Mul = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro H
    exact ⟨H * F0, by simp [Mul, Matrix.mul_assoc, hF0]⟩
  have hdim : Module.finrank ℝ S = Module.finrank ℝ (Fin (n * (m - n)) → ℝ) := by
    have h := LinearMap.finrank_range_add_finrank_ker Mul
    rw [hsurj, finrank_top, Module.finrank_matrix, Module.finrank_matrix] at h
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h
    rw [Module.finrank_fin_fun]
    have : n * (m - n) = n * m - n * n := Nat.mul_sub n m n
    rw [this]
    have h' : n * n + Module.finrank ℝ S = n * m := by simpa using h
    exact Nat.eq_sub_of_add_eq' h'
  let e : S ≃ₗ[ℝ] (Fin (n * (m - n)) → ℝ) := LinearEquiv.ofFinrankEq S _ hdim
  let P : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] S :=
    LinearMap.codRestrict S
      ({ toFun := fun G => G - G * E * F0
         map_add' := fun G H => by simp only [Matrix.add_mul]; abel
         map_smul' := fun c G => by simp [Matrix.smul_mul, smul_sub] } :
        Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ)
      (fun G => by
        simp only [S, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Mul]
        rw [Matrix.sub_mul, Matrix.mul_assoc (G * E), hF0, Matrix.mul_one, sub_self])
  have hPS : ∀ G : S, P G = G := by
    intro G
    apply Subtype.ext
    have hG : (G : Matrix (Fin n) (Fin m) ℝ) * E = 0 := G.2
    simp [P, hG]
  refine ⟨fun v => F0 + (e.symm v : Matrix (Fin n) (Fin m) ℝ),
    fun F => e (P (F - F0)), ?_, ?_, ?_, ?_⟩
  · ext F
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, rfl⟩
      have hG : ((e.symm v : S) : Matrix (Fin n) (Fin m) ℝ) * E = 0 := (e.symm v).2
      have h1 : (F0 + (e.symm v : Matrix (Fin n) (Fin m) ℝ)) * E = 1 := by
        rw [Matrix.add_mul, hF0, hG, add_zero]
      refine ⟨h1, ?_⟩
      intro x y hxy
      have := congrArg (Matrix.toLin' E.transpose) hxy
      simp only [← Matrix.toLin'_mul_apply] at this
      rwa [← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.toLin'_one] at this
    · rintro ⟨h1, -⟩
      have hmem : F - F0 ∈ S := by
        simp only [S, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Mul]
        rw [Matrix.sub_mul, h1, hF0, sub_self]
      refine ⟨e ⟨F - F0, hmem⟩, ?_⟩
      simp
  · intro v
    simp only [add_sub_cancel_left]
    rw [hPS, LinearEquiv.apply_symm_apply]
  · have hc : ContDiff ℝ ⊤ (fun v : Fin (n * (m - n)) → ℝ =>
        ((S.subtype.comp e.symm.toLinearMap) v)) :=
      (LinearMap.toContinuousLinearMap (S.subtype.comp e.symm.toLinearMap)).contDiff
    exact contDiff_const.add hc
  · have hc : ContDiff ℝ ⊤ (fun F : Matrix (Fin n) (Fin m) ℝ =>
        ((e.toLinearMap.comp P) F)) :=
      (LinearMap.toContinuousLinearMap (e.toLinearMap.comp P)).contDiff
    exact hc.comp (contDiff_id.sub contDiff_const)
