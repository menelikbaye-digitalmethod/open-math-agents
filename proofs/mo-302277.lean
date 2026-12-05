import OMAStatements.S_mo_302277

open OMA.S_mo_302277
open Matrix MeasureTheory Filter Set
open scoped ComplexConjugate

namespace OMA.S_mo_302277_Proof

/-! ### Section 1: Rayleigh-Quotient Optimality and Robertson–Heisenberg Obstruction -/

private lemma symmetric_inner_im_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H →L[ℂ] H} (hS : S.toLinearMap.IsSymmetric) (x : H) :
    (inner ℂ x (S x)).im = 0 := by
  have hconj : starRingEnd ℂ (inner ℂ x (S x)) = inner ℂ x (S x) := by
    rw [inner_conj_symm]
    exact hS x x
  have him := congr_arg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

private lemma symmetric_inner_eq_real {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H →L[ℂ] H} (hS : S.toLinearMap.IsSymmetric) (x : H) :
    inner ℂ x (S x) = ((inner ℂ x (S x)).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [symmetric_inner_im_zero hS x]

private lemma norm_sub_real_smul_sq {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (x : H) (μ : ℝ) :
    ‖S x - (μ : ℂ) • x‖ ^ 2 =
      ‖S x‖ ^ 2 - 2 * μ * (inner ℂ x (S x)).re + μ ^ 2 * ‖x‖ ^ 2 := by
  have hsub := norm_sub_sq (𝕜 := ℂ) (S x) ((μ : ℂ) • x)
  simp only [RCLike.re_to_complex] at hsub
  have hre : (inner ℂ (S x) ((μ : ℂ) • x)).re = μ * (inner ℂ x (S x)).re := by
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsym : (inner ℂ (S x) x).re = (inner ℂ x (S x)).re := by
      rw [← inner_conj_symm]
      exact Complex.conj_re _
    rw [hsym]
  have hnorm : ‖(μ : ℂ) • x‖ ^ 2 = μ ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hre, hnorm] at hsub
  nlinarith

private lemma rayleigh_optimality {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H →L[ℂ] H} (hS : S.toLinearMap.IsSymmetric) {x : H} (hx : x ≠ 0) :
    (inner ℂ x (S x)).im = 0 ∧
    ‖S x - (rayleigh S x : ℂ) • x‖ ^ 2 = ‖S x‖ ^ 2 - (rayleigh S x) ^ 2 * ‖x‖ ^ 2 ∧
    ∀ μ : ℝ, ‖S x - (rayleigh S x : ℂ) • x‖ ^ 2 ≤ ‖S x - (μ : ℂ) • x‖ ^ 2 := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hre : (inner ℂ x (S x)).re = rayleigh S x * ‖x‖ ^ 2 := by
    unfold rayleigh
    exact (div_mul_cancel₀ _ hx2).symm
  have hopt_val : ‖S x - (rayleigh S x : ℂ) • x‖ ^ 2 = ‖S x‖ ^ 2 - (rayleigh S x) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sub_real_smul_sq, hre]
    ring
  refine ⟨symmetric_inner_im_zero hS x, hopt_val, fun μ => ?_⟩
  rw [hopt_val, norm_sub_real_smul_sq, hre]
  nlinarith [sq_nonneg (μ - rayleigh S x), sq_nonneg ‖x‖]

private lemma dispersion_le_of_real {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : H →L[ℂ] H} (hS : S.toLinearMap.IsSymmetric) {x : H} (hx : x ≠ 0) (μ : ℝ) :
    dispersion S x ≤ ‖S x - (μ : ℂ) • x‖ / ‖x‖ := by
  unfold dispersion
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg x)
  have hsq := (rayleigh_optimality hS hx).2.2 μ
  nlinarith [norm_nonneg (S x - (rayleigh S x : ℂ) • x), norm_nonneg (S x - (μ : ℂ) • x)]

private lemma robertson_uncertainty {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S₁ S₂ : H →L[ℂ] H} (hS₁ : S₁.toLinearMap.IsSymmetric) (hS₂ : S₂.toLinearMap.IsSymmetric)
    {x : H} (hx : x ≠ 0) :
    ‖inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)‖ / (2 * ‖x‖ ^ 2) ≤
      dispersion S₁ x * dispersion S₂ x := by
  set l₁ := rayleigh S₁ x
  set l₂ := rayleigh S₂ x
  set u := S₁ x - (l₁ : ℂ) • x
  set v := S₂ x - (l₂ : ℂ) • x
  have huv :
      inner ℂ u v =
        inner ℂ x (S₁ (S₂ x)) - (l₁ : ℂ) * inner ℂ x (S₂ x) -
          (l₂ : ℂ) * inner ℂ x (S₁ x) + (l₁ : ℂ) * (l₂ : ℂ) * inner ℂ x x := by
    simp only [u, v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    have h1 : inner ℂ (S₁ x) (S₂ x) = inner ℂ x (S₁ (S₂ x)) := hS₁ x (S₂ x)
    have h2 : inner ℂ (S₁ x) x = inner ℂ x (S₁ x) := hS₁ x x
    rw [h1, h2]
    ring
  have hvu :
      inner ℂ v u =
        inner ℂ x (S₂ (S₁ x)) - (l₁ : ℂ) * inner ℂ x (S₂ x) -
          (l₂ : ℂ) * inner ℂ x (S₁ x) + (l₁ : ℂ) * (l₂ : ℂ) * inner ℂ x x := by
    simp only [u, v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    have h1 : inner ℂ (S₂ x) (S₁ x) = inner ℂ x (S₂ (S₁ x)) := hS₂ x (S₁ x)
    have h2 : inner ℂ (S₂ x) x = inner ℂ x (S₂ x) := hS₂ x x
    rw [h1, h2]
    ring
  have hcomm : inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x) = inner ℂ u v - inner ℂ v u := by
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right]
    rw [huv, hvu]
    ring
  have hnorm_comm : ‖inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)‖ ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [hcomm]
    calc
      ‖inner ℂ u v - inner ℂ v u‖ ≤ ‖inner ℂ u v‖ + ‖inner ℂ v u‖ := norm_sub_le _ _
      _ = ‖inner ℂ u v‖ + ‖inner ℂ u v‖ := by rw [norm_inner_symm]
      _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add (norm_inner_le_norm u v) (norm_inner_le_norm u v)
      _ = 2 * ‖u‖ * ‖v‖ := by ring
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h2x2 : 0 < 2 * ‖x‖ ^ 2 := by positivity
  unfold dispersion
  rw [div_mul_div_comm, ← sq]
  rw [div_le_div_iff₀ h2x2 (by positivity)]
  nlinarith

private lemma part1_rayleighAndRobertson : RayleighAndRobertsonObstruction := by
  refine ⟨fun _ _ _ _ hS _ hx => rayleigh_optimality hS hx,
    fun _ _ _ _ _ hS₁ hS₂ _ hx => robertson_uncertainty hS₁ hS₂ hx, ?_⟩
  intro H _ _ _ S₁ S₂ hS₁ hS₂ c ε₁ ε₂ hc hε₁ hε₂ hprod hlow
  have hno : ∀ x : H, ¬ (IsApproxEigenvector S₁ ε₁ x ∧ IsApproxEigenvector S₂ ε₂ x) := by
    rintro x ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hd1 : dispersion S₁ x < ε₁ := (div_lt_iff₀ hxpos).mpr h1
    have hd2 : dispersion S₂ x < ε₂ := (div_lt_iff₀ hxpos).mpr h2
    have hd1_nn : 0 ≤ dispersion S₁ x := div_nonneg (norm_nonneg _) hxpos.le
    have hd2_nn : 0 ≤ dispersion S₂ x := div_nonneg (norm_nonneg _) hxpos.le
    have hmul_lt : dispersion S₁ x * dispersion S₂ x < ε₁ * ε₂ :=
      mul_lt_mul'' hd1 hd2 hd1_nn hd2_nn
    have hlow_x := hlow x
    have hre_le : (Complex.I⁻¹ * inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)).re ≤
        ‖inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)‖ := by
      calc
        (Complex.I⁻¹ * inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)).re
            ≤ ‖Complex.I⁻¹ * inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)‖ := Complex.re_le_norm _
        _ = ‖inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)‖ := by
            rw [norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]
    have hrob := robertson_uncertainty hS₁ hS₂ hx
    have h2x2 : 0 < 2 * ‖x‖ ^ 2 := by positivity
    have hclow : c / 2 ≤ ‖inner ℂ x ((S₁.comp S₂ - S₂.comp S₁) x)‖ / (2 * ‖x‖ ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) h2x2]
      nlinarith
    linarith
  refine ⟨hno, ?_⟩
  unfold IsEpsClassical
  have hempty : {x : H | ∀ k : Fin 2, IsApproxEigenvector (![S₁, S₂] k) (![ε₁, ε₂] k) x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hall
    exact hno x ⟨hall 0, hall 1⟩
  rw [hempty, Submodule.span_empty]
  exact bot_ne_top

/-! ### Section 2: Simultaneous Diagonalization and Perturbation Sufficiency -/

private lemma matOp_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d))
    (i : Fin d) : (matOp M x).ofLp i = ∑ j : Fin d, M i j * x.ofLp j := by
  change ((Matrix.toLpLin 2 2 M) x).ofLp i = _
  rw [Matrix.ofLp_toLpLin]
  rfl

private lemma matOp_isSymmetric {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) :
    (matOp M).toLinearMap.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.symm.mp hM

private lemma matOp_symm_inner {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (matOp M x) y = inner ℂ x (matOp M y) :=
  matOp_isSymmetric hM x y

private lemma matOp_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d)) :
    matOp (A * B) x = matOp A (matOp B x) := by
  ext i
  simp only [matOp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private lemma matOp_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    matOp (A - B) = matOp A - matOp B := by
  ext x i
  simp only [_root_.sub_apply, PiLp.sub_apply, matOp_apply, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib]

private lemma matOp_one {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    matOp (1 : Matrix (Fin d) (Fin d) ℂ) x = x := by
  ext i
  simp [matOp_apply, Matrix.one_apply]

private lemma matOp_adjoint {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (x y : EuclideanSpace ℂ (Fin d)) :
    inner ℂ (matOp M x) y = inner ℂ x (matOp Mᴴ y) := by
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  have h1 : inner ℂ ((Matrix.toEuclideanLin M) x) y =
      inner ℂ x (LinearMap.adjoint (Matrix.toEuclideanLin M) y) :=
    (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin M) x y).symm
  rw [← hadj] at h1
  exact h1

private lemma exists_unit_joint_eigenvector :
    ∀ (n : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H] [Nontrivial H]
      (T : Fin n → (H →ₗ[ℂ] H)),
      (∀ k : Fin n, (T k).IsSymmetric) →
      (∀ j k : Fin n, T j ∘ₗ T k = T k ∘ₗ T j) →
      ∃ v : H, ‖v‖ = 1 ∧ ∀ k : Fin n, ∃ μ : ℝ, T k v = (μ : ℂ) • v := by
  intro n
  induction n with
  | zero =>
    intro H _ _ _ _ _ _ _
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    refine ⟨(‖x‖⁻¹ : ℂ) • x, ?_, fun k => Fin.elim0 k⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  | succ m ih =>
    intro H _ _ _ _ T hsym hcomm
    have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos
    set d := Module.finrank ℂ H
    have hb := (hsym 0).apply_eigenvectorBasis (n := d) rfl ⟨0, hpos⟩
    set μ₀ : ℝ := (hsym 0).eigenvalues (n := d) rfl ⟨0, hpos⟩
    set v₀ : H := (hsym 0).eigenvectorBasis (n := d) rfl ⟨0, hpos⟩
    set E : Submodule ℂ H := Module.End.eigenspace (T 0) (μ₀ : ℂ)
    have hv₀_mem : v₀ ∈ E := by
      rw [Module.End.mem_eigenspace_iff]
      exact hb
    have hv₀_ne : v₀ ≠ 0 := by
      have hnorm : ‖v₀‖ = 1 := ((hsym 0).eigenvectorBasis rfl).orthonormal.1 ⟨0, hpos⟩
      intro h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm
    have : Nontrivial E := ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h => hv₀_ne (congr_arg Subtype.val h)⟩⟩
    have hinv : ∀ k : Fin m, ∀ x ∈ E, T k.succ x ∈ E := by
      intro k x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have hc := congr_arg (fun f : H →ₗ[ℂ] H => f x) (hcomm 0 k.succ)
      simp only [LinearMap.comp_apply] at hc
      rw [hc, hx, map_smul]
    let T' : Fin m → (E →ₗ[ℂ] E) := fun k => (T k.succ).restrict (hinv k)
    have hsym' : ∀ k : Fin m, (T' k).IsSymmetric := by
      intro k x y
      exact hsym k.succ x.1 y.1
    have hcomm' : ∀ j k : Fin m, T' j ∘ₗ T' k = T' k ∘ₗ T' j := by
      intro j k
      ext x
      exact congr_arg (fun f : H →ₗ[ℂ] H => f x.1) (hcomm j.succ k.succ)
    obtain ⟨v, hv_norm, hv_eig⟩ := ih E T' hsym' hcomm'
    refine ⟨v.1, hv_norm, fun k => ?_⟩
    refine Fin.cases ?_ ?_ k
    · exact ⟨μ₀, (Module.End.mem_eigenspace_iff.mp v.2)⟩
    · intro k'
      obtain ⟨μ, hμ⟩ := hv_eig k'
      exact ⟨μ, congr_arg Subtype.val hμ⟩

private lemma exists_joint_orthonormalBasis :
    ∀ (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [FiniteDimensional ℂ H], Module.finrank ℂ H = d →
      ∀ (n : ℕ) (T : Fin n → (H →ₗ[ℂ] H)),
        (∀ k : Fin n, (T k).IsSymmetric) →
        (∀ j k : Fin n, T j ∘ₗ T k = T k ∘ₗ T j) →
        ∃ b : OrthonormalBasis (Fin d) ℂ H,
          ∀ (k : Fin n) (i : Fin d), ∃ μ : ℝ, T k (b i) = (μ : ℂ) • b i := by
  intro d
  induction d with
  | zero =>
    intro H _ _ _ hfin n T _ _
    have : Subsingleton H := Module.finrank_zero_iff.mp hfin
    have hon : Orthonormal ℂ (Fin.elim0 : Fin 0 → H) := by
      refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hsp : (⊤ : Submodule ℂ H) ≤ Submodule.span ℂ (Set.range (Fin.elim0 : Fin 0 → H)) := by
      intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    exact ⟨OrthonormalBasis.mk hon hsp, fun _ i => Fin.elim0 i⟩
  | succ m ih =>
    intro H _ _ _ hfin n T hsym hcomm
    have : Nontrivial H := Module.finrank_pos_iff.mp (by rw [hfin]; exact Nat.succ_pos m)
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_joint_eigenvector n H T hsym hcomm
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
    set L : Submodule ℂ H := Submodule.span ℂ {v}
    set K : Submodule ℂ H := Lᗮ
    have hL_fin : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
    have hK_fin : Module.finrank ℂ K = m := by
      have hadd := Submodule.finrank_add_finrank_orthogonal L
      rw [hL_fin, hfin] at hadd
      change Module.finrank ℂ Lᗮ = m
      omega
    have hK_inv : ∀ k : Fin n, ∀ x ∈ K, T k x ∈ K := by
      intro k x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rw [Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      obtain ⟨μ, hμ⟩ := hv_eig k
      rw [inner_smul_left, ← hsym k v x, hμ, inner_smul_left]
      have hxv : inner ℂ v x = 0 := hx v (Submodule.subset_span (Set.mem_singleton v))
      rw [hxv, mul_zero, mul_zero]
    let T' : Fin n → (K →ₗ[ℂ] K) := fun k => (T k).restrict (hK_inv k)
    have hsym' : ∀ k : Fin n, (T' k).IsSymmetric := fun k x y => hsym k x.1 y.1
    have hcomm' : ∀ j k : Fin n, T' j ∘ₗ T' k = T' k ∘ₗ T' j := by
      intro j k; ext x
      exact congr_arg (fun f : H →ₗ[ℂ] H => f x.1) (hcomm j k)
    obtain ⟨b', hb'⟩ := ih K hK_fin n T' hsym' hcomm'
    let w : Fin (m + 1) → H := Fin.cons v (fun i => (b' i : H))
    have hw_on : Orthonormal ℂ w := by
      constructor
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hv_norm
        · exact b'.orthonormal.1 j
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
        · exact (hij rfl).elim
        · simp only [w, Fin.cons_zero, Fin.cons_succ]
          have hmem := (b' j').2
          rw [Submodule.mem_orthogonal] at hmem
          exact hmem v (Submodule.subset_span (Set.mem_singleton v))
        · simp only [w, Fin.cons_zero, Fin.cons_succ]
          rw [← inner_conj_symm]
          have hmem := (b' i').2
          rw [Submodule.mem_orthogonal] at hmem
          have h0 : inner ℂ v (b' i' : H) = 0 :=
            hmem v (Submodule.subset_span (Set.mem_singleton v))
          simp [h0]
        · simp only [w, Fin.cons_succ]
          have hij' : i' ≠ j' := fun heq => hij (congr_arg Fin.succ heq)
          exact b'.orthonormal.2 hij'
    have hspan : Submodule.span ℂ (Set.range w) = ⊤ :=
      hw_on.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfin])
    refine ⟨OrthonormalBasis.mk hw_on hspan.ge, fun k i => ?_⟩
    rw [OrthonormalBasis.coe_mk]
    refine Fin.cases ?_ ?_ i
    · simpa [w] using hv_eig k
    · intro j
      obtain ⟨μ, hμ⟩ := hb' k j
      exact ⟨μ, congr_arg Subtype.val hμ⟩

private lemma part2_commutingPerturbation : CommutingPerturbationClassicality := by
  have hdiag : ∀ (d n : ℕ) (S : Fin n → Matrix (Fin d) (Fin d) ℂ),
      (∀ k : Fin n, (S k).IsHermitian) →
      (∀ j k : Fin n, S j * S k = S k * S j) →
      ∃ b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
        ∀ (k : Fin n) (i : Fin d), ∃ μ : ℝ, matOp (S k) (b i) = (μ : ℂ) • b i := by
    intro d n S hH hcomm
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by
      simp
    let T : Fin n → (EuclideanSpace ℂ (Fin d) →ₗ[ℂ] EuclideanSpace ℂ (Fin d)) :=
      fun k => (matOp (S k)).toLinearMap
    have hsym : ∀ k : Fin n, (T k).IsSymmetric := fun k => matOp_isSymmetric (hH k)
    have hcomm' : ∀ j k : Fin n, T j ∘ₗ T k = T k ∘ₗ T j := by
      intro j k
      ext x
      simp only [T, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [← matOp_mul, ← matOp_mul, hcomm j k]
    exact exists_joint_orthonormalBasis d (EuclideanSpace ℂ (Fin d)) hfin n T hsym hcomm'
  have hpert : ∀ (d n : ℕ) (S T : Fin n → Matrix (Fin d) (Fin d) ℂ) (ε : Fin n → ℝ),
      (∀ k : Fin n, (S k).IsHermitian) →
      (∀ k : Fin n, (T k).IsHermitian) →
      (∀ j k : Fin n, T j * T k = T k * T j) →
      (∀ k : Fin n, ‖matOp (S k) - matOp (T k)‖ < ε k) →
      (∀ v : EuclideanSpace ℂ (Fin d), v ≠ 0 →
          (∀ k : Fin n, ∃ μ : ℝ, matOp (T k) v = (μ : ℂ) • v) →
          ∀ k : Fin n, IsApproxEigenvector (matOp (S k)) (ε k) v) ∧
      IsEpsClassical (fun k => matOp (S k)) ε := by
    intro d n S T ε hS hT hTcomm hclose
    have hvec : ∀ v : EuclideanSpace ℂ (Fin d), v ≠ 0 →
        (∀ k : Fin n, ∃ μ : ℝ, matOp (T k) v = (μ : ℂ) • v) →
        ∀ k : Fin n, IsApproxEigenvector (matOp (S k)) (ε k) v := by
      intro v hv heig k
      obtain ⟨μ, hμ⟩ := heig k
      refine ⟨hv, ?_⟩
      have hopt := dispersion_le_of_real (matOp_isSymmetric (hS k)) hv μ
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : ‖matOp (S k) v - (rayleigh (matOp (S k)) v : ℂ) • v‖ ≤
          ‖matOp (S k) v - (μ : ℂ) • v‖ := by
        unfold dispersion at hopt
        exact (div_le_div_iff_of_pos_right hvpos).mp hopt
      have h2 : ‖matOp (S k) v - (μ : ℂ) • v‖ ≤ ‖matOp (S k) - matOp (T k)‖ * ‖v‖ := by
        rw [← hμ, ← _root_.sub_apply]
        exact ContinuousLinearMap.le_opNorm _ v
      have h3 : ‖matOp (S k) - matOp (T k)‖ * ‖v‖ < ε k * ‖v‖ :=
        mul_lt_mul_of_pos_right (hclose k) hvpos
      linarith
    refine ⟨hvec, ?_⟩
    obtain ⟨b, hb⟩ := hdiag d n T hT hTcomm
    unfold IsEpsClassical
    rw [eq_top_iff]
    rw [← b.toBasis.span_eq]
    refine Submodule.span_mono ?_
    rintro x ⟨i, rfl⟩
    have hbi_ne : b i ≠ 0 := by
      intro h0
      have := b.orthonormal.1 i
      rw [h0, norm_zero] at this
      norm_num at this
    exact hvec (b i) hbi_ne (fun k => hb k i)
  refine ⟨fun d n S hS hcomm => ⟨hdiag d n S hS hcomm, fun ε hε => ?_⟩, hpert⟩
  exact (hpert d n S S ε hS hS hcomm (fun k => by simpa using hε k)).2

/-! ### Section 3: Spectral-Cluster Compression and Commutator-to-Classicality Theorem -/

private lemma matOp_opNorm_le_hsNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖matOp M‖ ≤ hsNorm M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hsq : ‖matOp M x‖ ^ 2 ≤ (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow : ∀ i : Fin d, ‖(matOp M x).ofLp i‖ ^ 2 ≤
        (∑ j : Fin d, ‖M i j‖ ^ 2) * ∑ j : Fin d, ‖x.ofLp j‖ ^ 2 := by
      intro i
      have happly : (matOp M x).ofLp i = ∑ j : Fin d, M i j * x.ofLp j :=
        matOp_apply M x i
      rw [happly]
      have htri : ‖∑ j : Fin d, M i j * x.ofLp j‖ ≤ ∑ j : Fin d, ‖M i j‖ * ‖x.ofLp j‖ := by
        calc
          ‖∑ j : Fin d, M i j * x.ofLp j‖ ≤ ∑ j : Fin d, ‖M i j * x.ofLp j‖ := norm_sum_le _ _
          _ = ∑ j : Fin d, ‖M i j‖ * ‖x.ofLp j‖ := by
              refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      have hsq1 : ‖∑ j : Fin d, M i j * x.ofLp j‖ ^ 2 ≤
          (∑ j : Fin d, ‖M i j‖ * ‖x.ofLp j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => ‖M i j‖) (fun j => ‖x.ofLp j‖))
    calc
      ∑ i : Fin d, ‖(matOp M x).ofLp i‖ ^ 2
          ≤ ∑ i : Fin d, (∑ j : Fin d, ‖M i j‖ ^ 2) * ∑ j : Fin d, ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * ∑ j : Fin d, ‖x.ofLp j‖ ^ 2 := by
        rw [← Finset.sum_mul]
  have hsum_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hrhs_sq : (hsNorm M * ‖x‖) ^ 2 = (∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
    unfold hsNorm
    rw [mul_pow, Real.sq_sqrt hsum_nn]
  have hprod_nn : 0 ≤ hsNorm M * ‖x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  nlinarith [norm_nonneg (matOp M x), hprod_nn, hsq, hrhs_sq]

private lemma hsNorm_sq_eq_sum_inner_basis {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (u : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :
    ∑ i : Fin d, ∑ j : Fin d, ‖M i j‖ ^ 2 =
      ∑ a : Fin d, ∑ b : Fin d, ‖inner ℂ (u a) (matOp M (u b))‖ ^ 2 := by
  let e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    EuclideanSpace.basisFun (Fin d) ℂ
  have hcol : ∀ j : Fin d, ∑ i : Fin d, ‖M i j‖ ^ 2 = ‖matOp M (e j)‖ ^ 2 := by
    intro j
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hev : (matOp M (e j)).ofLp i = M i j := by
      rw [matOp_apply]
      simp [e, EuclideanSpace.basisFun_apply]
    rw [hev]
  have hstep1 : ∑ j : Fin d, ∑ i : Fin d, ‖M i j‖ ^ 2 =
      ∑ a : Fin d, ∑ j : Fin d, ‖inner ℂ (u a) (matOp M (e j))‖ ^ 2 := by
    calc
      ∑ j : Fin d, ∑ i : Fin d, ‖M i j‖ ^ 2
          = ∑ j : Fin d, ‖matOp M (e j)‖ ^ 2 := Finset.sum_congr rfl fun j _ => hcol j
      _ = ∑ j : Fin d, ∑ a : Fin d, ‖inner ℂ (u a) (matOp M (e j))‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => (u.sum_sq_norm_inner_right (matOp M (e j))).symm
      _ = ∑ a : Fin d, ∑ j : Fin d, ‖inner ℂ (u a) (matOp M (e j))‖ ^ 2 := Finset.sum_comm
  have hstep2 : ∀ a : Fin d,
      ∑ j : Fin d, ‖inner ℂ (u a) (matOp M (e j))‖ ^ 2 =
        ∑ b : Fin d, ‖inner ℂ (u a) (matOp M (u b))‖ ^ 2 := by
    intro a
    calc
      ∑ j : Fin d, ‖inner ℂ (u a) (matOp M (e j))‖ ^ 2
          = ∑ j : Fin d, ‖inner ℂ (e j) (matOp Mᴴ (u a))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← matOp_adjoint, norm_inner_symm]
      _ = ‖matOp Mᴴ (u a)‖ ^ 2 := e.sum_sq_norm_inner_right (matOp Mᴴ (u a))
      _ = ∑ b : Fin d, ‖inner ℂ (u b) (matOp Mᴴ (u a))‖ ^ 2 :=
        (u.sum_sq_norm_inner_right (matOp Mᴴ (u a))).symm
      _ = ∑ b : Fin d, ‖inner ℂ (u a) (matOp M (u b))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← matOp_adjoint, norm_inner_symm]
  rw [Finset.sum_comm, hstep1]
  exact Finset.sum_congr rfl fun a _ => hstep2 a

private lemma part3_spectralCluster : SpectralClusterCommutatorClassicality := by
  intro d M S₁ S₂ hS₁ hS₂ u ev cluster center r δ hev hr hδ hrad hgap
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i a => (u a).ofLp i
  have hU_mul_vec : ∀ a : Fin d,
      matOp U (EuclideanSpace.basisFun (Fin d) ℂ a) = u a := by
    intro a
    ext i
    rw [matOp_apply]
    simp [U, EuclideanSpace.basisFun_apply]
  have hU_unitary_left : Uᴴ * U = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hinner : inner ℂ (u a) (u b) = ∑ i : Fin d, star ((u a).ofLp i) * (u b).ofLp i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [← hinner]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K, u.orthonormal.1 a]
      simp
    · rw [if_neg hab, u.orthonormal.2 hab]
  have hUh_u : ∀ a : Fin d, matOp Uᴴ (u a) = EuclideanSpace.basisFun (Fin d) ℂ a := by
    intro a
    rw [← hU_mul_vec a, ← matOp_mul, hU_unitary_left, matOp_one]
  let A : Matrix (Fin d) (Fin d) ℂ := Uᴴ * S₂ * U
  have hA_entry : ∀ a b : Fin d, A a b = inner ℂ (u a) (matOp S₂ (u b)) := by
    intro a b
    have h1 : inner ℂ (u a) (matOp S₂ (u b)) =
        inner ℂ (EuclideanSpace.basisFun (Fin d) ℂ a)
          (matOp A (EuclideanSpace.basisFun (Fin d) ℂ b)) := by
      simp only [A, matOp_mul, hU_mul_vec b]
      rw [← matOp_adjoint U, hU_mul_vec a]
    rw [h1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, matOp_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hA_herm : A.IsHermitian := by
    show (Uᴴ * S₂ * U)ᴴ = Uᴴ * S₂ * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hS₂.eq, Matrix.mul_assoc]
  let Atilde : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun a b => if cluster a = cluster b then A a b else 0
  have hAtilde_herm : Atilde.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Atilde, Matrix.of_apply]
    by_cases h : cluster b = cluster a
    · rw [if_pos h, if_pos h.symm]
      exact congr_fun (congr_fun hA_herm.eq a) b
    · have h' : cluster a ≠ cluster b := fun heq => h heq.symm
      rw [if_neg h, if_neg h', star_zero]
  let Cdiag : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun a => ((cluster a : ℕ) : ℂ)
  have hCdiag_herm : Cdiag.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Cdiag, Matrix.diagonal_apply]
    by_cases h : b = a
    · subst h; simp
    · have h' : a ≠ b := fun heq => h heq.symm
      rw [if_neg h, if_neg h', star_zero]
  let Cmat : Matrix (Fin d) (Fin d) ℂ := U * Cdiag * Uᴴ
  let S₂tilde : Matrix (Fin d) (Fin d) ℂ := U * Atilde * Uᴴ
  have hCmat_herm : Cmat.IsHermitian := by
    show (U * Cdiag * Uᴴ)ᴴ = U * Cdiag * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hCdiag_herm.eq, Matrix.mul_assoc]
  have hS₂tilde_herm : S₂tilde.IsHermitian := by
    show (U * Atilde * Uᴴ)ᴴ = U * Atilde * Uᴴ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hAtilde_herm.eq, Matrix.mul_assoc]
  have hcomm_CS : Cmat * S₂tilde = S₂tilde * Cmat := by
    have hdiag_comm : Cdiag * Atilde = Atilde * Cdiag := by
      ext a b
      simp only [Cdiag, Matrix.diagonal_mul, Matrix.mul_diagonal, Atilde, Matrix.of_apply]
      by_cases h : cluster a = cluster b
      · rw [if_pos h, h]; ring
      · rw [if_neg h, mul_zero, zero_mul]
    calc
      Cmat * S₂tilde = U * Cdiag * ((Uᴴ * U) * (Atilde * Uᴴ)) := by
        simp only [Cmat, S₂tilde, Matrix.mul_assoc]
      _ = U * (Cdiag * Atilde) * Uᴴ := by
        rw [hU_unitary_left, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * (Atilde * Cdiag) * Uᴴ := by rw [hdiag_comm]
      _ = U * Atilde * ((Uᴴ * U) * (Cdiag * Uᴴ)) := by
        rw [hU_unitary_left, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = S₂tilde * Cmat := by simp only [Cmat, S₂tilde, Matrix.mul_assoc]
  have hCmat_u : ∀ a : Fin d, matOp Cmat (u a) = (((cluster a : ℕ) : ℂ)) • u a := by
    intro a
    simp only [Cmat, matOp_mul, hUh_u a]
    have hd_e : matOp Cdiag (EuclideanSpace.basisFun (Fin d) ℂ a) =
        (((cluster a : ℕ) : ℂ)) • EuclideanSpace.basisFun (Fin d) ℂ a := by
      ext i
      rw [matOp_apply]
      simp only [Cdiag, Matrix.diagonal_apply, EuclideanSpace.basisFun_apply, PiLp.smul_apply,
        smul_eq_mul, ite_mul, zero_mul]
      by_cases h : i = a
      · subst h; simp
      · simp [h]
    rw [hd_e, map_smul, hU_mul_vec a]
  have hS₂tilde_entry : ∀ a b : Fin d,
      inner ℂ (u a) (matOp S₂tilde (u b)) = Atilde a b := by
    intro a b
    simp only [S₂tilde, matOp_mul, hUh_u b]
    have hU_adj : inner ℂ (u a) (matOp U (matOp Atilde (EuclideanSpace.basisFun (Fin d) ℂ b))) =
        inner ℂ (matOp Uᴴ (u a)) (matOp Atilde (EuclideanSpace.basisFun (Fin d) ℂ b)) := by
      rw [matOp_adjoint Uᴴ, Matrix.conjTranspose_conjTranspose]
    rw [hU_adj, hUh_u a, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, matOp_apply, EuclideanSpace.basisFun_apply, Pi.single_apply]
  have hcomm_entry : ∀ a b : Fin d,
      inner ℂ (u a) (matOp (S₁ * S₂ - S₂ * S₁) (u b)) =
        ((ev a : ℂ) - (ev b : ℂ)) * A a b := by
    intro a b
    rw [matOp_sub, _root_.sub_apply, matOp_mul, matOp_mul, inner_sub_right]
    have h1 : inner ℂ (u a) (matOp S₁ (matOp S₂ (u b))) = (ev a : ℂ) * A a b := by
      rw [← matOp_symm_inner hS₁, hev a, inner_smul_left, Complex.conj_ofReal, hA_entry a b]
    have h2 : inner ℂ (u a) (matOp S₂ (matOp S₁ (u b))) = (ev b : ℂ) * A a b := by
      rw [hev b, map_smul, inner_smul_right, hA_entry a b]
    rw [h1, h2]
    ring
  have hHS_bound : hsNorm (S₂ - S₂tilde) ≤ hsNorm (S₁ * S₂ - S₂ * S₁) / δ := by
    rw [le_div_iff₀ hδ]
    have hsq : (hsNorm (S₂ - S₂tilde) * δ) ^ 2 ≤ hsNorm (S₁ * S₂ - S₂ * S₁) ^ 2 := by
      have hnn1 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(S₂ - S₂tilde) i j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, ‖(S₁ * S₂ - S₂ * S₁) i j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      unfold hsNorm
      rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      rw [hsNorm_sq_eq_sum_inner_basis (S₂ - S₂tilde) u,
        hsNorm_sq_eq_sum_inner_basis (S₁ * S₂ - S₂ * S₁) u]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      have hlhs : inner ℂ (u a) (matOp (S₂ - S₂tilde) (u b)) = A a b - Atilde a b := by
        rw [matOp_sub, _root_.sub_apply, inner_sub_right, hA_entry a b,
          hS₂tilde_entry a b]
      rw [hlhs, hcomm_entry a b]
      by_cases hcl : cluster a = cluster b
      · simp only [Atilde, Matrix.of_apply, if_pos hcl, sub_self, norm_zero, zero_pow two_ne_zero,
          zero_mul]
        exact sq_nonneg _
      · simp only [Atilde, Matrix.of_apply, if_neg hcl, sub_zero]
        rw [norm_mul, mul_pow]
        have hgap_ab : δ ≤ ‖(ev a : ℂ) - (ev b : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact hgap a b hcl
        have hgap_sq : δ ^ 2 ≤ ‖(ev a : ℂ) - (ev b : ℂ)‖ ^ 2 :=
          pow_le_pow_left₀ hδ.le hgap_ab 2
        nlinarith [sq_nonneg ‖A a b‖]
    have hhs1 : 0 ≤ hsNorm (S₂ - S₂tilde) := Real.sqrt_nonneg _
    have hhs2 : 0 ≤ hsNorm (S₁ * S₂ - S₂ * S₁) := Real.sqrt_nonneg _
    nlinarith [hsq, mul_nonneg hhs1 hδ.le, hhs2]
  have hop_bound : ‖matOp S₂ - matOp S₂tilde‖ ≤ hsNorm (S₁ * S₂ - S₂ * S₁) / δ := by
    rw [← matOp_sub]
    exact (matOp_opNorm_le_hsNorm (S₂ - S₂tilde)).trans hHS_bound
  have hjoint := (part2_commutingPerturbation.1 d 2 ![Cmat, S₂tilde]
    (fun k => by fin_cases k; exact hCmat_herm; exact hS₂tilde_herm)
    (fun j k => by
      fin_cases j <;> fin_cases k
      · rfl
      · exact hcomm_CS
      · exact hcomm_CS.symm
      · rfl)).1
  obtain ⟨w, hw⟩ := hjoint
  have hw_disp : ∀ i : Fin d,
      dispersion (matOp S₁) (w i) ≤ r ∧
      dispersion (matOp S₂) (w i) ≤ hsNorm (S₁ * S₂ - S₂ * S₁) / δ := by
    intro i
    have hwi_norm : ‖w i‖ = 1 := w.orthonormal.1 i
    have hwi_ne : w i ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hwi_norm; norm_num at hwi_norm
    obtain ⟨μC, hμC⟩ := hw 0 i
    obtain ⟨μS, hμS⟩ := hw 1 i
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hμC hμS
    have hex_a₀ : ∃ a₀ : Fin d, inner ℂ (u a₀) (w i) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsq := u.sum_sq_norm_inner_right (w i)
      simp only [hall, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero] at hsq
      rw [hwi_norm, one_pow] at hsq
      norm_num at hsq
    obtain ⟨a₀, ha₀⟩ := hex_a₀
    have hcoeff_eq : ∀ a : Fin d,
        (((cluster a : ℕ) : ℂ)) * inner ℂ (u a) (w i) = (μC : ℂ) * inner ℂ (u a) (w i) := by
      intro a
      calc
        (((cluster a : ℕ) : ℂ)) * inner ℂ (u a) (w i)
            = inner ℂ ((((cluster a : ℕ) : ℂ)) • u a) (w i) := by
              rw [inner_smul_left]; simp
        _ = inner ℂ (matOp Cmat (u a)) (w i) := by rw [hCmat_u a]
        _ = inner ℂ (u a) (matOp Cmat (w i)) := matOp_isSymmetric hCmat_herm (u a) (w i)
        _ = inner ℂ (u a) ((μC : ℂ) • w i) := by rw [hμC]
        _ = (μC : ℂ) * inner ℂ (u a) (w i) := by rw [inner_smul_right]
    have hμC_val : (μC : ℂ) = ((cluster a₀ : ℕ) : ℂ) :=
      mul_right_cancel₀ ha₀ (hcoeff_eq a₀).symm
    have hzero_outside : ∀ a : Fin d, cluster a ≠ cluster a₀ → inner ℂ (u a) (w i) = 0 := by
      intro a hne
      have h1 := hcoeff_eq a
      rw [hμC_val] at h1
      have hdiff_ne : (((cluster a : ℕ) : ℂ) - ((cluster a₀ : ℕ) : ℂ)) ≠ 0 := by
        intro h0
        have hnat : (cluster a : ℕ) = (cluster a₀ : ℕ) := by
          have : (((cluster a : ℕ) : ℂ)) = (((cluster a₀ : ℕ) : ℂ)) := sub_eq_zero.mp h0
          exact_mod_cast this
        exact hne (Fin.ext hnat)
      have hmul0 : (((cluster a : ℕ) : ℂ) - ((cluster a₀ : ℕ) : ℂ)) * inner ℂ (u a) (w i) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp hmul0).resolve_left hdiff_ne
    have hdisp1 : dispersion (matOp S₁) (w i) ≤ r := by
      have hopt := dispersion_le_of_real (matOp_isSymmetric hS₁) hwi_ne (center (cluster a₀))
      rw [hwi_norm, div_one] at hopt
      have hnorm_sq : ‖matOp S₁ (w i) - (center (cluster a₀) : ℂ) • w i‖ ^ 2 ≤ r ^ 2 := by
        rw [← u.sum_sq_norm_inner_right]
        have hterm : ∀ a : Fin d,
            ‖inner ℂ (u a) (matOp S₁ (w i) - (center (cluster a₀) : ℂ) • w i)‖ ^ 2 ≤
              r ^ 2 * ‖inner ℂ (u a) (w i)‖ ^ 2 := by
          intro a
          have hinner :
              inner ℂ (u a) (matOp S₁ (w i) - (center (cluster a₀) : ℂ) • w i) =
                ((ev a - center (cluster a₀) : ℝ) : ℂ) * inner ℂ (u a) (w i) := by
            rw [inner_sub_right, inner_smul_right, ← matOp_symm_inner hS₁, hev a,
              inner_smul_left, Complex.conj_ofReal, Complex.ofReal_sub]
            ring
          rw [hinner, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
          by_cases hcl : cluster a = cluster a₀
          · have hrab : |ev a - center (cluster a₀)| ≤ r := by rw [← hcl]; exact hrad a
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hrab 2
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          · rw [hzero_outside a hcl, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
        calc
          ∑ a : Fin d, ‖inner ℂ (u a) (matOp S₁ (w i) - (center (cluster a₀) : ℂ) • w i)‖ ^ 2
              ≤ ∑ a : Fin d, r ^ 2 * ‖inner ℂ (u a) (w i)‖ ^ 2 :=
            Finset.sum_le_sum fun a _ => hterm a
          _ = r ^ 2 * ∑ a : Fin d, ‖inner ℂ (u a) (w i)‖ ^ 2 := by rw [← Finset.mul_sum]
          _ = r ^ 2 * ‖w i‖ ^ 2 := by rw [u.sum_sq_norm_inner_right]
          _ = r ^ 2 := by rw [hwi_norm, one_pow, mul_one]
      have hle : ‖matOp S₁ (w i) - (center (cluster a₀) : ℂ) • w i‖ ≤ r := by
        nlinarith [norm_nonneg (matOp S₁ (w i) - (center (cluster a₀) : ℂ) • w i)]
      exact hopt.trans hle
    have hdisp2 : dispersion (matOp S₂) (w i) ≤ hsNorm (S₁ * S₂ - S₂ * S₁) / δ := by
      have hopt := dispersion_le_of_real (matOp_isSymmetric hS₂) hwi_ne μS
      rw [hwi_norm, div_one] at hopt
      have hle : ‖matOp S₂ (w i) - (μS : ℂ) • w i‖ ≤ hsNorm (S₁ * S₂ - S₂ * S₁) / δ := by
        rw [← hμS, ← _root_.sub_apply]
        calc
          ‖(matOp S₂ - matOp S₂tilde) (w i)‖ ≤ ‖matOp S₂ - matOp S₂tilde‖ * ‖w i‖ :=
            ContinuousLinearMap.le_opNorm _ (w i)
          _ = ‖matOp S₂ - matOp S₂tilde‖ := by rw [hwi_norm, mul_one]
          _ ≤ hsNorm (S₁ * S₂ - S₂ * S₁) / δ := hop_bound
      exact hopt.trans hle
    exact ⟨hdisp1, hdisp2⟩
  refine ⟨⟨w, hw_disp⟩, fun ε₁ ε₂ hε₁ hε₂ => ?_⟩
  unfold IsEpsClassical
  rw [eq_top_iff, ← w.toBasis.span_eq]
  refine Submodule.span_mono ?_
  rintro x ⟨i, rfl⟩
  have hwi_norm : ‖w i‖ = 1 := w.orthonormal.1 i
  have hwi_ne : w i ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hwi_norm; norm_num at hwi_norm
  intro k
  fin_cases k
  · refine ⟨hwi_ne, ?_⟩
    have h1 := (hw_disp i).1
    unfold dispersion at h1
    rw [hwi_norm, div_one] at h1
    change ‖matOp S₁ (w i) - (rayleigh (matOp S₁) (w i) : ℂ) • w i‖ < ε₁ * ‖w i‖
    rw [hwi_norm, mul_one]
    linarith
  · refine ⟨hwi_ne, ?_⟩
    have h2 := (hw_disp i).2
    unfold dispersion at h2
    rw [hwi_norm, div_one] at h2
    have hlt : hsNorm (S₁ * S₂ - S₂ * S₁) / δ < ε₂ :=
      (div_lt_iff₀ hδ).mpr (by linarith : hsNorm (S₁ * S₂ - S₂ * S₁) < ε₂ * δ)
    change ‖matOp S₂ (w i) - (rayleigh (matOp S₂) (w i) : ℂ) • w i‖ < ε₂ * ‖w i‖
    rw [hwi_norm, mul_one]
    linarith

/-! ### Section 4: Exact Pauli Matrix Threshold -/

private lemma pauliX_herm : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

private lemma pauliY_herm : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

private lemma pauliX_apply (v : EuclideanSpace ℂ (Fin 2)) :
    (matOp pauliX v).ofLp 0 = v.ofLp 1 ∧ (matOp pauliX v).ofLp 1 = v.ofLp 0 := by
  constructor <;> simp [matOp_apply, pauliX, Fin.sum_univ_two]

private lemma pauliY_apply (v : EuclideanSpace ℂ (Fin 2)) :
    (matOp pauliY v).ofLp 0 = -Complex.I * v.ofLp 1 ∧
    (matOp pauliY v).ofLp 1 = Complex.I * v.ofLp 0 := by
  constructor <;> simp [matOp_apply, pauliY, Fin.sum_univ_two]

private lemma norm_pauliX (v : EuclideanSpace ℂ (Fin 2)) : ‖matOp pauliX v‖ = ‖v‖ := by
  have hsq : ‖matOp pauliX v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      (pauliX_apply v).1, (pauliX_apply v).2]
    ring
  nlinarith [norm_nonneg (matOp pauliX v), norm_nonneg v]

private lemma norm_pauliY (v : EuclideanSpace ℂ (Fin 2)) : ‖matOp pauliY v‖ = ‖v‖ := by
  have hsq : ‖matOp pauliY v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      (pauliY_apply v).1, (pauliY_apply v).2, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    ring
  nlinarith [norm_nonneg (matOp pauliY v), norm_nonneg v]

private lemma pauli_inner_re (v : EuclideanSpace ℂ (Fin 2)) :
    (inner ℂ v (matOp pauliX v)).re = 2 * (star (v.ofLp 0) * v.ofLp 1).re ∧
    (inner ℂ v (matOp pauliY v)).re = 2 * (star (v.ofLp 0) * v.ofLp 1).im := by
  have hX : inner ℂ v (matOp pauliX v) =
      star (v.ofLp 0) * v.ofLp 1 + star (v.ofLp 1) * v.ofLp 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, (pauliX_apply v).1, (pauliX_apply v).2]
    ring
  have hY : inner ℂ v (matOp pauliY v) =
      -Complex.I * (star (v.ofLp 0) * v.ofLp 1) + Complex.I * (star (v.ofLp 1) * v.ofLp 0) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, Fin.sum_univ_two, (pauliY_apply v).1, (pauliY_apply v).2]
    ring
  have hconj : star (v.ofLp 1) * v.ofLp 0 = star (star (v.ofLp 0) * v.ofLp 1) := by
    simp [mul_comm]
  constructor
  · rw [hX, hconj, Complex.add_re]
    simp only [Complex.star_def, Complex.conj_re]
    ring
  · rw [hY, hconj, Complex.add_re]
    simp only [Complex.star_def, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    ring

private lemma pauli_dispersion_formulas {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    dispersion (matOp pauliX) v ^ 2 =
      1 - (2 * (star (v.ofLp 0) * v.ofLp 1).re / ‖v‖ ^ 2) ^ 2 ∧
    dispersion (matOp pauliY) v ^ 2 =
      1 - (2 * (star (v.ofLp 0) * v.ofLp 1).im / ‖v‖ ^ 2) ^ 2 := by
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hoptX := (rayleigh_optimality (matOp_isSymmetric pauliX_herm) hv).2.1
  have hoptY := (rayleigh_optimality (matOp_isSymmetric pauliY_herm) hv).2.1
  rw [norm_pauliX] at hoptX
  rw [norm_pauliY] at hoptY
  constructor
  · unfold dispersion
    rw [div_pow, hoptX]
    unfold rayleigh
    rw [(pauli_inner_re v).1]
    field_simp [hv2]
  · unfold dispersion
    rw [div_pow, hoptY]
    unfold rayleigh
    rw [(pauli_inner_re v).2]
    field_simp [hv2]

private lemma pauli_sum_sq_ge_one {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    1 ≤ dispersion (matOp pauliX) v ^ 2 + dispersion (matOp pauliY) v ^ 2 := by
  rw [(pauli_dispersion_formulas hv).1, (pauli_dispersion_formulas hv).2]
  set w : ℂ := star (v.ofLp 0) * v.ofLp 1
  have hnorm_v : ‖v‖ ^ 2 = ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖v.ofLp 0‖ ^ 2 * ‖v.ofLp 1‖ ^ 2 := by
    have h1 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [h1]
    simp only [w, norm_mul, norm_star, mul_pow]
  have hv4 : 0 < (‖v‖ ^ 2) ^ 2 := by positivity
  have hnum : 4 * (w.re ^ 2 + w.im ^ 2) ≤ (‖v‖ ^ 2) ^ 2 := by
    rw [hw_sq, hnorm_v]
    nlinarith [sq_nonneg (‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2)]
  have hfrac : (2 * w.re / ‖v‖ ^ 2) ^ 2 + (2 * w.im / ‖v‖ ^ 2) ^ 2 ≤ 1 := by
    have heq : (2 * w.re / ‖v‖ ^ 2) ^ 2 + (2 * w.im / ‖v‖ ^ 2) ^ 2 =
        4 * (w.re ^ 2 + w.im ^ 2) / (‖v‖ ^ 2) ^ 2 := by ring
    rw [heq, div_le_one hv4]
    exact hnum
  linarith

private lemma part4_pauliThreshold : PauliExactThreshold := by
  have hcomm_norm : ‖matOp (pauliX * pauliY - pauliY * pauliX)‖ = 2 := by
    have hcomm_apply : ∀ v : EuclideanSpace ℂ (Fin 2),
        ‖matOp (pauliX * pauliY - pauliY * pauliX) v‖ = 2 * ‖v‖ := by
      intro v
      have h0 : (matOp (pauliX * pauliY - pauliY * pauliX) v).ofLp 0 = 2 * Complex.I * v.ofLp 0 := by
        rw [matOp_sub, _root_.sub_apply, matOp_mul, matOp_mul]
        simp only [PiLp.sub_apply, (pauliX_apply _).1, (pauliY_apply _).1, (pauliY_apply _).2,
          (pauliX_apply _).2]
        ring
      have h1 : (matOp (pauliX * pauliY - pauliY * pauliX) v).ofLp 1 = -2 * Complex.I * v.ofLp 1 := by
        rw [matOp_sub, _root_.sub_apply, matOp_mul, matOp_mul]
        simp only [PiLp.sub_apply, (pauliX_apply _).1, (pauliY_apply _).1, (pauliY_apply _).2,
          (pauliX_apply _).2]
        ring
      have hsq : ‖matOp (pauliX * pauliY - pauliY * pauliX) v‖ ^ 2 = (2 * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two, h0, h1]
        have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
        simp only [norm_mul, norm_neg, Complex.norm_I, hn2, mul_one, mul_pow]
        ring
      nlinarith [norm_nonneg (matOp (pauliX * pauliY - pauliY * pauliX) v), norm_nonneg v]
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => (hcomm_apply v).le
    · let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hle := ContinuousLinearMap.le_opNorm (matOp (pauliX * pauliY - pauliY * pauliX)) e0
      rw [hcomm_apply e0, he0, mul_one] at hle
      simpa using hle
  have hge1 : ∀ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 →
      1 ≤ dispersion (matOp pauliX) v ^ 2 + dispersion (matOp pauliY) v ^ 2 := by
    intro v hv
    have hvne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
    exact pauli_sum_sq_ge_one hvne
  have heq1 : ∃ v : EuclideanSpace ℂ (Fin 2), ‖v‖ = 1 ∧
      dispersion (matOp pauliX) v ^ 2 + dispersion (matOp pauliY) v ^ 2 = 1 := by
    let v : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [norm_nonneg v]
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
    refine ⟨v, hv_norm, ?_⟩
    rw [(pauli_dispersion_formulas hv_ne).1, (pauli_dispersion_formulas hv_ne).2, hv_norm, one_pow,
      div_one, div_one]
    have hw : star (v.ofLp 0) * v.ofLp 1 = ((1 / 2 : ℝ) : ℂ) := by
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hreal : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
      rw [hreal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast; norm_num
    rw [hw]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    norm_num
  refine ⟨pauliX_herm, pauliY_herm, hcomm_norm, hge1, heq1, ?_⟩
  intro ε₁ ε₂ hε₁ hε₂
  constructor
  · intro hclass
    by_contra hle
    push Not at hle
    have hempty : {x : EuclideanSpace ℂ (Fin 2) |
        ∀ k : Fin 2, IsApproxEigenvector (![matOp pauliX, matOp pauliY] k) (![ε₁, ε₂] k) x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      have ⟨hx, h1⟩ := hall 0
      have ⟨_, h2⟩ := hall 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hd1 : dispersion (matOp pauliX) x < ε₁ := (div_lt_iff₀ hxpos).mpr h1
      have hd2 : dispersion (matOp pauliY) x < ε₂ := (div_lt_iff₀ hxpos).mpr h2
      have hsq1 : dispersion (matOp pauliX) x ^ 2 < ε₁ ^ 2 :=
        pow_lt_pow_left₀ hd1 (div_nonneg (norm_nonneg _) hxpos.le) two_ne_zero
      have hsq2 : dispersion (matOp pauliY) x ^ 2 < ε₂ ^ 2 :=
        pow_lt_pow_left₀ hd2 (div_nonneg (norm_nonneg _) hxpos.le) two_ne_zero
      linarith [pauli_sum_sq_ge_one hx]
    unfold IsEpsClassical at hclass
    rw [hempty, Submodule.span_empty] at hclass
    have : Nontrivial (EuclideanSpace ℂ (Fin 2)) := inferInstance
    exact bot_ne_top hclass
  · intro hgt
    set lo := max (0 : ℝ) (1 - ε₂ ^ 2) with hlo_def
    set hi := min (1 : ℝ) (ε₁ ^ 2) with hhi_def
    have hlo_lt_hi : lo < hi := by
      rw [hlo_def, hhi_def, max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by norm_num, sq_pos_of_pos hε₁⟩, ⟨by nlinarith, by linarith⟩⟩
    set t := (lo + hi) / 2 with ht_def
    have ht0 : 0 < t := by
      have : 0 ≤ lo := le_max_left _ _
      linarith [hlo_lt_hi, ht_def]
    have ht1 : t < 1 := by
      have : hi ≤ 1 := min_le_left _ _
      linarith [hlo_lt_hi, ht_def]
    have ht_lt_e1 : t < ε₁ ^ 2 := by
      have : hi ≤ ε₁ ^ 2 := min_le_right _ _
      linarith [hlo_lt_hi, ht_def]
    have h1t_lt_e2 : 1 - t < ε₂ ^ 2 := by
      have : 1 - ε₂ ^ 2 ≤ lo := le_max_right _ _
      linarith [hlo_lt_hi, ht_def]
    set s := Real.sqrt t
    set c := Real.sqrt (1 - t)
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht0.le
    have hc_sq : c ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
    set ζ : ℂ := (c : ℂ) + (s : ℂ) * Complex.I
    have hζ_norm_sq : ‖ζ‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [ζ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, Complex.add_im, Complex.mul_im]
      nlinarith [hs_sq, hc_sq]
    have hζ_ne : ζ ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hζ_norm_sq; norm_num at hζ_norm_sq
    let vPlus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, ζ]
    let vMinus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -ζ]
    have hcheck : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
        ∀ v : EuclideanSpace ℂ (Fin 2), v.ofLp 0 = 1 → v.ofLp 1 = (sgn : ℂ) * ζ →
        ∀ k : Fin 2, IsApproxEigenvector (![matOp pauliX, matOp pauliY] k) (![ε₁, ε₂] k) v := by
      intro sgn hsgn v hv0 hv1 k
      have hv_norm_sq : ‖v‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0, hv1, norm_one, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hsgn, one_mul, hζ_norm_sq]
        norm_num
      have hv_ne : v ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hv_norm_sq; norm_num at hv_norm_sq
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      have hw_re : (star (v.ofLp 0) * v.ofLp 1).re = sgn * c := by
        rw [hv0, hv1, star_one, one_mul]
        simp only [ζ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im]
        ring
      have hw_im : (star (v.ofLp 0) * v.ofLp 1).im = sgn * s := by
        rw [hv0, hv1, star_one, one_mul]
        simp only [ζ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.add_im, Complex.I_re, Complex.I_im]
        ring
      refine Fin.cases ?_ (fun k' => ?_) k
      · refine ⟨hv_ne, ?_⟩
        simp only [Matrix.cons_val_zero]
        have hdisp := (pauli_dispersion_formulas hv_ne).1
        rw [hv_norm_sq, hw_re] at hdisp
        have hsq_eq : dispersion (matOp pauliX) v ^ 2 = t := by
          rw [hdisp]
          have : (2 * (sgn * c) / 2) ^ 2 = sgn ^ 2 * c ^ 2 := by ring
          rw [this, hsgn, one_mul, hc_sq]
          ring
        have hd_lt : dispersion (matOp pauliX) v < ε₁ := by
          nlinarith [hsq_eq, ht_lt_e1, div_nonneg (norm_nonneg (matOp pauliX v - (rayleigh (matOp pauliX) v : ℂ) • v)) hvpos.le]
        exact (div_lt_iff₀ hvpos).mp hd_lt
      · fin_cases k'
        refine ⟨hv_ne, ?_⟩
        change ‖matOp pauliY v - (rayleigh (matOp pauliY) v : ℂ) • v‖ < ε₂ * ‖v‖
        have hdisp := (pauli_dispersion_formulas hv_ne).2
        rw [hv_norm_sq, hw_im] at hdisp
        have hsq_eq : dispersion (matOp pauliY) v ^ 2 = 1 - t := by
          rw [hdisp]
          have : (2 * (sgn * s) / 2) ^ 2 = sgn ^ 2 * s ^ 2 := by ring
          rw [this, hsgn, one_mul, hs_sq]
        have hd_lt : dispersion (matOp pauliY) v < ε₂ := by
          nlinarith [hsq_eq, h1t_lt_e2, div_nonneg (norm_nonneg (matOp pauliY v - (rayleigh (matOp pauliY) v : ℂ) • v)) hvpos.le]
        exact (div_lt_iff₀ hvpos).mp hd_lt
    have hvP_mem : vPlus ∈ Submodule.span ℂ {x : EuclideanSpace ℂ (Fin 2) |
        ∀ k : Fin 2, IsApproxEigenvector (![matOp pauliX, matOp pauliY] k) (![ε₁, ε₂] k) x} :=
      Submodule.subset_span (hcheck 1 (by norm_num) vPlus rfl (by simp [vPlus]))
    have hvM_mem : vMinus ∈ Submodule.span ℂ {x : EuclideanSpace ℂ (Fin 2) |
        ∀ k : Fin 2, IsApproxEigenvector (![matOp pauliX, matOp pauliY] k) (![ε₁, ε₂] k) x} :=
      Submodule.subset_span (hcheck (-1) (by norm_num) vMinus rfl (by simp [vMinus]))
    unfold IsEpsClassical
    rw [eq_top_iff]
    intro x _
    have hx_decomp : x =
        ((x.ofLp 0 + x.ofLp 1 / ζ) / 2) • vPlus + ((x.ofLp 0 - x.ofLp 1 / ζ) / 2) • vMinus := by
      ext i
      fin_cases i
      · simp [vPlus, vMinus]
        ring
      · simp [vPlus, vMinus]
        field_simp [hζ_ne]
        ring
    rw [hx_decomp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hvP_mem) (Submodule.smul_mem _ _ hvM_mem)

/-! ### Section 5: Gaussian Wave-Packet Minimum-Uncertainty Identities -/

private lemma hasDerivAt_wavePacket (a b σ t : ℝ) :
    HasDerivAt (wavePacket a b σ)
      ((Complex.I * (a : ℂ) - (((t - b) / σ ^ 2 : ℝ) : ℂ)) * wavePacket a b σ t) t := by
  unfold wavePacket
  have h1_arg : HasDerivAt (fun s : ℝ => Complex.I * ((a * s : ℝ) : ℂ)) (Complex.I * (a : ℂ)) t := by
    have hreal : HasDerivAt (fun s : ℝ => a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have hcoe : HasDerivAt (fun s : ℝ => ((a * s : ℝ) : ℂ)) (a : ℂ) t := hreal.ofReal_comp
    exact hcoe.const_mul Complex.I
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((a * s : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((a * t : ℝ) : ℂ)) * (Complex.I * (a : ℂ))) t := h1_arg.cexp
  have h2_arg : HasDerivAt (fun s : ℝ => -((s - b) ^ 2) / (2 * σ ^ 2))
      (-((t - b) / σ ^ 2)) t := by
    have hsub : HasDerivAt (fun s : ℝ => s - b) 1 t := by
      simpa using (hasDerivAt_id t).sub_const b
    have hsq : HasDerivAt (fun s : ℝ => (s - b) ^ 2) (2 * (t - b)) t := by
      have hmul : HasDerivAt (fun s : ℝ => (s - b) * (s - b)) (1 * (t - b) + (t - b) * 1) t :=
        hsub.mul hsub
      have hfun : (fun s : ℝ => (s - b) * (s - b)) = fun s : ℝ => (s - b) ^ 2 := by
        funext s; ring
      rw [hfun] at hmul
      refine hmul.congr_deriv ?_
      ring
    refine ((hsq.neg).div_const (2 * σ ^ 2)).congr_deriv ?_
    by_cases hσ : σ = 0
    · subst hσ; simp
    · have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
      field_simp [hσ2]
  have h2_real : HasDerivAt (fun s : ℝ => Real.exp (-((s - b) ^ 2) / (2 * σ ^ 2)))
      (Real.exp (-((t - b) ^ 2) / (2 * σ ^ 2)) * (-((t - b) / σ ^ 2))) t := h2_arg.exp
  have h2 : HasDerivAt (fun s : ℝ => ((Real.exp (-((s - b) ^ 2) / (2 * σ ^ 2)) : ℝ) : ℂ))
      (((Real.exp (-((t - b) ^ 2) / (2 * σ ^ 2)) * (-((t - b) / σ ^ 2)) : ℝ) : ℂ)) t :=
    h2_real.ofReal_comp
  refine (h1.mul h2).congr_deriv ?_
  push_cast
  ring

private lemma norm_sq_wavePacket (a b σ t : ℝ) :
    ‖wavePacket a b σ t‖ ^ 2 = Real.exp (-((t - b) ^ 2) / σ ^ 2) := by
  unfold wavePacket
  rw [norm_mul]
  have h1 : ‖Complex.exp (Complex.I * ((a * t : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (a * t)
  rw [h1, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma integral_gauss_zero (c : ℝ) :
    (∫ u : ℝ, Real.exp (-c * u ^ 2)) = Real.sqrt (Real.pi / c) :=
  integral_gaussian c

private lemma integral_gauss_one (c : ℝ) :
    (∫ u : ℝ, u * Real.exp (-c * u ^ 2)) = 0 := by
  have h := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun u : ℝ => u * Real.exp (-c * u ^ 2))
  have hneg : (fun u : ℝ => -u * Real.exp (-c * (-u) ^ 2)) =
      fun u : ℝ => -(u * Real.exp (-c * u ^ 2)) := by
    funext u; rw [neg_sq]; ring
  rw [hneg, MeasureTheory.integral_neg] at h
  linarith

private lemma integral_gauss_two' {c : ℝ} (hc : 0 < c) :
    (∫ u : ℝ, u ^ 2 * Real.exp (-c * u ^ 2)) = (1 / (2 * c)) * Real.sqrt (Real.pi / c) := by
  let u : ℝ → ℝ := id
  let u' : ℝ → ℝ := fun _ => 1
  let v : ℝ → ℝ := fun x => -(1 / (2 * c)) * Real.exp (-c * x ^ 2)
  let v' : ℝ → ℝ := fun x => x * Real.exp (-c * x ^ 2)
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x => hasDerivAt_id x
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := by
    intro x
    have hsq : HasDerivAt (fun s : ℝ => -c * s ^ 2) (-2 * c * x) x := by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      refine (h1.const_mul (-c)).congr_deriv ?_; ring
    refine (hsq.exp.const_mul (-(1 / (2 * c)))).congr_deriv ?_
    dsimp only [v']
    field_simp [hc.ne']
  have huv' : Integrable (u * v') := by
    have hfun : (u * v') = fun x : ℝ => x ^ 2 * Real.exp (-c * x ^ 2) := by
      funext x; simp only [Pi.mul_apply, u, v', id_eq]; ring
    rw [hfun]
    have hdom : Integrable (fun x : ℝ => (2 / c) * Real.exp (-(c / 2) * x ^ 2)) :=
      (integrable_exp_neg_mul_sq (by linarith)).const_mul (2 / c)
    refine hdom.mono'
      ((by fun_prop : Continuous fun x : ℝ => x ^ 2 * Real.exp (-c * x ^ 2)).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
    have hexp : (c / 2) * x ^ 2 ≤ Real.exp ((c / 2) * x ^ 2) := by
      linarith [Real.add_one_le_exp ((c / 2) * x ^ 2)]
    have hstep : (c / 2) * x ^ 2 * Real.exp (-c * x ^ 2) ≤
        Real.exp ((c / 2) * x ^ 2) * Real.exp (-c * x ^ 2) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    rw [← Real.exp_add, show (c / 2) * x ^ 2 + -c * x ^ 2 = -(c / 2) * x ^ 2 by ring] at hstep
    have hpos : 0 < c / 2 := by linarith
    have hle := (le_div_iff₀ hpos).mpr
      (by linarith : x ^ 2 * Real.exp (-c * x ^ 2) * (c / 2) ≤ Real.exp (-(c / 2) * x ^ 2))
    have heq : Real.exp (-(c / 2) * x ^ 2) / (c / 2) = (2 / c) * Real.exp (-(c / 2) * x ^ 2) := by
      field_simp [hc.ne']
    linarith
  have hu'v : Integrable (u' * v) := by
    have hfun : (u' * v) = fun x : ℝ => -(1 / (2 * c)) * Real.exp (-c * x ^ 2) := by
      funext x; simp [u', v]
    rw [hfun]
    exact (integrable_exp_neg_mul_sq hc).const_mul _
  have huv : Integrable (u * v) := by
    have hfun : (u * v) = fun x : ℝ => -(1 / (2 * c)) * (x * Real.exp (-c * x ^ 2)) := by
      funext x; simp only [Pi.mul_apply, u, v, id_eq]; ring
    rw [hfun]
    exact (integrable_mul_exp_neg_mul_sq hc).const_mul _
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => hv x) huv' hu'v huv
  have hlhs : (∫ x : ℝ, u x * v' x) = ∫ x : ℝ, x ^ 2 * Real.exp (-c * x ^ 2) := by
    congr 1; funext x; simp only [u, v', id_eq]; ring
  have hrhs : -(∫ x : ℝ, u' x * v x) = (1 / (2 * c)) * ∫ x : ℝ, Real.exp (-c * x ^ 2) := by
    rw [← MeasureTheory.integral_neg, ← MeasureTheory.integral_const_mul]
    congr 1; funext x; simp only [u', v]; ring
  rw [hlhs, hrhs, integral_gaussian c] at hibp
  exact hibp

private lemma part5_gaussianWavePacket : GaussianWavePacketMinUncertainty := by
  intro a b σ hσ
  dsimp only
  set c : ℝ := 1 / σ ^ 2
  have hc : 0 < c := by positivity
  have hsqrt_val : Real.sqrt (Real.pi / c) = σ * Real.sqrt Real.pi := by
    have hdiv : Real.pi / c = σ ^ 2 * Real.pi := by simp only [c]; field_simp [hσ.ne']
    rw [hdiv, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hnorm_eq : ∀ t : ℝ, ‖wavePacket a b σ t‖ ^ 2 = Real.exp (-c * (t - b) ^ 2) := by
    intro t
    rw [norm_sq_wavePacket]
    congr 1
    simp only [c]
    field_simp [hσ.ne']
  have hnormSq : (∫ t : ℝ, ‖wavePacket a b σ t‖ ^ 2) = σ * Real.sqrt Real.pi := by
    simp_rw [hnorm_eq]
    rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => Real.exp (-c * u ^ 2)) b,
      integral_gauss_zero c, hsqrt_val]
  have hnorm_pos : 0 < σ * Real.sqrt Real.pi := by positivity
  have hmeanX : (∫ t : ℝ, t * ‖wavePacket a b σ t‖ ^ 2) / (∫ t : ℝ, ‖wavePacket a b σ t‖ ^ 2) = b := by
    rw [hnormSq]
    have hshift :
        (∫ t : ℝ, t * ‖wavePacket a b σ t‖ ^ 2) =
          ∫ u : ℝ, (u + b) * Real.exp (-c * u ^ 2) := by
      simp_rw [hnorm_eq]
      have hsub := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
        (fun t : ℝ => t * Real.exp (-c * (t - b) ^ 2)) b
      simpa [add_sub_cancel_right] using hsub.symm
    rw [hshift]
    have hsplit : (fun u : ℝ => (u + b) * Real.exp (-c * u ^ 2)) =
        fun u : ℝ => u * Real.exp (-c * u ^ 2) + b * Real.exp (-c * u ^ 2) := by
      funext u; ring
    rw [hsplit, MeasureTheory.integral_add (integrable_mul_exp_neg_mul_sq hc)
      ((integrable_exp_neg_mul_sq hc).const_mul b),
      integral_gauss_one c, zero_add, MeasureTheory.integral_const_mul,
      integral_gauss_zero c, hsqrt_val]
    exact mul_div_cancel_right₀ b hnorm_pos.ne'
  have hvarX :
      (∫ t : ℝ, (t - b) ^ 2 * ‖wavePacket a b σ t‖ ^ 2) / (∫ t : ℝ, ‖wavePacket a b σ t‖ ^ 2) =
        σ ^ 2 / 2 := by
    rw [hnormSq]
    simp_rw [hnorm_eq]
    rw [MeasureTheory.integral_sub_right_eq_self (fun u : ℝ => u ^ 2 * Real.exp (-c * u ^ 2)) b,
      integral_gauss_two' hc, hsqrt_val]
    have h1 : 1 / (2 * c) = σ ^ 2 / 2 := by simp only [c]; field_simp [hσ.ne']
    rw [h1]
    exact mul_div_cancel_right₀ _ hnorm_pos.ne'
  have hmom_formula : ∀ t : ℝ,
      momAction a b σ t =
        ((a : ℂ) + Complex.I * (((t - b) / σ ^ 2 : ℝ) : ℂ)) * wavePacket a b σ t := by
    intro t
    unfold momAction
    rw [(hasDerivAt_wavePacket a b σ t).deriv]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((a : ℂ) * wavePacket a b σ t) * hI2
  have hmeanP :
      (∫ t : ℝ, (star (wavePacket a b σ t) * momAction a b σ t).re) /
          (∫ t : ℝ, ‖wavePacket a b σ t‖ ^ 2) = a := by
    have hintegrand : ∀ t : ℝ,
        (star (wavePacket a b σ t) * momAction a b σ t).re = a * ‖wavePacket a b σ t‖ ^ 2 := by
      intro t
      rw [hmom_formula t]
      have hmul : star (wavePacket a b σ t) *
          (((a : ℂ) + Complex.I * (((t - b) / σ ^ 2 : ℝ) : ℂ)) * wavePacket a b σ t) =
          ((a : ℂ) + Complex.I * (((t - b) / σ ^ 2 : ℝ) : ℂ)) *
            ((‖wavePacket a b σ t‖ ^ 2 : ℝ) : ℂ) := by
        have hst : star (wavePacket a b σ t) * wavePacket a b σ t =
            ((‖wavePacket a b σ t‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
        calc
          star (wavePacket a b σ t) *
              (((a : ℂ) + Complex.I * (((t - b) / σ ^ 2 : ℝ) : ℂ)) * wavePacket a b σ t)
              = ((a : ℂ) + Complex.I * (((t - b) / σ ^ 2 : ℝ) : ℂ)) *
                  (star (wavePacket a b σ t) * wavePacket a b σ t) := by ring
          _ = _ := by rw [hst]
      rw [hmul]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
      ring
    simp_rw [hintegrand]
    rw [MeasureTheory.integral_const_mul, hnormSq]
    exact mul_div_cancel_right₀ a hnorm_pos.ne'
  have hvarP :
      (∫ t : ℝ, ‖momAction a b σ t - (a : ℂ) * wavePacket a b σ t‖ ^ 2) /
          (∫ t : ℝ, ‖wavePacket a b σ t‖ ^ 2) = 1 / (2 * σ ^ 2) := by
    have hintegrand : ∀ t : ℝ,
        ‖momAction a b σ t - (a : ℂ) * wavePacket a b σ t‖ ^ 2 =
          (1 / σ ^ 4) * ((t - b) ^ 2 * ‖wavePacket a b σ t‖ ^ 2) := by
      intro t
      rw [hmom_formula t]
      have hsub : ((a : ℂ) + Complex.I * (((t - b) / σ ^ 2 : ℝ) : ℂ)) * wavePacket a b σ t -
          (a : ℂ) * wavePacket a b σ t =
          Complex.I * (((t - b) / σ ^ 2 : ℝ) : ℂ) * wavePacket a b σ t := by ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, div_pow]
      ring
    simp_rw [hintegrand]
    rw [MeasureTheory.integral_const_mul, mul_div_assoc, hvarX]
    field_simp [hσ.ne']
  have hsat : Real.sqrt (σ ^ 2 / 2) * Real.sqrt (1 / (2 * σ ^ 2)) = 1 / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (σ ^ 2 / 2) * (1 / (2 * σ ^ 2)) = (1 / 2 : ℝ) ^ 2 := by
      field_simp [hσ.ne']
    rw [hprod, Real.sqrt_sq (by norm_num)]
  refine ⟨hasDerivAt_wavePacket a b σ, hnormSq, hmeanX, hvarX, hmeanP, hvarP, ?_⟩
  rw [hvarX, hvarP]
  exact hsat

end OMA.S_mo_302277_Proof

theorem OMA.solution : type_of% @OMA.S_mo_302277.main :=
  ⟨OMA.S_mo_302277_Proof.part1_rayleighAndRobertson,
   OMA.S_mo_302277_Proof.part2_commutingPerturbation,
   OMA.S_mo_302277_Proof.part3_spectralCluster,
   OMA.S_mo_302277_Proof.part4_pauliThreshold,
   OMA.S_mo_302277_Proof.part5_gaussianWavePacket⟩
