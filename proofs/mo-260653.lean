import OMAStatements.S_mo_260653
import Mathlib

/-!
Proof for mo-260653. The uniform measure on the sphere is invariant under every linear
isometry (the cone construction commutes with it and Lebesgue measure is invariant), hence under
coordinate sign flips and coordinate swaps; this gives E[x_a x_b] = 1/N if a = b and 0 otherwise.
With independence (Fubini on the product measure), E[(v_i . v_j)^2] = 1/N for i distinct from j,
and the diagonal entries of V^T V are exactly 1, so the expected squared Frobenius norm of
V^T V - I equals n (n - 1) / N. The first moment is at most the square root of the second.
-/

namespace MO260653

open MeasureTheory Metric Filter Topology Matrix OMA.S_mo_260653
open scoped Pointwise

/-- A linear isometry acting on the sphere. -/
noncomputable def sph {N : ℕ} (L : E N ≃ₗᵢ[ℝ] E N) (x : sphere (0 : E N) 1) : sphere (0 : E N) 1 :=
  ⟨L x, by simp⟩

lemma sph_cont {N : ℕ} (L : E N ≃ₗᵢ[ℝ] E N) : Continuous (sph L) :=
  (L.continuous.comp continuous_subtype_val).subtype_mk _

lemma toSphere_map {N : ℕ} (L : E N ≃ₗᵢ[ℝ] E N) :
    Measure.map (sph L) (volume : Measure (E N)).toSphere = (volume : Measure (E N)).toSphere := by
  ext s hs
  rw [Measure.map_apply (sph_cont L).measurable hs,
    Measure.toSphere_apply' _ ((sph_cont L).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • ((↑) '' (sph L ⁻¹' s) : Set (E N)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨sph L y, hy, rfl⟩, by simp [sph]⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨sph L.symm y, ?_, rfl⟩, ?_⟩
      · have : sph L (sph L.symm y) = y := by ext1; simp [sph]
        simpa [this] using hy
      · apply L.injective
        simp [sph, hx]
  rw [hset]
  exact (L.measurePreserving).measure_preimage_emb L.toHomeomorph.measurableEmbedding _


lemma unif_map {N : ℕ} (L : E N ≃ₗᵢ[ℝ] E N) :
    Measure.map (sph L) (unifSphere N) = unifSphere N := by
  rw [unifSphere, Measure.map_smul, toSphere_map]

instance unif_prob (N : ℕ) [NeZero N] : IsProbabilityMeasure (unifSphere N) := by
  constructor
  have h0 : (volume : Measure (E N)).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    refine mul_ne_zero (by simp [NeZero.ne N]) ?_
    exact (isOpen_ball.measure_ne_zero _ (nonempty_ball.2 one_pos))
  have h1 : (volume : Measure (E N)).toSphere Set.univ ≠ ⊤ := by
    rw [Measure.toSphere_apply_univ]
    exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  rw [unifSphere, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]

lemma integral_sph {N : ℕ} (L : E N ≃ₗᵢ[ℝ] E N) (g : sphere (0 : E N) 1 → ℝ) :
    ∫ x, g (sph L x) ∂(unifSphere N) = ∫ x, g x ∂(unifSphere N) := by
  conv_rhs => rw [← unif_map L]
  have hinj : Function.Injective (sph L) := fun x y h => by
    ext1; exact L.injective (congrArg Subtype.val h)
  rw [((sph_cont L).isClosedEmbedding hinj).measurableEmbedding.integral_map]

lemma coord_cont {N : ℕ} (a : Fin N) : Continuous fun x : sphere (0 : E N) 1 => (x : E N) a :=
  (PiLp.continuous_apply 2 _ a).comp continuous_subtype_val

lemma int_cont {N : ℕ} [NeZero N] (g : sphere (0 : E N) 1 → ℝ) (hg : Continuous g) :
    Integrable g (unifSphere N) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)


noncomputable def flipL {N : ℕ} (a : Fin N) : E N ≃ₗᵢ[ℝ] E N :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i => if i = a then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

lemma flipL_apply {N : ℕ} (a i : Fin N) (x : E N) :
    flipL a x i = if i = a then -x i else x i := by
  by_cases h : i = a <;> simp [flipL, h]

noncomputable def swapL {N : ℕ} (a c : Fin N) : E N ≃ₗᵢ[ℝ] E N :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a c)

lemma swapL_apply {N : ℕ} (a c : Fin N) (x : E N) : swapL a c x a = x c := by
  simp [swapL, Equiv.piCongrLeft']

lemma sum_sq_one {N : ℕ} (x : sphere (0 : E N) 1) : ∑ a, (x : E N) a ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (x : E N)
  have hx : ‖(x : E N)‖ = 1 := by simp
  rw [hx] at h
  simpa using h.symm

lemma mom2 {N : ℕ} [NeZero N] (a b : Fin N) :
    ∫ x, (x : E N) a * (x : E N) b ∂(unifSphere N) = if a = b then 1 / (N : ℝ) else 0 := by
  split_ifs with hab
  · subst hab
    have hc : ∀ c, ∫ x, (x : E N) c ^ 2 ∂(unifSphere N) = ∫ x, (x : E N) a ^ 2 ∂(unifSphere N) := by
      intro c
      rw [← integral_sph (swapL a c) (fun x => (x : E N) a ^ 2)]
      simp [sph, swapL_apply]
    have hsum : ∑ c, ∫ x, (x : E N) c ^ 2 ∂(unifSphere N) = 1 := by
      have hi : ∀ c ∈ (Finset.univ : Finset (Fin N)),
          Integrable (fun x : sphere (0 : E N) 1 => (x : E N) c ^ 2) (unifSphere N) :=
        fun c _ => int_cont _ ((coord_cont c).pow 2)
      have h1 := integral_finsetSum (μ := unifSphere N) Finset.univ hi
      rw [← h1]
      simp only [sum_sq_one, integral_const, probReal_univ, smul_eq_mul, mul_one]
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hN : (N : ℝ) ≠ 0 := by simp [NeZero.ne N]
    have e : ∀ x : sphere (0 : E N) 1, (x : E N) a * (x : E N) a = (x : E N) a ^ 2 :=
      fun x => by ring
    simp_rw [e]
    field_simp; linarith
  · have h := integral_sph (flipL a) (fun x => (x : E N) a * (x : E N) b)
    simp only [sph, flipL_apply, if_neg (Ne.symm hab)] at h
    have h2 : ∫ x, -(x : E N) a * (x : E N) b ∂(unifSphere N) =
        -∫ x, (x : E N) a * (x : E N) b ∂(unifSphere N) := by
      rw [← integral_neg]; congr 1; funext x; ring
    simp only [if_true] at h
    linarith


lemma indep2 {n N : ℕ} [NeZero N] {i j : Fin n} (hij : i ≠ j)
    (f g : sphere (0 : E N) 1 → ℝ) :
    ∫ v, f (v i) * g (v j) ∂(Measure.pi fun _ : Fin n => unifSphere N) =
      (∫ x, f x ∂(unifSphere N)) * ∫ x, g x ∂(unifSphere N) := by
  classical
  let F : Fin n → sphere (0 : E N) 1 → ℝ := fun k => if k = i then f else if k = j then g else fun _ => 1
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin n => unifSphere N) F
  have hl : ∀ v : Fin n → sphere (0 : E N) 1, ∏ k, F k (v k) = f (v i) * g (v j) := by
    intro v
    rw [Fintype.prod_eq_mul i j hij]
    · simp [F, Ne.symm hij]
    · intro k hk; simp [F, hk.1, hk.2]
  have hr : ∏ k, ∫ x, F k x ∂(unifSphere N) =
      (∫ x, f x ∂(unifSphere N)) * ∫ x, g x ∂(unifSphere N) := by
    rw [Fintype.prod_eq_mul i j hij]
    · simp [F, Ne.symm hij]
    · intro k hk; simp [F, hk.1, hk.2]
  simp only [hl] at h
  rw [h, hr]

lemma entry {N n : ℕ} (v : Fin n → sphere (0 : E N) 1) (i j : Fin n) :
    ((colMatrix v)ᵀ * colMatrix v - 1 : Matrix (Fin n) (Fin n) ℝ) i j =
      if i = j then 0 else ∑ a, (v i : E N) a * (v j : E N) a := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, colMatrix, Matrix.of_apply]
  split_ifs with h
  · subst h
    have := sum_sq_one (v i)
    simp only [sq] at this
    rw [this]; ring
  · ring

lemma frob_sq_gen {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    frob A ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma frob_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : 0 ≤ frob A := Real.sqrt_nonneg _

lemma frob_sq {N n : ℕ} (v : Fin n → sphere (0 : E N) 1) :
    frob ((colMatrix v)ᵀ * colMatrix v - 1) ^ 2 =
      ∑ i, ∑ j, if i = j then 0 else (∑ a, (v i : E N) a * (v j : E N) a) ^ 2 := by
  rw [frob_sq_gen]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [entry]; split_ifs <;> simp

lemma pcoord_cont {N n : ℕ} (i : Fin n) (a : Fin N) :
    Continuous fun v : Fin n → sphere (0 : E N) 1 => (v i : E N) a :=
  (coord_cont a).comp (continuous_apply i)

lemma pint {N n : ℕ} [NeZero N] (g : (Fin n → sphere (0 : E N) 1) → ℝ) (hg : Continuous g) :
    Integrable g (Measure.pi fun _ : Fin n => unifSphere N) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

lemma term {N n : ℕ} [NeZero N] (i j : Fin n) :
    ∫ v, (if i = j then 0 else (∑ a, (v i : E N) a * (v j : E N) a) ^ 2)
      ∂(Measure.pi fun _ : Fin n => unifSphere N) = if i = j then 0 else 1 / (N : ℝ) := by
  split_ifs with hij
  · simp
  have hexp : ∀ v : Fin n → sphere (0 : E N) 1, (∑ a, (v i : E N) a * (v j : E N) a) ^ 2 =
      ∑ a, ∑ b, ((v i : E N) a * (v i : E N) b) * ((v j : E N) a * (v j : E N) b) := by
    intro v
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hI : ∀ a b : Fin N, Integrable (fun v : Fin n → sphere (0 : E N) 1 =>
      ((v i : E N) a * (v i : E N) b) * ((v j : E N) a * (v j : E N) b))
      (Measure.pi fun _ : Fin n => unifSphere N) := fun a b =>
    pint (fun v : Fin n → sphere (0 : E N) 1 =>
      ((v i : E N) a * (v i : E N) b) * ((v j : E N) a * (v j : E N) b))
      (((pcoord_cont i a).mul (pcoord_cont i b)).mul ((pcoord_cont j a).mul (pcoord_cont j b)))
  simp_rw [hexp]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b]
  have hab : ∀ a b : Fin N, ∫ v, ((v i : E N) a * (v i : E N) b) * ((v j : E N) a * (v j : E N) b)
      ∂(Measure.pi fun _ : Fin n => unifSphere N) = (if a = b then 1 / (N : ℝ) else 0) ^ 2 := by
    intro a b
    rw [indep2 hij (fun x : sphere (0 : E N) 1 => (x : E N) a * (x : E N) b)
      (fun x : sphere (0 : E N) 1 => (x : E N) a * (x : E N) b), mom2, sq]
  simp_rw [integral_finsetSum _ fun b _ => hI _ b, hab]
  have hN : (N : ℝ) ≠ 0 := by simp [NeZero.ne N]
  simp only [ite_pow]
  simp
  field_simp


lemma ite_cont {N n : ℕ} (i j : Fin n) : Continuous fun v : Fin n → sphere (0 : E N) 1 =>
    if i = j then (0 : ℝ) else (∑ a, (v i : E N) a * (v j : E N) a) ^ 2 := by
  split_ifs
  · exact continuous_const
  · exact (continuous_finsetSum _ fun a _ => (pcoord_cont i a).mul (pcoord_cont j a)).pow 2

lemma second {N n : ℕ} [NeZero N] :
    ∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ^ 2 ∂(Measure.pi fun _ : Fin n => unifSphere N) =
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else 1) / N := by
  simp_rw [frob_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => pint _ (ite_cont i j)]
  simp_rw [integral_finsetSum _ fun j _ => pint _ (ite_cont _ j), term]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma X_cont {N n : ℕ} : Continuous fun v : Fin n → sphere (0 : E N) 1 =>
    frob ((colMatrix v)ᵀ * colMatrix v - 1) := by
  have h : (fun v : Fin n → sphere (0 : E N) 1 => frob ((colMatrix v)ᵀ * colMatrix v - 1)) =
      fun v => Real.sqrt (∑ i, ∑ j,
        (if i = j then (0 : ℝ) else ∑ a, (v i : E N) a * (v j : E N) a) ^ 2) := by
    funext v
    unfold frob
    simp_rw [entry]
  rw [h]
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)
  refine Continuous.pow ?_ 2
  split_ifs
  · exact continuous_const
  · exact continuous_finsetSum _ fun a _ => (pcoord_cont i a).mul (pcoord_cont j a)

lemma first_le {N n : ℕ} [NeZero N] :
    ∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ∂(Measure.pi fun _ : Fin n => unifSphere N) ≤
      Real.sqrt (∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ^ 2
        ∂(Measure.pi fun _ : Fin n => unifSphere N)) := by
  have hm : MemLp (fun v : Fin n → sphere (0 : E N) 1 => frob ((colMatrix v)ᵀ * colMatrix v - 1)) 2
      (Measure.pi fun _ : Fin n => unifSphere N) :=
    X_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv := ProbabilityTheory.variance_eq_sub hm
  have h0 := ProbabilityTheory.variance_nonneg
    (fun v : Fin n → sphere (0 : E N) 1 => frob ((colMatrix v)ᵀ * colMatrix v - 1))
    (Measure.pi fun _ : Fin n => unifSphere N)
  rw [hv] at h0
  simp only [Pi.pow_apply] at h0
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem sol : ∀ n : ℕ,
    Tendsto (fun N : ℕ => ∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ∂
        Measure.pi (fun _ : Fin n => unifSphere N)) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => ∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ^ 2 ∂
        Measure.pi (fun _ : Fin n => unifSphere N)) atTop (𝓝 0) := by
  intro n
  have h2 : Tendsto (fun N : ℕ => ∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ^ 2 ∂
      Measure.pi (fun _ : Fin n => unifSphere N)) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat
      (∑ i : Fin n, ∑ j : Fin n, if i = j then (0 : ℝ) else 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : NeZero N := ⟨by omega⟩
    exact second.symm
  refine ⟨?_, h2⟩
  have hs : Tendsto (fun N : ℕ => Real.sqrt (∫ v, frob ((colMatrix v)ᵀ * colMatrix v - 1) ^ 2 ∂
      Measure.pi (fun _ : Fin n => unifSphere N))) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
  · exact Eventually.of_forall fun N =>
      integral_nonneg fun v => frob_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : NeZero N := ⟨by omega⟩
    exact first_le

end MO260653

theorem OMA.solution : type_of% @OMA.S_mo_260653.main := MO260653.sol

