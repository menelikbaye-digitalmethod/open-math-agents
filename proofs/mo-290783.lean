import OMAStatements.S_mo_290783
import Mathlib

namespace OMA.Proof_mo_290783

/-- If a unit complex number `lam` satisfies `‖lam ^ k - 1‖ < 1` for all `k : ℕ`,
then `lam = 1`. -/
private lemma unit_pow_sub_one_lt_one {lam : ℂ} (hnorm : ‖lam‖ = 1)
    (hpow : ∀ k : ℕ, ‖lam ^ k - 1‖ < 1) : lam = 1 := by
  have hsq : ∀ w : ℂ, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := by
    intro w hw
    have h1 : ‖w‖ ^ 2 = Complex.normSq w := Complex.sq_norm w
    rw [hw, one_pow, Complex.normSq_apply] at h1
    nlinarith
  have hre_bounds : ∀ w : ℂ, ‖w‖ = 1 → ‖w - 1‖ < 1 → (1 / 2 : ℝ) < w.re ∧ w.re ≤ 1 := by
    intro w hw hlt
    have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := hsq w hw
    have hlt2 : ‖w - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg (w - 1)]
    have hns : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im]
      ring
    constructor <;> nlinarith
  have hsq_re : ∀ w : ℂ, ‖w‖ = 1 → (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
    intro w hw
    have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := hsq w hw
    rw [sq, Complex.mul_re]
    nlinarith
  let u : ℕ → ℝ := fun m => 1 - (lam ^ (2 ^ m)).re
  have hu_bounds : ∀ m : ℕ, 0 ≤ u m ∧ u m < 1 / 2 := by
    intro m
    have hnm : ‖lam ^ (2 ^ m)‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    have hb := hre_bounds (lam ^ (2 ^ m)) hnm (hpow (2 ^ m))
    dsimp only [u]
    constructor <;> linarith
  have hu_step : ∀ m : ℕ, 2 * u m ≤ u (m + 1) := by
    intro m
    have hnm : ‖lam ^ (2 ^ m)‖ = 1 := by rw [norm_pow, hnorm, one_pow]
    have hpow_eq : lam ^ (2 ^ (m + 1)) = (lam ^ (2 ^ m)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hre_eq : (lam ^ (2 ^ (m + 1))).re = 2 * (lam ^ (2 ^ m)).re ^ 2 - 1 := by
      rw [hpow_eq]
      exact hsq_re (lam ^ (2 ^ m)) hnm
    have hb := hu_bounds m
    dsimp only [u] at hb ⊢
    rw [hre_eq]
    nlinarith
  have hu_ind : ∀ m : ℕ, (2 : ℝ) ^ m * u 0 ≤ u m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        (2 : ℝ) ^ (m + 1) * u 0 = 2 * ((2 : ℝ) ^ m * u 0) := by rw [pow_succ']; ring
        _ ≤ 2 * u m := by linarith
        _ ≤ u (m + 1) := hu_step m
  have hu0 : u 0 = 0 := by
    by_contra hne
    have hpos : 0 < u 0 := lt_of_le_of_ne (hu_bounds 0).1 (Ne.symm hne)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * u 0))
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    have h1 : 1 / 2 < (2 : ℝ) ^ m * u 0 := by
      have h2 : 1 / (2 * u 0) < (2 : ℝ) ^ m := lt_of_lt_of_le hm hm_le
      have h3 : 1 / (2 * u 0) * (2 * u 0) < (2 : ℝ) ^ m * (2 * u 0) :=
        mul_lt_mul_of_pos_right h2 (by linarith)
      have h4 : 1 / (2 * u 0) * (2 * u 0) = 1 := by field_simp
      linarith
    have h2 : (2 : ℝ) ^ m * u 0 < 1 / 2 := lt_of_le_of_lt (hu_ind m) (hu_bounds m).2
    linarith
  have hre1 : lam.re = 1 := by
    dsimp only [u] at hu0
    simp at hu0
    linarith
  have him0 : lam.im = 0 := by
    have hw2 : lam.re ^ 2 + lam.im ^ 2 = 1 := hsq lam hnorm
    rw [hre1] at hw2
    nlinarith
  exact Complex.ext hre1 him0

/-- Auxiliary vector space wrapper for `ℂ^n` carrying a `G`-invariant inner product. -/
private def GVec (n : ℕ) (_G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Type :=
  Fin n → ℂ

private instance (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    AddCommGroup (GVec n G) :=
  inferInstanceAs (AddCommGroup (Fin n → ℂ))

private instance (n : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    Module ℂ (GVec n G) :=
  inferInstanceAs (Module ℂ (Fin n → ℂ))

/-- Every finite subgroup of `GL_n(ℂ)` embeds into the linear isometries of `EuclideanSpace ℂ (Fin n)`. -/
private lemma exists_unitary_embedding (n : ℕ)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) [Finite G] :
    ∃ φ : G →* (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      Function.Injective φ ∧
      ∀ g : G, ∀ x : EuclideanSpace ℂ (Fin n), ‖φ g x‖ = ‖x‖ := by
  have : Fintype G := Fintype.ofFinite G
  let e₀ : GVec n G ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
  let core : InnerProductSpace.Core ℂ (GVec n G) :=
    { inner := fun u v =>
        ∑ g : G, ∑ i : Fin n,
          starRingEnd ℂ ((g.1.1.mulVec (e₀ u)) i) * (g.1.1.mulVec (e₀ v)) i
      conj_inner_symm := by
        intro x y
        simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      re_inner_nonneg := by
        intro x
        simp only [RCLike.re_to_complex, Complex.re_sum]
        refine Finset.sum_nonneg fun g _ => Finset.sum_nonneg fun i _ => ?_
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
        have hsq : ((g.1.1.mulVec (e₀ x)) i).re * ((g.1.1.mulVec (e₀ x)) i).re -
            -((g.1.1.mulVec (e₀ x)) i).im * ((g.1.1.mulVec (e₀ x)) i).im =
            ((g.1.1.mulVec (e₀ x)) i).re ^ 2 + ((g.1.1.mulVec (e₀ x)) i).im ^ 2 := by ring
        rw [hsq]
        positivity
      definite := by
        intro x hx
        have hre : (∑ g : G, ∑ i : Fin n,
            (((g.1.1.mulVec (e₀ x)) i).re ^ 2 + ((g.1.1.mulVec (e₀ x)) i).im ^ 2)) = 0 := by
          have h1 := congr_arg Complex.re hx
          simp only [Complex.zero_re, Complex.re_sum] at h1
          convert h1 using 2 with g _
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        have hg1 : (∑ i : Fin n,
            ((((1 : G).1.1.mulVec (e₀ x)) i).re ^ 2 +
              (((1 : G).1.1.mulVec (e₀ x)) i).im ^ 2)) = 0 := by
          have hall := (Finset.sum_eq_zero_iff_of_nonneg fun g (_ : g ∈ Finset.univ) =>
            Finset.sum_nonneg fun i _ => by positivity).mp hre
          exact hall 1 (Finset.mem_univ 1)
        have hi0 : ∀ i : Fin n,
            (((1 : G).1.1.mulVec (e₀ x)) i).re ^ 2 +
              (((1 : G).1.1.mulVec (e₀ x)) i).im ^ 2 = 0 := by
          intro i
          exact (Finset.sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ Finset.univ) =>
            by positivity).mp hg1 i (Finset.mem_univ i)
        apply e₀.injective
        funext i
        have hxi := hi0 i
        have h1x : ((1 : G).1.1.mulVec (e₀ x)) i = e₀ x i := by
          change ((1 : Matrix (Fin n) (Fin n) ℂ).mulVec (e₀ x)) i = e₀ x i
          rw [Matrix.one_mulVec]
        rw [h1x] at hxi
        have hre0 : (e₀ x i).re = 0 := by nlinarith
        have him0 : (e₀ x i).im = 0 := by nlinarith
        exact Complex.ext (by simp [hre0]) (by simp [him0])
      add_left := by
        intro x y z
        simp only [map_add, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      smul_left := by
        intro x y r
        simp only [map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
          Finset.mul_sum] }
  let : NormedAddCommGroup (GVec n G) := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ (GVec n G) := InnerProductSpace.ofCore core.toCore
  have : FiniteDimensional ℂ (GVec n G) := e₀.symm.finiteDimensional
  have hfin : Module.finrank ℂ (GVec n G) = n := by
    rw [e₀.finrank_eq, Module.finrank_fin_fun]
  let b : OrthonormalBasis (Fin n) ℂ (GVec n G) :=
    (stdOrthonormalBasis ℂ (GVec n G)).reindex (finCongr hfin)
  let e : GVec n G ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := b.repr
  have hact_inner : ∀ (g : G) (u v : GVec n G),
      core.inner (e₀.symm (g.1.1.mulVec (e₀ u))) (e₀.symm (g.1.1.mulVec (e₀ v))) =
        core.inner u v := by
    intro g u v
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : ((Equiv.mulRight g) h).1.1 = h.1.1 * g.1.1 := rfl
    simp only [LinearEquiv.apply_symm_apply]
    rw [hmul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  let actLI : G → (GVec n G →ₗᵢ[ℂ] GVec n G) := fun g =>
    { toLinearMap := e₀.symm.toLinearMap.comp ((Matrix.mulVecLin g.1.1).comp e₀.toLinearMap)
      norm_map' := fun x => by
        change Real.sqrt (RCLike.re (core.inner (e₀.symm (g.1.1.mulVec (e₀ x)))
            (e₀.symm (g.1.1.mulVec (e₀ x))))) =
          Real.sqrt (RCLike.re (core.inner x x))
        rw [hact_inner] }
  let φ_fun : G → (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := fun g =>
    (e.toLinearIsometry.comp ((actLI g).comp e.symm.toLinearIsometry)).toContinuousLinearMap
  have hφ_apply : ∀ (g : G) (x : EuclideanSpace ℂ (Fin n)),
      φ_fun g x = e (e₀.symm (g.1.1.mulVec (e₀ (e.symm x)))) := fun _ _ => rfl
  let φ : G →* (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := φ_fun
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        rw [hφ_apply]
        change e (e₀.symm (((1 : Matrix (Fin n) (Fin n) ℂ).mulVec (e₀ (e.symm x))))) = x
        rw [Matrix.one_mulVec, LinearEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      map_mul' := fun g h => by
        apply ContinuousLinearMap.ext
        intro x
        change φ_fun (g * h) x = φ_fun g (φ_fun h x)
        simp only [hφ_apply, LinearIsometryEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
        have hmul : (g * h).1.1 = g.1.1 * h.1.1 := rfl
        rw [hmul, Matrix.mulVec_mulVec] }
  refine ⟨φ, ?_, ?_⟩
  · intro g h hgh
    have hmat : g.1.1 = h.1.1 := by
      ext i j
      have hvec : g.1.1.mulVec (Pi.single j (1 : ℂ)) = h.1.1.mulVec (Pi.single j (1 : ℂ)) := by
        have h1 := congr_arg
          (fun T => e₀ (e.symm (T (e (e₀.symm (Pi.single j (1 : ℂ))))))) hgh
        change e₀ (e.symm (φ_fun g (e (e₀.symm (Pi.single j (1 : ℂ)))))) =
          e₀ (e.symm (φ_fun h (e (e₀.symm (Pi.single j (1 : ℂ)))))) at h1
        simp only [hφ_apply, LinearIsometryEquiv.symm_apply_apply,
          LinearEquiv.apply_symm_apply] at h1
        exact h1
      have h2 := congr_fun hvec i
      simpa [Matrix.mulVec_single] using h2
    exact Subtype.ext (Units.ext hmat)
  · intro g x
    exact (e.toLinearIsometry.comp ((actLI g).comp e.symm.toLinearIsometry)).norm_map x

private lemma opNorm_mul_isometry_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U T : E →L[ℂ] E} (hU : ∀ x, ‖U x‖ = ‖x‖) : ‖U * T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
    change ‖U (T x)‖ ≤ ‖T‖ * ‖x‖
    rw [hU]
    exact T.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (U * T)) fun x => ?_
    have h1 : ‖T x‖ = ‖(U * T) x‖ := by
      change ‖T x‖ = ‖U (T x)‖
      exact (hU (T x)).symm
    rw [h1]
    exact (U * T).le_opNorm x

private lemma opNorm_mul_isometry_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V T : E →L[ℂ] E} (hU : ∀ x, ‖U x‖ = ‖x‖) (hV : ∀ x, ‖V x‖ = ‖x‖)
    (hUV : U * V = 1) : ‖T * U‖ = ‖T‖ := by
  have hle : ∀ (A B : E →L[ℂ] E), (∀ x, ‖B x‖ = ‖x‖) → ‖A * B‖ ≤ ‖A‖ := by
    intro A B hB
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
    change ‖A (B x)‖ ≤ ‖A‖ * ‖x‖
    calc
      ‖A (B x)‖ ≤ ‖A‖ * ‖B x‖ := A.le_opNorm (B x)
      _ = ‖A‖ * ‖x‖ := by rw [hB]
  refine le_antisymm (hle T U hU) ?_
  calc
    ‖T‖ = ‖T * 1‖ := by rw [mul_one]
    _ = ‖T * (U * V)‖ := by rw [hUV]
    _ = ‖(T * U) * V‖ := by rw [mul_assoc]
    _ ≤ ‖T * U‖ := hle (T * U) V hV

/-- Bieberbach commutator lemma: elements of a finite unitary group within operator distance `< 1/2`
of the identity pairwise commute. -/
private lemma near_one_commute {n : ℕ} {G : Type*} [Group G] [Finite G]
    (φ : G →* (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (hφ_inj : Function.Injective φ)
    (hφ_iso : ∀ g : G, ∀ x : EuclideanSpace ℂ (Fin n), ‖φ g x‖ = ‖x‖) :
    ∀ x y : G, ‖φ x - 1‖ < (1 / 2 : ℝ) → ‖φ y - 1‖ < (1 / 2 : ℝ) → x * y = y * x := by
  classical
  have : Fintype G := Fintype.ofFinite G
  by_contra hnot
  push Not at hnot
  let G₀ : Set G := {g : G | ‖φ g - 1‖ < (1 / 2 : ℝ)}
  let bad : Finset (G × G) :=
    Finset.univ.filter fun p => p.1 ∈ G₀ ∧ p.2 ∈ G₀ ∧ p.1 * p.2 ≠ p.2 * p.1
  have hbad : bad.Nonempty := by
    obtain ⟨x, y, hx, hy, hxy⟩ := hnot
    exact ⟨⟨x, y⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy, hxy⟩⟩
  obtain ⟨⟨x, y⟩, hxy_mem, hmin⟩ :=
    Finset.exists_min_image bad (fun p => ‖φ p.1 - 1‖ + ‖φ p.2 - 1‖) hbad
  rcases (Finset.mem_filter.mp hxy_mem).2 with ⟨hxG₀, hyG₀, hxy_ne⟩
  have hX_lt : ‖φ x - 1‖ < 1 / 2 := hxG₀
  have hY_lt : ‖φ y - 1‖ < 1 / 2 := hyG₀
  have hx_ne : x ≠ 1 := by
    intro h; subst h; exact hxy_ne (by simp)
  have hy_ne : y ≠ 1 := by
    intro h; subst h; exact hxy_ne (by simp)
  have hX_pos : 0 < ‖φ x - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    exact hx_ne (hφ_inj (h.trans (map_one φ).symm))
  have hY_pos : 0 < ‖φ y - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h
    exact hy_ne (hφ_inj (h.trans (map_one φ).symm))
  let z : G := x * y * x⁻¹ * y⁻¹
  have hz_ne : z ≠ 1 := by
    intro hz
    apply hxy_ne
    have h1 : z * y * x = x * y := by
      dsimp only [z]
      group
    rw [hz, one_mul] at h1
    exact h1.symm
  have hzyx : z * y * x = x * y := by
    dsimp only [z]
    group
  have hZ_id : (φ z - 1) * φ y * φ x = (φ x - 1) * (φ y - 1) - (φ y - 1) * (φ x - 1) := by
    have h1 : φ z * φ y * φ x = φ x * φ y := by
      rw [← map_mul, ← map_mul, hzyx, map_mul]
    calc
      (φ z - 1) * φ y * φ x = φ z * φ y * φ x - φ y * φ x := by
        simp only [sub_mul, one_mul]
      _ = φ x * φ y - φ y * φ x := by rw [h1]
      _ = (φ x - 1) * (φ y - 1) - (φ y - 1) * (φ x - 1) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one]
        abel
  have hZ_norm : ‖φ z - 1‖ ≤ 2 * ‖φ x - 1‖ * ‖φ y - 1‖ := by
    have hmul_x : ‖(φ z - 1) * φ y * φ x‖ = ‖(φ z - 1) * φ y‖ :=
      opNorm_mul_isometry_right (hφ_iso x) (hφ_iso x⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
    have hmul_y : ‖(φ z - 1) * φ y‖ = ‖φ z - 1‖ :=
      opNorm_mul_isometry_right (hφ_iso y) (hφ_iso y⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
    calc
      ‖φ z - 1‖ = ‖(φ z - 1) * φ y * φ x‖ := by rw [hmul_x, hmul_y]
      _ = ‖(φ x - 1) * (φ y - 1) - (φ y - 1) * (φ x - 1)‖ := by rw [hZ_id]
      _ ≤ ‖(φ x - 1) * (φ y - 1)‖ + ‖(φ y - 1) * (φ x - 1)‖ := norm_sub_le _ _
      _ ≤ ‖φ x - 1‖ * ‖φ y - 1‖ + ‖φ y - 1‖ * ‖φ x - 1‖ := by
        gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
      _ = 2 * ‖φ x - 1‖ * ‖φ y - 1‖ := by ring
  have hZ_lt_X : ‖φ z - 1‖ < ‖φ x - 1‖ := by nlinarith
  have hZ_lt_Y : ‖φ z - 1‖ < ‖φ y - 1‖ := by nlinarith
  have hzG₀ : z ∈ G₀ := lt_trans hZ_lt_X hX_lt
  have hzy_comm : z * y = y * z := by
    by_contra hne
    have hmem : (z, y) ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzG₀, hyG₀, hne⟩
    have hle := hmin (z, y) hmem
    linarith
  have hxz_comm : x * z = z * x := by
    by_contra hne
    have hmem : (x, z) ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxG₀, hzG₀, hne⟩
    have hle := hmin (x, z) hmem
    linarith
  let E := EuclideanSpace ℂ (Fin n)
  let X : E →L[ℂ] E := φ x
  let Y : E →L[ℂ] E := φ y
  let Z : E →L[ℂ] E := φ z
  have hZ_ne : Z ≠ 1 := by
    intro h
    exact hz_ne (hφ_inj (h.trans (map_one φ).symm))
  -- Step 1: Z has an eigenvalue lam ≠ 1
  let W : Submodule ℂ E := LinearMap.ker (Z.toLinearMap - LinearMap.id)
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    apply hZ_ne
    apply ContinuousLinearMap.ext
    intro u
    have hu : u ∈ W := htop ▸ Submodule.mem_top
    have h0 : Z u - u = 0 := LinearMap.mem_ker.mp hu
    exact sub_eq_zero.mp h0
  have hW_orth_ne_bot : Wᗮ ≠ ⊥ := by
    rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
  let Z_li : E →ₗᵢ[ℂ] E := ⟨Z.toLinearMap, hφ_iso z⟩
  have hZ_pres_orth : ∀ v ∈ Wᗮ, Z.toLinearMap v ∈ Wᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro w hw
    have hZw : Z w = w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
    have hinner : @inner ℂ E _ (Z w) (Z v) = @inner ℂ E _ w v := Z_li.inner_map_map w v
    rw [hZw] at hinner
    change @inner ℂ E _ w (Z v) = 0
    rw [hinner, hv w hw]
  let Z_res : Module.End ℂ Wᗮ := Z.toLinearMap.restrict hZ_pres_orth
  have : Nontrivial Wᗮ := Submodule.nontrivial_iff_ne_bot.mpr hW_orth_ne_bot
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue Z_res
  obtain ⟨v₀, hv₀⟩ := hlam.exists_hasEigenvector
  have hv₀_ne : (v₀ : E) ≠ 0 := by
    intro h
    exact hv₀.2 (Subtype.ext h)
  have hZv₀ : Z (v₀ : E) = lam • (v₀ : E) :=
    congr_arg Subtype.val hv₀.apply_eq_smul
  have hlam_ne : lam ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hZv₀
    have hv₀W : (v₀ : E) ∈ W := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hZv₀)
    have h0 : @inner ℂ E _ (v₀ : E) (v₀ : E) = 0 :=
      (Submodule.mem_orthogonal W (v₀ : E)).mp v₀.2 (v₀ : E) hv₀W
    exact hv₀_ne (inner_self_eq_zero.mp h0)
  have hlam_norm : ‖lam‖ = 1 := by
    have h1 : ‖Z (v₀ : E)‖ = ‖(v₀ : E)‖ := hφ_iso z (v₀ : E)
    rw [hZv₀, norm_smul] at h1
    have hpos : 0 < ‖(v₀ : E)‖ := norm_pos_iff.mpr hv₀_ne
    nlinarith
  -- Step 2: X and Y preserve the lam-eigenspace V_lam of Z
  let Vlam : Submodule ℂ E := LinearMap.ker (Z.toLinearMap - lam • LinearMap.id)
  have hv₀_mem : (v₀ : E) ∈ Vlam := LinearMap.mem_ker.mpr (sub_eq_zero.mpr hZv₀)
  have hVlam_ne_bot : Vlam ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hv₀_mem
    exact hv₀_ne hv₀_mem
  have hXZ : X * Z = Z * X := by rw [← map_mul, ← map_mul, hxz_comm]
  have hYZ : Y * Z = Z * Y := by rw [← map_mul, ← map_mul, hzy_comm]
  have hX_pres : ∀ w ∈ Vlam, X.toLinearMap w ∈ Vlam := by
    intro w hw
    have hZw : Z w = lam • w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
    refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
    change Z (X w) = lam • X w
    have hcomm : Z (X w) = X (Z w) := by
      change (Z * X) w = (X * Z) w
      rw [hXZ]
    rw [hcomm, hZw, map_smul]
  have hY_pres : ∀ w ∈ Vlam, Y.toLinearMap w ∈ Vlam := by
    intro w hw
    have hZw : Z w = lam • w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
    refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr ?_)
    change Z (Y w) = lam • Y w
    have hcomm : Z (Y w) = Y (Z w) := by
      change (Z * Y) w = (Y * Z) w
      rw [hYZ]
    rw [hcomm, hZw, map_smul]
  let X_res : Module.End ℂ Vlam := X.toLinearMap.restrict hX_pres
  have : Nontrivial Vlam := Submodule.nontrivial_iff_ne_bot.mpr hVlam_ne_bot
  obtain ⟨mu, hmu⟩ := Module.End.exists_eigenvalue X_res
  obtain ⟨v, hv⟩ := hmu.exists_hasEigenvector
  have hv_ne : (v : E) ≠ 0 := by
    intro h
    exact hv.2 (Subtype.ext h)
  have hXv : X (v : E) = mu • (v : E) := congr_arg Subtype.val hv.apply_eq_smul
  have hmu_norm : ‖mu‖ = 1 := by
    have h1 : ‖X (v : E)‖ = ‖(v : E)‖ := hφ_iso x (v : E)
    rw [hXv, norm_smul] at h1
    have hpos : 0 < ‖(v : E)‖ := norm_pos_iff.mpr hv_ne
    nlinarith
  have hXY_Vlam : ∀ w ∈ Vlam, X (Y w) = lam • Y (X w) := by
    intro w hw
    have hYXw : Y (X w) ∈ Vlam := hY_pres (X w) (hX_pres w hw)
    have hZYXw : Z (Y (X w)) = lam • Y (X w) := sub_eq_zero.mp (LinearMap.mem_ker.mp hYXw)
    have h1 : X (Y w) = Z (Y (X w)) := by
      change (X * Y) w = (Z * Y * X) w
      have h2 : φ x * φ y = φ z * φ y * φ x := by
        rw [← map_mul, ← map_mul, ← map_mul, hzyx]
      rw [h2]
    rw [h1, hZYXw]
  have heig_pow : ∀ k : ℕ,
      (Y ^ k) (v : E) ∈ Vlam ∧ (Y ^ k) (v : E) ≠ 0 ∧
        X ((Y ^ k) (v : E)) = (lam ^ k * mu) • ((Y ^ k) (v : E)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨v.2, hv_ne, ?_⟩
      simpa using hXv
    | succ k ih =>
      rcases ih with ⟨hw_mem, hw_ne, hXw⟩
      have hstep : (Y ^ (k + 1)) (v : E) = Y ((Y ^ k) (v : E)) := by
        rw [pow_succ']
        rfl
      rw [hstep]
      refine ⟨hY_pres _ hw_mem, ?_, ?_⟩
      · intro h0
        have hn : ‖(Y ^ k) (v : E)‖ = 0 := by
          rw [← hφ_iso y ((Y ^ k) (v : E)), h0, norm_zero]
        exact hw_ne (norm_eq_zero.mp hn)
      · rw [hXY_Vlam _ hw_mem, hXw, map_smul, smul_smul, pow_succ', mul_assoc]
  have heig_dist : ∀ k : ℕ, ‖lam ^ k * mu - 1‖ < 1 / 2 := by
    intro k
    rcases heig_pow k with ⟨_, hwk_ne, hXwk⟩
    have hpos : 0 < ‖(Y ^ k) (v : E)‖ := norm_pos_iff.mpr hwk_ne
    have h1 : ‖(lam ^ k * mu - 1) • ((Y ^ k) (v : E))‖ ≤ ‖X - 1‖ * ‖(Y ^ k) (v : E)‖ := by
      have heq : (X - 1) ((Y ^ k) (v : E)) = (lam ^ k * mu - 1) • ((Y ^ k) (v : E)) := by
        change X ((Y ^ k) (v : E)) - (Y ^ k) (v : E) = _
        rw [hXwk, sub_smul, one_smul]
      rw [← heq]
      exact (X - 1).le_opNorm _
    rw [norm_smul] at h1
    have h2 : ‖lam ^ k * mu - 1‖ * ‖(Y ^ k) (v : E)‖ < (1 / 2) * ‖(Y ^ k) (v : E)‖ :=
      lt_of_le_of_lt h1 (mul_lt_mul_of_pos_right hX_lt hpos)
    exact lt_of_mul_lt_mul_right h2 hpos.le
  have hmu_dist : ‖mu - 1‖ < 1 / 2 := by
    simpa using heig_dist 0
  have hlam_pow_lt : ∀ k : ℕ, ‖lam ^ k - 1‖ < 1 := by
    intro k
    have h1 : ‖lam ^ k - 1‖ = ‖(lam ^ k * mu - 1) - (mu - 1)‖ := by
      calc
        ‖lam ^ k - 1‖ = ‖lam ^ k - 1‖ * ‖mu‖ := by rw [hmu_norm, mul_one]
        _ = ‖(lam ^ k - 1) * mu‖ := (norm_mul _ _).symm
        _ = ‖(lam ^ k * mu - 1) - (mu - 1)‖ := by ring_nf
    rw [h1]
    calc
      ‖(lam ^ k * mu - 1) - (mu - 1)‖ ≤ ‖lam ^ k * mu - 1‖ + ‖mu - 1‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (heig_dist k) hmu_dist
      _ = 1 := by norm_num
  exact hlam_ne (unit_pow_sub_one_lt_one hlam_norm hlam_pow_lt)

/-- If all elements of a generating set `S` pairwise commute, then `Subgroup.closure S` is abelian. -/
private lemma closure_commute {G : Type*} [Group G] {S : Set G}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∀ a ∈ Subgroup.closure S, ∀ b ∈ Subgroup.closure S, a * b = b * a := by
  have hgen : ∀ s ∈ S, ∀ a ∈ Subgroup.closure S, s * a = a * s := by
    intro s hs a ha
    refine Subgroup.closure_induction
      (p := fun a _ => s * a = a * s)
      (fun x hx => hS s hs x hx)
      (by simp)
      (fun x y _ _ hx hy => by calc
        s * (x * y) = (s * x) * y := (mul_assoc _ _ _).symm
        _ = (x * s) * y := by rw [hx]
        _ = x * (s * y) := mul_assoc _ _ _
        _ = x * (y * s) := by rw [hy]
        _ = (x * y) * s := (mul_assoc _ _ _).symm)
      (fun x _ hx => by
        calc
          s * x⁻¹ = x⁻¹ * (x * s) * x⁻¹ := by group
          _ = x⁻¹ * (s * x) * x⁻¹ := by rw [hx]
          _ = x⁻¹ * s := by group)
      ha
  intro a ha b hb
  refine Subgroup.closure_induction
    (p := fun b _ => a * b = b * a)
    (fun s hs => (hgen s hs a ha).symm)
    (by simp)
    (fun x y _ _ hx hy => by calc
      a * (x * y) = (a * x) * y := (mul_assoc _ _ _).symm
      _ = (x * a) * y := by rw [hx]
      _ = x * (a * y) := mul_assoc _ _ _
      _ = x * (y * a) := by rw [hy]
      _ = (x * y) * a := (mul_assoc _ _ _).symm)
    (fun x _ hx => by
      calc
        a * x⁻¹ = x⁻¹ * (x * a) * x⁻¹ := by group
        _ = x⁻¹ * (a * x) * x⁻¹ := by rw [hx]
        _ = x⁻¹ * a := by group)
    hb

/-- The linear isometries of `EuclideanSpace ℂ (Fin n)` are covered by finitely many `1/4`-balls. -/
private lemma exists_isometry_cover (n : ℕ) :
    ∃ S : Finset (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)),
      ∀ T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
        (∀ x, ‖T x‖ = ‖x‖) → ∃ c ∈ S, dist T c < (1 / 4 : ℝ) := by
  let E := EuclideanSpace ℂ (Fin n)
  let U : Set (E →L[ℂ] E) := {T | ∀ x : E, ‖T x‖ = ‖x‖}
  have hU_closed : IsClosed U := by
    have hEq : U = ⋂ x : E, {T : E →L[ℂ] E | ‖T x‖ = ‖x‖} := by
      ext T
      simp [U]
    rw [hEq]
    refine isClosed_iInter fun x => ?_
    exact isClosed_eq ((ContinuousLinearMap.apply ℂ E x).continuous.norm) continuous_const
  have hU_sub : U ⊆ Metric.closedBall (0 : E →L[ℂ] E) 1 := by
    intro T hT
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x => ?_
    rw [one_mul, hT x]
  have hU_compact : IsCompact U :=
    (isCompact_closedBall (0 : E →L[ℂ] E) 1).of_isClosed_subset hU_closed hU_sub
  obtain ⟨S, hS⟩ := hU_compact.elim_finite_subcover
    (fun c : E →L[ℂ] E => Metric.ball c (1 / 4 : ℝ))
    (fun _ => Metric.isOpen_ball)
    (fun T _ => Set.mem_iUnion.mpr ⟨T, Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨S, fun T hT => ?_⟩
  have hmem := hS hT
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
  obtain ⟨c, hc, hdist⟩ := hmem
  exact ⟨c, hc, hdist⟩

/-- Uniform order bound (Jordan-type bound for finite nonabelian simple subgroups of `GL_n(ℂ)`). -/
private lemma exists_order_bound (n : ℕ) :
    ∃ B : ℕ, ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ),
      Finite G → IsSimpleGroup G → (¬ ∀ x y : G, x * y = y * x) →
        Nat.card G ≤ B := by
  classical
  obtain ⟨S, hS⟩ := exists_isometry_cover n
  refine ⟨Nat.factorial S.card, fun G hfin hsimp hnonab => ?_⟩
  have : Finite G := hfin
  have : IsSimpleGroup G := hsimp
  obtain ⟨φ, hφ_inj, hφ_iso⟩ := exists_unitary_embedding n G
  let G₀ : Set G := {g : G | ‖φ g - 1‖ < (1 / 2 : ℝ)}
  let A : Subgroup G := Subgroup.closure G₀
  have hA_comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a :=
    closure_commute (fun x hx y hy => near_one_commute φ hφ_inj hφ_iso x y hx hy)
  have hA_ne_top : A ≠ ⊤ := by
    intro htop
    apply hnonab
    intro x y
    exact hA_comm x (htop ▸ Subgroup.mem_top x) y (htop ▸ Subgroup.mem_top y)
  -- Bound the index [G : A] ≤ S.card
  have hidx : Nat.card (G ⧸ A) ≤ S.card := by
    have hchoose : ∀ q : G ⧸ A, ∃ c ∈ S, dist (φ q.out) c < (1 / 4 : ℝ) :=
      fun q => hS (φ q.out) (hφ_iso q.out)
    let f : G ⧸ A → S := fun q => ⟨Classical.choose (hchoose q), (Classical.choose_spec (hchoose q)).1⟩
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      have hc : Classical.choose (hchoose q₁) = Classical.choose (hchoose q₂) :=
        congr_arg Subtype.val hq
      have h1 : dist (φ q₁.out) (Classical.choose (hchoose q₁)) < 1 / 4 :=
        (Classical.choose_spec (hchoose q₁)).2
      have h2 : dist (φ q₂.out) (Classical.choose (hchoose q₂)) < 1 / 4 :=
        (Classical.choose_spec (hchoose q₂)).2
      rw [← hc] at h2
      have hdist : ‖φ q₂.out - φ q₁.out‖ < 1 / 2 := by
        have htri : dist (φ q₂.out) (φ q₁.out) ≤
            dist (φ q₂.out) (Classical.choose (hchoose q₁)) +
              dist (Classical.choose (hchoose q₁)) (φ q₁.out) := dist_triangle _ _ _
        rw [dist_comm (Classical.choose (hchoose q₁)) (φ q₁.out)] at htri
        rw [← dist_eq_norm]
        linarith
      have hnear : ‖φ (q₁.out⁻¹ * q₂.out) - 1‖ < 1 / 2 := by
        have hEq : φ (q₁.out⁻¹ * q₂.out) - 1 = φ q₁.out⁻¹ * (φ q₂.out - φ q₁.out) := by
          rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
        rw [hEq, opNorm_mul_isometry_left (hφ_iso q₁.out⁻¹)]
        exact hdist
      have hmemA : q₁.out⁻¹ * q₂.out ∈ A := Subgroup.subset_closure hnear
      have hquot : (q₁.out : G ⧸ A) = (q₂.out : G ⧸ A) :=
        QuotientGroup.eq.mpr hmemA
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact hquot
    have : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hcard
  -- Left action of G on G ⧸ A is injective because G is simple and A ≠ ⊤
  let ψ : G →* Equiv.Perm (G ⧸ A) := MulAction.toPermHom G (G ⧸ A)
  have hker_le : ψ.ker ≤ A := by
    intro g hg
    have hact : (ψ g) ((1 : G) : G ⧸ A) = ((1 : G) : G ⧸ A) := by
      rw [MonoidHom.mem_ker.mp hg]
      rfl
    have hcoe : (g : G ⧸ A) = ((1 : G) : G ⧸ A) := by
      simpa [ψ, MulAction.toPermHom_apply] using hact
    have hmem : g⁻¹ * 1 ∈ A := QuotientGroup.eq.mp hcoe
    simpa using A.inv_mem hmem
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro htop
    apply hA_ne_top
    exact top_le_iff.mp (htop ▸ hker_le)
  have hker_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker).resolve_right hker_ne_top
  have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
  have hle_perm : Nat.card G ≤ Nat.factorial (Nat.card (G ⧸ A)) := by
    have h1 := Fintype.card_le_of_injective ψ hψ_inj
    simpa only [Nat.card_eq_fintype_card, Fintype.card_perm] using h1
  exact le_trans hle_perm (Nat.factorial_le hidx)

end OMA.Proof_mo_290783

theorem OMA.solution : type_of% @OMA.S_mo_290783.main := by
  classical
  intro n _hn
  obtain ⟨B, hB⟩ := OMA.Proof_mo_290783.exists_order_bound n
  let T : Type := Σ k : Fin (B + 1), (Fin k.1 → Fin k.1 → Fin k.1)
  have : Finite T := inferInstance
  let IsModel : T → Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ) → Prop :=
    fun t G => ∃ e : G ≃ Fin t.1.1, ∀ x y : G, e (x * y) = t.2 (e x) (e y)
  let H₀ : T → Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
    fun t => if h : ∃ G, IsModel t G then Classical.choose h else ⊥
  obtain ⟨N, ⟨eT⟩⟩ := Finite.exists_equiv_fin T
  refine ⟨N, fun i => H₀ (eT.symm i), fun G hfin hsimp hnonab => ?_⟩
  have hcard : Nat.card G ≤ B := hB G hfin hsimp hnonab
  let k : Fin (B + 1) := ⟨Nat.card G, Nat.lt_succ_of_le hcard⟩
  let eG : G ≃ Fin k.1 := Finite.equivFinOfCardEq (rfl : Nat.card G = k.1)
  let t : T := ⟨k, fun a b => eG (eG.symm a * eG.symm b)⟩
  have htG : IsModel t G := ⟨eG, fun x y => by simp [t]⟩
  have hex : ∃ G', IsModel t G' := ⟨G, htG⟩
  have htH : IsModel t (H₀ t) := by
    dsimp only [H₀]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  obtain ⟨e₁, h₁⟩ := htG
  obtain ⟨e₂, h₂⟩ := htH
  have hiso : G ≃* H₀ t :=
    { toEquiv := e₁.trans e₂.symm
      map_mul' := fun x y => by
        change e₂.symm (e₁ (x * y)) = e₂.symm (e₁ x) * e₂.symm (e₁ y)
        apply e₂.injective
        rw [Equiv.apply_symm_apply, h₁ x y, h₂ (e₂.symm (e₁ x)) (e₂.symm (e₁ y)),
          Equiv.apply_symm_apply, Equiv.apply_symm_apply] }
  have hsub : H₀ (eT.symm (eT t)) = H₀ t := congr_arg H₀ (eT.symm_apply_apply t)
  exact ⟨eT t, ⟨hiso.trans (MulEquiv.subgroupCongr hsub.symm)⟩⟩
