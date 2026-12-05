import OMAStatements.S_mo_394693

/-!
Proof that `A = ∑ k, a k • h_k h_kᴴ = H * D * Hᴴ` (`D = diag a`) almost surely has rank `K` and
`K` distinct nonzero real eigenvalues.

* `charpoly (H * (D * Hᴴ)) = X ^ (M - K) * charpoly (D * Hᴴ * H)`, so everything reduces to the
  `K × K` matrix `B = D * Hᴴ * H`.
* `Φ B = det B * Res(charpoly B, (charpoly B)')` is nonzero iff `B` is invertible with separable
  characteristic polynomial. `Φ (D * Hᴴ * H)` is a polynomial in the entries of `H` and their
  conjugates, hence continuous and polynomial along every real line.
* It is nonzero at the witness `H0` with columns `√((k + 1) / |a k|) • e_k`, where
  `B = diag (sign (a k) * (k + 1))`.
* A continuous function that is polynomial along real lines through a point where it does not
  vanish has a Lebesgue-null zero set (`null_zero`: Tonelli on `(t, x) ↦ f (x0 + t • x)` plus the
  scaling of Haar measure), so `Φ ≠ 0` almost surely.
* Where `Φ ≠ 0`, the spectral theorem for the Hermitian matrix `A` turns the `K` simple nonzero
  roots of `charpoly B` into `K` distinct nonzero real eigenvalues and gives `rank A = K`.
-/

open MeasureTheory Polynomial Matrix

namespace OMA.P394693

/-- The zero set of a continuous function which is a polynomial along every real line through
a point `x0` with `f x0 ≠ 0` is null for Haar measure. -/
lemma null_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℂ)
    (hf : Continuous f) (x0 : E) (h0 : f x0 ≠ 0)
    (hp : ∀ v : E, ∃ p : ℂ[X], ∀ t : ℝ, f (x0 + t • v) = p.eval (t : ℂ)) :
    μ {x | f x = 0} = 0 := by
  rw [← measure_preimage_add μ x0 {x | f x = 0}]
  let S : Set (ℝ × E) := {q | f (x0 + q.1 • q.2) = 0}
  have hS : MeasurableSet S := (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have h1 : (μ.prod (volume : Measure ℝ)) (Prod.swap ⁻¹' S) = 0 := by
    rw [Measure.measure_prod_null (measurable_swap hS)]
    refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨p, hp⟩ := hp x
    have hp0 : p ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hp 0)
    have hfin : {t : ℝ | f (x0 + t • x) = 0}.Finite :=
      ((finite_setOfPred_isRoot hp0).preimage Complex.ofReal_injective.injOn).subset fun t ht => by
        show p.eval (t : ℂ) = 0
        rw [← hp t]; exact ht
    exact hfin.measure_zero _
  have h2 : ((volume : Measure ℝ).prod μ) S = 0 := by
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap hS]; exact h1
  obtain ⟨t, ht, ht0⟩ := ((Measure.measure_ae_null_of_prod_null h2).and
    (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : ℝ)))).exists
  have h4 : μ ((t • ·) ⁻¹' ((x0 + ·) ⁻¹' {x | f x = 0})) = 0 := ht
  rw [Measure.addHaar_preimage_smul μ (by simpa using ht0)] at h4
  rcases mul_eq_zero.mp h4 with h | h
  · have : 0 < |(t ^ Module.finrank ℝ E)⁻¹| :=
      abs_pos.mpr (inv_ne_zero (pow_ne_zero _ (by simpa using ht0)))
    exact absurd (ENNReal.ofReal_eq_zero.mp h) (not_le.mpr this)
  · exact h

/-- Determinant times the resultant of the characteristic polynomial with its derivative. -/
noncomputable def Φ {R : Type*} [CommRing R] {K : ℕ} (B : Matrix (Fin K) (Fin K) R) : R :=
  B.det * resultant B.charpoly (derivative B.charpoly) K (K - 1)

/-- `Φ` commutes with ring homomorphisms. -/
lemma Φ_map {R S : Type*} [CommRing R] [CommRing S] {K : ℕ} (φ : R →+* S)
    (B : Matrix (Fin K) (Fin K) R) : Φ (B.map φ) = φ (Φ B) := by
  rw [Φ, Φ, Matrix.charpoly_map, derivative_map, resultant_map_map, map_mul, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- Over `ℂ`, `Φ B ≠ 0` iff `B` is invertible and has a separable characteristic polynomial. -/
lemma Φ_ne_zero_iff {K : ℕ} (B : Matrix (Fin K) (Fin K) ℂ) :
    Φ B ≠ 0 ↔ B.det ≠ 0 ∧ B.charpoly.Separable := by
  have h1 : B.charpoly.natDegree = K := by simp
  have h2 : (derivative B.charpoly).natDegree = K - 1 := by
    rw [natDegree_derivative, h1]
  have h3 := resultant_eq_zero_iff (f := B.charpoly) (g := derivative B.charpoly)
  rw [h1, h2] at h3
  rw [Φ, mul_ne_zero_iff, Ne, Ne, h3]
  simp [Polynomial.Separable, (charpoly_monic B).ne_zero]

/-- Evaluating a multivariate polynomial along a line gives a univariate polynomial. -/
lemma eval_line {σ : Type*} (P : MvPolynomial σ ℂ) (u v : σ → ℂ) (t : ℂ) :
    (MvPolynomial.aeval (fun s => C (u s) + C (v s) * X) P : ℂ[X]).eval t =
      MvPolynomial.eval (fun s => u s + v s * t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

end OMA.P394693

open OMA.P394693

theorem OMA.solution : type_of% @OMA.S_mo_394693.main := by
  intro M K hKM a ha μ hμ
  let D : Matrix (Fin K) (Fin K) ℂ := diagonal fun k => (a k : ℂ)
  have hA : ∀ H : Fin M → Fin K → ℂ, OMA.S_mo_394693.A a H = of H * D * (of H)ᴴ := by
    intro H; ext i j
    rw [Matrix.mul_apply]
    simp only [OMA.S_mo_394693.A, D, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      mul_diagonal, conjTranspose_apply, of_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- `F H = Φ (D * Hᴴ * H)` is a polynomial in the entries of `H` and their conjugates
  let c : (Fin M → Fin K → ℂ) → Bool × Fin M × Fin K → ℂ :=
    fun H s => if s.1 then star (H s.2.1 s.2.2) else H s.2.1 s.2.2
  let Dg : Matrix (Fin K) (Fin K) (MvPolynomial (Bool × Fin M × Fin K) ℂ) :=
    diagonal fun k => MvPolynomial.C (a k : ℂ)
  let Hs : Matrix (Fin K) (Fin M) (MvPolynomial (Bool × Fin M × Fin K) ℂ) :=
    of fun k i => MvPolynomial.X (true, i, k)
  let Hg : Matrix (Fin M) (Fin K) (MvPolynomial (Bool × Fin M × Fin K) ℂ) :=
    of fun i k => MvPolynomial.X (false, i, k)
  let F : (Fin M → Fin K → ℂ) → ℂ := fun H => Φ (D * (of H)ᴴ * of H)
  have key : ∀ (H : Fin M → Fin K → ℂ) k j,
      (D * (of H)ᴴ * of H) k j = ∑ i, (a k : ℂ) * (starRingEnd ℂ) (H i k) * H i j := by
    intro H k j
    rw [Matrix.mul_apply]
    simp [D]
  have hF : ∀ H, F H = MvPolynomial.eval (c H) (Φ (Dg * Hs * Hg)) := by
    intro H
    rw [← Φ_map]
    refine congrArg Φ ?_
    ext k j
    rw [key, Matrix.map_apply, Matrix.mul_apply]
    simp [Dg, Hs, Hg, c]
  have hc : Continuous c := continuous_pi fun ⟨b, i, k⟩ => by
    cases b
    exacts [(continuous_apply k).comp (continuous_apply i),
      continuous_star.comp ((continuous_apply k).comp (continuous_apply i))]
  have hFc : Continuous F := by
    rw [funext hF]; exact (MvPolynomial.continuous_eval _).comp hc
  -- the witness `H0`, for which `D * H0ᴴ * H0 = diag (a k * (k + 1) / |a k|)`
  let H0 : Fin M → Fin K → ℂ := fun i k =>
    if i = Fin.castLE hKM k then ((Real.sqrt (((k : ℝ) + 1) / abs (a k)) : ℝ) : ℂ) else 0
  let d : Fin K → ℂ := fun k => ((a k * (((k : ℝ) + 1) / abs (a k)) : ℝ) : ℂ)
  have hB0 : D * (of H0)ᴴ * of H0 = diagonal d := by
    ext k j
    rw [key, Finset.sum_eq_single (Fin.castLE hKM j) (fun i _ hi => by simp [H0, hi]) (by simp)]
    rcases eq_or_ne k j with rfl | hkj
    · have h : (0 : ℝ) ≤ ((k : ℝ) + 1) / abs (a k) := by positivity
      simp only [H0, ↓reduceIte, Complex.conj_ofReal, diagonal_apply_eq, d]
      rw [mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt h, ← Complex.ofReal_mul]
    · simp [H0, hkj, Fin.castLE_inj, Ne.symm hkj]
  have hF0 : F H0 ≠ 0 := by
    have e : ∀ k, abs (a k * (((k : ℝ) + 1) / abs (a k))) = (k : ℝ) + 1 := fun k => by
      rw [abs_mul, abs_div, abs_abs, mul_div_cancel₀ _ (abs_ne_zero.mpr (ha k)),
        abs_of_nonneg (by positivity)]
    rw [show F H0 = Φ (diagonal d) from congrArg Φ hB0, Φ_ne_zero_iff, det_diagonal,
      charpoly_diagonal, separable_prod_X_sub_C_iff]
    refine ⟨Finset.prod_ne_zero_iff.mpr fun k _ => Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (ha k) (div_ne_zero (by positivity) (abs_ne_zero.mpr (ha k)))),
      fun k j hkj => ?_⟩
    have h := congrArg abs (Complex.ofReal_injective hkj)
    rw [e, e] at h
    exact Fin.ext (by exact_mod_cast add_right_cancel h)
  have hline : ∀ V : Fin M → Fin K → ℂ, ∃ p : ℂ[X], ∀ t : ℝ, F (H0 + t • V) = p.eval (t : ℂ) :=
    fun V => ⟨_, fun t => by
      rw [hF, eval_line (v := c V) (u := c H0)]
      refine congrArg (fun x => MvPolynomial.eval x _) (funext ?_)
      rintro ⟨b, i, k⟩
      cases b <;> simp [c, mul_comm]⟩
  -- the zero set of `F` is Lebesgue-null, hence `μ`-null
  have : (volume : Measure (Fin M → Fin K → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hnull : (volume : Measure (Fin M → Fin K → ℂ)) {H | F H = 0} = 0 :=
    null_zero volume F hFc H0 hF0 hline
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hμ hnull)] with H hH
  -- at a point where `F H ≠ 0`, read off the eigenvalues of the Hermitian matrix `A`
  obtain ⟨hdet, hsep⟩ := (Φ_ne_zero_iff _).mp hH
  set B : Matrix (Fin K) (Fin K) ℂ := D * (of H)ᴴ * of H with hB
  have hAH : (OMA.S_mo_394693.A a H).IsHermitian := by
    rw [hA]
    exact isHermitian_mul_mul_conjTranspose _
      (isHermitian_diagonal_of_self_adjoint _ (by ext k; simp))
  have hchar : (OMA.S_mo_394693.A a H).charpoly = X ^ (M - K) * B.charpoly := by
    rw [hA, Matrix.mul_assoc, charpoly_mul_comm_of_le _ _ (by simp [hKM])]
    simp [hB, Matrix.mul_assoc]
  have hroot0 : (0 : ℂ) ∉ B.charpoly.roots := fun h => hdet <| by
    rw [det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, (isRoot_of_mem_roots h).eq_zero,
      mul_zero]
  let m : Multiset ℝ := (Finset.univ.val.map hAH.eigenvalues).filter (· ≠ 0)
  have hm : B.charpoly.roots = m.map (fun x : ℝ => (x : ℂ)) := by
    have h := congrArg (Multiset.filter (· ≠ (0 : ℂ))) hAH.roots_charpoly_eq_eigenvalues
    rw [hchar, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic B).ne_zero),
      roots_X_pow, Multiset.filter_add, Multiset.filter_eq_nil.mpr (by simp),
      zero_add, (Multiset.filter_eq_self.mpr (fun z hz (h0 : z = 0) => hroot0 (h0 ▸ hz)) :
        Multiset.filter (· ≠ (0 : ℂ)) B.charpoly.roots = _),
      ← Multiset.map_map, Multiset.filter_map] at h
    simpa [m, Function.comp_def] using h
  have hmn : m.Nodup := Multiset.Nodup.of_map _ (hm ▸ nodup_roots hsep)
  have hcard : m.card = K := by
    have h := splits_iff_card_roots.mp (IsAlgClosed.splits B.charpoly)
    rw [hm, Multiset.card_map] at h
    simpa using h
  refine ⟨?_, m.toFinset, by rw [Multiset.toFinset_card_of_nodup hmn, hcard], by simp [m], ?_⟩
  · rw [hAH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    refine Eq.trans ?_ hcard
    simp only [m, Multiset.filter_map, Multiset.card_map]
    rfl
  · rw [hchar, (IsAlgClosed.splits B.charpoly).eq_prod_roots_of_monic (charpoly_monic B), hm,
      Multiset.map_map, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hmn.dedup]
    rfl
