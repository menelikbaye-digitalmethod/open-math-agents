import OMAStatements.S_mse_2922967

namespace OMA.S_mse_2922967_Proof

open OMA.S_mse_2922967 Matrix
open scoped Matrix.Norms.Elementwise Pointwise

/-! ### Part 1: Basic properties of Hurwitz matrices -/

lemma o {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitz A) : IsHurwitz Aᵀ := by
  intro μ hμ
  have hmap : Aᵀ.map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by
    ext i j; rfl
  rw [hmap, Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_transpose,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ
  exact hA μ hμ

lemma g {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitz A) {s : ℝ} (hs : 0 ≤ s) : IsHurwitz (A - s • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro μ hμ
  have q36 : μ + (s : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
    rw [spectrum.mem_iff] at hμ ⊢
    have heq : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (μ + (s : ℂ)) - A.map Complex.ofReal =
        algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ -
          (A - s • (1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Matrix.algebraMap_eq_diagonal]; ring
      · simp [Matrix.algebraMap_eq_diagonal, h]
    rw [heq]
    exact hμ
  have hlt := hA (μ + (s : ℂ)) q36
  simp only [Complex.add_re, Complex.ofReal_re] at hlt
  linarith

lemma q9 {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitz A) : A.trace < 0 := by
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  have htr : (A.trace : ℂ) = Ac.trace := by
    simp [Ac, Matrix.trace]
  have q61 : Ac.trace = Ac.charpoly.roots.sum := Matrix.trace_eq_sum_roots_charpoly Ac
  have q101 : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have hre : A.trace = (Ac.charpoly.roots.map Complex.re).sum := by
    have h1 := congrArg Complex.re (htr.trans q61)
    simpa [q101] using h1
  have q75 : Ac.charpoly.roots.card = n := by
    have hsp := IsAlgClosed.splits Ac.charpoly
    have hdeg : Ac.charpoly.natDegree = n := by
      simpa using Matrix.charpoly_natDegree_eq_dim Ac
    exact (Polynomial.Splits.natDegree_eq_card_roots hsp).symm.trans hdeg
  have hne : Ac.charpoly.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at q75
    omega
  have hall : ∀ μ ∈ Ac.charpoly.roots, μ.re < 0 := by
    intro μ hμ
    have q112 : Ac.charpoly.IsRoot μ := Polynomial.isRoot_of_mem_roots hμ
    exact hA μ (Matrix.mem_spectrum_of_isRoot_charpoly q112)
  rw [hre]
  obtain ⟨μ₀, hμ₀⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hμ₀
  rw [ht, Multiset.map_cons, Multiset.sum_cons]
  have h0 : μ₀.re < 0 := hall μ₀ hμ₀
  have hrest : (t.map Complex.re).sum ≤ 0 := by
    have hle : ∀ r ∈ t.map Complex.re, r ≤ 0 := by
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨μ, hμ, rfl⟩
      exact le_of_lt (hall μ (by rw [ht]; exact Multiset.mem_cons_of_mem hμ))
    clear h0 hne q75 hre q61 htr ht
    revert hle
    induction t using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hle
      rw [Multiset.map_cons, Multiset.sum_cons]
      have ha : a.re ≤ 0 := hle a.re (by simp)
      have hs : (s.map Complex.re).sum ≤ 0 := ih fun r hr => by
        rcases Multiset.mem_map.mp hr with ⟨μ, hμ, rfl⟩
        exact hle μ.re (Multiset.mem_map.mpr ⟨μ, Multiset.mem_cons_of_mem hμ, rfl⟩)
      linarith
  linarith

/-! ### Part 2: Invertibility and adjointness of the Lyapunov operator -/

def m {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun W := -(A * W + W * Aᵀ)
  map_add' W₁ W₂ := by
    simp only [mul_add, add_mul]
    abel
  map_smul' c W := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_neg, RingHom.id_apply]

lemma q7 {n : ℕ} {B C W : Matrix (Fin n) (Fin n) ℂ}
    (h : B * W = W * C) (p : Polynomial ℂ) :
    Polynomial.aeval B p * W = W * Polynomial.aeval C p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, add_mul, mul_add, ihp, ihq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc]

lemma q0 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitz A) : Function.Injective (m A) := by
  rw [injective_iff_map_eq_zero]
  intro W hW
  have hAW : A * W = W * (-Aᵀ) := by
    have h0 : -(A * W + W * Aᵀ) = 0 := hW
    have h1 : A * W + W * Aᵀ = 0 := neg_eq_zero.mp h0
    rw [Matrix.mul_neg]
    exact eq_neg_of_add_eq_zero_left h1
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  let Wc : Matrix (Fin n) (Fin n) ℂ := W.map Complex.ofReal
  have hAWc : Ac * Wc = Wc * (-Acᵀ) := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hAW i) j)
    simpa [Ac, Wc, Matrix.mul_apply, Matrix.transpose_apply] using hij
  have hCH : Wc * Polynomial.aeval (-Acᵀ) Ac.charpoly = 0 := by
    have q89 := q7 hAWc Ac.charpoly
    rw [Matrix.aeval_self_charpoly Ac, zero_mul] at q89
    exact q89.symm
  have q108 : IsUnit (Polynomial.aeval (-Acᵀ) Ac.charpoly) := by
    have hfac : Ac.charpoly = (Ac.charpoly.roots.map (fun μ => Polynomial.X - Polynomial.C μ)).prod :=
      (IsAlgClosed.splits Ac.charpoly).eq_prod_roots_of_monic Ac.charpoly_monic
    have q55 : ∀ μ ∈ Ac.charpoly.roots,
        IsUnit (Polynomial.aeval (-Acᵀ) (Polynomial.X - Polynomial.C μ)) := by
      intro μ hμ
      have hμ_spec : μ ∈ spectrum ℂ Ac :=
        Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hμ)
      have hμ_neg : μ.re < 0 := hA μ hμ_spec
      have q34 : -μ ∉ spectrum ℂ Acᵀ := by
        intro q36
        rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_transpose,
          ← Matrix.mem_spectrum_iff_isRoot_charpoly] at q36
        have := hA (-μ) q36
        simp only [Complex.neg_re] at this
        linarith
      rw [spectrum.mem_iff, not_not] at q34
      have heq : Polynomial.aeval (-Acᵀ) (Polynomial.X - Polynomial.C μ) =
          algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-μ) - Acᵀ := by
        simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_neg]
        abel
      rw [heq]
      exact q34
    obtain ⟨l, hl⟩ := Quotient.exists_rep Ac.charpoly.roots
    have hl' : Ac.charpoly.roots = ↑l := hl.symm
    rw [hfac, hl', Multiset.map_coe, Multiset.prod_coe, map_list_prod]
    have q46 : ∀ (L : List ℂ),
        (∀ μ ∈ L, IsUnit (Polynomial.aeval (-Acᵀ) (Polynomial.X - Polynomial.C μ))) →
        IsUnit (L.map (fun μ => Polynomial.aeval (-Acᵀ) (Polynomial.X - Polynomial.C μ))).prod := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons a s ih =>
        intro hs
        rw [List.map_cons, List.prod_cons]
        exact (hs a (by simp)).mul (ih (fun μ hμ => hs μ (List.mem_cons_of_mem a hμ)))
    rw [List.map_map]
    exact q46 l (fun μ hμ => q55 μ (by rw [hl']; exact hμ))
  obtain ⟨u, hu⟩ := q108
  rw [← hu] at hCH
  have hWc0 : Wc = 0 := by
    have := congrArg (· * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ)) hCH
    simpa [mul_assoc] using this
  ext i j
  have hij := congrFun (congrFun hWc0 i) j
  simpa [Wc] using hij

noncomputable def e {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsHurwitz A) : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearEquiv.ofInjectiveEndo (m A) (q0 hA)

lemma y {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitz A) {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ = U) :
    ((e A hA).symm U)ᵀ = (e A hA).symm U := by
  let W := (e A hA).symm U
  have hW : m A W = U := (e A hA).apply_symm_apply U
  have hWT : m A Wᵀ = U := by
    dsimp [m] at hW ⊢
    calc -(A * Wᵀ + Wᵀ * Aᵀ) = (-(A * W + W * Aᵀ))ᵀ := by
          simp [Matrix.transpose_add, Matrix.transpose_mul, add_comm]
      _ = Uᵀ := congrArg Matrix.transpose hW
      _ = U := hU
  exact q0 hA (hWT.trans hW.symm)

lemma q20 {n : ℕ} (A R W : Matrix (Fin n) (Fin n) ℝ) :
    (m Aᵀ R * W).trace = (R * m A W).trace := by
  dsimp [m]
  simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add,
    Matrix.trace_neg, Matrix.trace_add, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc Aᵀ R W, Matrix.trace_mul_comm Aᵀ (R * W), Matrix.mul_assoc R W Aᵀ,
    Matrix.mul_assoc R A W]
  ring

lemma q8 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitz A) (R U : Matrix (Fin n) (Fin n) ℝ) :
    (R * (e A hA).symm U).trace =
      ((e Aᵀ (o hA)).symm R * U).trace := by
  let Y := (e Aᵀ (o hA)).symm R
  let W := (e A hA).symm U
  have hY : m Aᵀ Y = R := (e Aᵀ (o hA)).apply_symm_apply R
  have hW : m A W = U := (e A hA).apply_symm_apply U
  calc (R * W).trace = (m Aᵀ Y * W).trace := by rw [hY]
    _ = (Y * m A W).trace := q20 A Y W
    _ = (Y * U).trace := by rw [hW]

/-! ### Part 3: Homotopy proof that `lyapEquiv.symm` preserves `PosDef` and `PosSemidef` -/

lemma V {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) :
    |v ⬝ᵥ (M *ᵥ v)| ≤ (n : ℝ) ^ 2 * ‖M‖ := by
  have hvi : ∀ i, |v i| ≤ 1 := by
    intro i
    have hsq : (v i) ^ 2 ≤ 1 := by
      have h1 : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      have q81 : v ⬝ᵥ v = ∑ j, (v j) ^ 2 := by
        simp [dotProduct, sq]
      linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have q84 : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin n, ∑ j : Fin n, v i * (M i j * v j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [q84]
  calc |∑ i : Fin n, ∑ j : Fin n, v i * (M i j * v j)|
      ≤ ∑ i : Fin n, |∑ j : Fin n, v i * (M i j * v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |v i * (M i j * v j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖M‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hMij : |M i j| ≤ ‖M‖ := by
          have : ‖M i j‖ ≤ ‖M‖ := Matrix.norm_entry_le_entrywise_sup_norm M
          simpa [Real.norm_eq_abs] using this
        have h1 : |M i j| * |v j| ≤ ‖M‖ * 1 :=
          mul_le_mul hMij (hvi j) (abs_nonneg _) (norm_nonneg M)
        have h2 : |v i| * (|M i j| * |v j|) ≤ 1 * (‖M‖ * 1) :=
          mul_le_mul (hvi i) h1 (by positivity) (by norm_num)
        linarith
    _ = (n : ℝ) ^ 2 * ‖M‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

lemma z {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hH : M.IsHermitian) :
    M.PosDef ↔ ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → 0 < v ⬝ᵥ (M *ᵥ v) := by
  constructor
  · intro hM v hv
    have q80 : v ≠ 0 := by
      intro h0; rw [h0] at hv; simp at hv
    simpa [star] using hM.dotProduct_mulVec_pos q80
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv => ?_
    have q5 : 0 < v ⬝ᵥ v := by
      have h1 : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
      rcases h1 with ⟨i, hi⟩
      have hsq : 0 < (v i) ^ 2 := sq_pos_of_ne_zero hi
      have hle : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      have q81 : v ⬝ᵥ v = ∑ j, (v j) ^ 2 := by simp [dotProduct, sq]
      linarith
    let c := Real.sqrt (v ⬝ᵥ v)
    have hc : 0 < c := Real.sqrt_pos.mpr q5
    let u := c⁻¹ • v
    have hu : u ⬝ᵥ u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (le_of_lt q5),
        inv_mul_cancel₀ (ne_of_gt q5)]
    have q21 := h u hu
    have heq : u ⬝ᵥ (M *ᵥ u) = c⁻¹ ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
      simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [heq] at q21
    have hc2 : 0 < c⁻¹ ^ 2 := by positivity
    have hres : 0 < v ⬝ᵥ (M *ᵥ v) := pos_of_mul_pos_right q21 (le_of_lt hc2)
    simpa [star] using hres

lemma q11 (n : ℕ) :
    IsCompact {v : Fin n → ℝ | v ⬝ᵥ v = 1} := by
  have q78 : IsClosed {v : Fin n → ℝ | v ⬝ᵥ v = 1} := by
    have q17 : Continuous (fun v : Fin n → ℝ => v ⬝ᵥ v) := by
      simp only [dotProduct]
      fun_prop
    exact isClosed_eq q17 continuous_const
  have q71 : Bornology.IsBounded {v : Fin n → ℝ | v ⬝ᵥ v = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : (v i) ^ 2 ≤ 1 := by
      have h1 : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      have q81 : v ⬝ᵥ v = ∑ j, (v j) ^ 2 := by simp [dotProduct, sq]
      rw [hv] at q81
      linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact Metric.isCompact_of_isClosed_isBounded q78 q71

lemma q2 {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → δ ≤ v ⬝ᵥ (M *ᵥ v) := by
  let S := {v : Fin n → ℝ | v ⬝ᵥ v = 1}
  have hne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, hn⟩ 1, ?_⟩
    simp [S, dotProduct, Pi.single_apply]
  have q17 : ContinuousOn (fun v : Fin n → ℝ => v ⬝ᵥ (M *ᵥ v)) S := by
    have : Continuous (fun v : Fin n → ℝ => v ⬝ᵥ (M *ᵥ v)) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact this.continuousOn
  obtain ⟨v₀, hv₀, hmin⟩ := (q11 n).exists_isMinOn hne q17
  refine ⟨v₀ ⬝ᵥ (M *ᵥ v₀), (z hM.isHermitian).mp hM v₀ hv₀, fun v hv => hmin hv⟩

lemma H {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {v : Fin n → ℝ}
    (hv : v ⬝ᵥ (M *ᵥ v) = 0) : M *ᵥ v = 0 := by
  have q14 : Mᵀ = M := by simpa [Matrix.IsHermitian] using hM.isHermitian
  have q111 : ∀ w : Fin n → ℝ, w ⬝ᵥ (M *ᵥ v) = 0 := by
    intro w
    by_contra hne
    let a := w ⬝ᵥ (M *ᵥ w)
    let b := w ⬝ᵥ (M *ᵥ v)
    have q41 : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b := by
      intro t
      have h0 : 0 ≤ (v + t • w) ⬝ᵥ (M *ᵥ (v + t • w)) := by
        simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (v + t • w)
      have hvw : v ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : M j i = M i j := (congrFun (congrFun q14 j) i).symm
        rw [hij]; ring
      have q35 : (v + t • w) ⬝ᵥ (M *ᵥ (v + t • w)) =
          v ⬝ᵥ (M *ᵥ v) + t * (v ⬝ᵥ (M *ᵥ w)) + t * (w ⬝ᵥ (M *ᵥ v)) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [q35, hv, hvw] at h0
      dsimp [a, b]
      linarith
    have ha : 0 ≤ a := by simpa only [a, star_trivial] using hM.dotProduct_mulVec_nonneg w
    by_cases ha0 : a = 0
    · have h1 := q41 (-b)
      rw [ha0] at h1
      nlinarith [sq_pos_of_ne_zero hne]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := q41 (-b / a)
      have q29 : (-b / a) ^ 2 * a + 2 * (-b / a) * b = -(b ^ 2 / a) := by
        field_simp
        ring
      rw [q29] at h1
      have q21 : 0 < b ^ 2 / a := div_pos (sq_pos_of_ne_zero hne) hap
      linarith
  ext i
  have := q111 (Pi.single i 1)
  simpa [dotProduct, Pi.single_apply] using this

lemma O {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : Matrix (Fin n) (Fin n) ℝ, ‖T M‖ ≤ C * ‖M‖ := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, ‖T (Matrix.single i j 1)‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun M => ?_⟩
  have q70 : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; split_ifs <;> simp_all
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs <;> simp_all
    · intro ha; exact absurd (Finset.mem_univ a) ha
  conv_lhs => rw [q70]
  rw [map_sum]
  calc ‖∑ i : Fin n, T (∑ j : Fin n, M i j • Matrix.single i j 1)‖
      ≤ ∑ i : Fin n, ‖T (∑ j : Fin n, M i j • Matrix.single i j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M i j • T (Matrix.single i j 1)‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [map_smul]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖M‖ * ‖T (Matrix.single i j 1)‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_nonneg _)
    _ = (∑ i : Fin n, ∑ j : Fin n, ‖T (Matrix.single i j 1)‖) * ‖M‖ := by
        simp only [← Finset.mul_sum]
        ring

lemma J {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitz A) {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosDef) :
    ((e A hA).symm U).PosDef := by
  let W : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    if hs : 0 ≤ s then (e (A - s • 1) (g hA hs)).symm U else 0
  have q43 : ∀ s : ℝ, (hs : 0 ≤ s) → m A (W s) + (2 * s) • W s = U := by
    intro s hs
    have h1 : m (A - s • 1) (W s) = U := by
      simp only [W, dif_pos hs]
      exact (e (A - s • 1) (g hA hs)).apply_symm_apply U
    have h2 : m (A - s • 1) (W s) = m A (W s) + (2 * s) • W s := by
      dsimp [m]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, two_mul,
        add_smul]
      abel
    rw [← h2]
    exact h1
  have q22 : ∀ s : ℝ, 0 ≤ s → (W s).IsHermitian := by
    intro s hs
    simp only [W, dif_pos hs]
    have q32 : Uᵀ = U := by simpa [Matrix.IsHermitian] using hU.isHermitian
    have hT := y (g hA hs) q32
    simpa [Matrix.IsHermitian] using hT
  have q15 : ∀ s ∈ Set.Ici (0 : ℝ), ∀ ε > 0, ∃ δ > 0,
      ∀ t ∈ Set.Ici (0 : ℝ), |t - s| < δ → ‖W t - W s‖ < ε := by
    intro s hs ε hε
    let invL := (e (A - s • 1) (g hA hs)).symm.toLinearMap
    obtain ⟨C₀, hC₀_nn, hinvL_bdd⟩ := O invL
    let C := C₀ + 1
    have hC : 0 < C := by positivity
    let δ := min (1 / (4 * C)) (ε / (4 * C * (‖W s‖ + 1)))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨δ, hδ, fun t ht q30 => ?_⟩
    have q67 : m (A - s • 1) (W t - W s) = (2 * (s - t)) • W t := by
      have hts : m A (W t) + (2 * t) • W t = U := q43 t ht
      have hss : m A (W s) + (2 * s) • W s = U := q43 s hs
      have q35 : ∀ M, m (A - s • 1) M = m A M + (2 * s) • M := by
        intro M
        dsimp [m]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, two_mul,
          add_smul]
        abel
      rw [map_sub, q35, q35, hss]
      have q79 : m A (W t) = U - (2 * t) • W t := eq_sub_of_add_eq hts
      rw [q79]
      calc U - (2 * t) • W t + (2 * s) • W t - U = (2 * s - 2 * t) • W t := by
            rw [sub_smul]; abel
        _ = (2 * (s - t)) • W t := by congr 1; ring
    have q118 : W t - W s = (2 * (s - t)) • invL (W t) := by
      have h1 := congrArg (e (A - s • 1) (g hA hs)).symm q67
      change (e (A - s • 1) (g hA hs)).symm
        ((e (A - s • 1) (g hA hs)) (W t - W s)) = _ at h1
      rw [(e (A - s • 1) (g hA hs)).symm_apply_apply, map_smul] at h1
      exact h1
    have hst : |s - t| < δ := by rwa [abs_sub_comm]
    have q49 : ‖W t - W s‖ ≤ 2 * |s - t| * C * ‖W t‖ := by
      rw [q118, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : ‖invL (W t)‖ ≤ C₀ * ‖W t‖ := hinvL_bdd (W t)
      have h2 : C₀ * ‖W t‖ ≤ C * ‖W t‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have h3 : 2 * |s - t| * ‖invL (W t)‖ ≤ 2 * |s - t| * (C * ‖W t‖) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      linarith
    have h2C : 2 * |s - t| * C ≤ 1 / 2 := by
      have h1 : |s - t| ≤ 1 / (4 * C) := le_trans (le_of_lt hst) (min_le_left _ _)
      have h2 : 2 * |s - t| * C ≤ 2 * (1 / (4 * C)) * C := by
        have : 0 ≤ 2 * C := by positivity
        nlinarith
      have h3 : 2 * (1 / (4 * C)) * C = 1 / 2 := by field_simp; ring
      linarith
    have hWt_le : ‖W t‖ ≤ 2 * ‖W s‖ := by
      have htri : ‖W t‖ ≤ ‖W t - W s‖ + ‖W s‖ := by
        simpa [sub_add_cancel] using norm_add_le (W t - W s) (W s)
      have hhalf : ‖W t - W s‖ ≤ (1 / 2) * ‖W t‖ :=
        q49.trans (mul_le_mul_of_nonneg_right h2C (norm_nonneg _))
      linarith
    have q57 : ‖W t - W s‖ < ε := by
      have h1 : |s - t| < ε / (4 * C * (‖W s‖ + 1)) := lt_of_lt_of_le hst (min_le_right _ _)
      have q24 : 0 < 4 * C * (‖W s‖ + 1) := by positivity
      have h2 : |s - t| * (4 * C * (‖W s‖ + 1)) < ε := (lt_div_iff₀ q24).mp h1
      have h3 : 2 * |s - t| * C * ‖W t‖ ≤ |s - t| * (4 * C * (‖W s‖ + 1)) := by
        have h4 : 0 ≤ 2 * |s - t| * C := by positivity
        nlinarith [norm_nonneg (W s)]
      linarith
    exact q57
  have q85 : ContinuousOn W (Set.Ici 0) := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    obtain ⟨δ, hδ, h⟩ := q15 s hs ε hε
    refine ⟨δ, hδ, fun t ht q30 => ?_⟩
    rw [Real.dist_eq] at q30 ⊢
    have h1 : ‖(W t - W s) i j‖ ≤ ‖W t - W s‖ := Matrix.norm_entry_le_entrywise_sup_norm (W t - W s)
    have h2 : |W t i j - W s i j| ≤ ‖W t - W s‖ := by
      simpa [Real.norm_eq_abs, Matrix.sub_apply] using h1
    exact lt_of_le_of_lt h2 (h t ht q30)
  -- Step 1: For sufficiently large s₀ > 0, (W s₀).PosDef
  obtain ⟨δU, hδU_pos, hδU⟩ := q2 hn hU
  obtain ⟨CL, hCL_nn, hL_bdd⟩ := O (m A)
  have q23 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  let s₀ : ℝ := max (CL + 1) ((CL + 1) * (‖U‖ + 1) * (n : ℝ) ^ 2 / δU + CL)
  have hs₀_pos : 0 < s₀ := by
    have : 0 < CL + 1 := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hs₀_gt_CL : CL < 2 * s₀ := by
    have : CL + 1 ≤ s₀ := le_max_left _ _
    linarith
  have hs₀_posDef : (W s₀).PosDef := by
    have q92 : ((2 * s₀) • W s₀).PosDef := by
      rw [z]
      · intro v hv
        have heq : (2 * s₀) • W s₀ - U = -(m A (W s₀)) := by
          have h1 := q43 s₀ (le_of_lt hs₀_pos)
          exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, add_comm, h1, sub_self])
        have q72 : ‖W s₀‖ ≤ ‖U‖ / (2 * s₀ - CL) := by
          have h1 : (2 * s₀) * ‖W s₀‖ ≤ ‖U‖ + CL * ‖W s₀‖ := by
            have h2 : (2 * s₀) • W s₀ = U - m A (W s₀) := by
              have := q43 s₀ (le_of_lt hs₀_pos)
              exact eq_sub_of_add_eq' this
            have h3 : ‖(2 * s₀) • W s₀‖ ≤ ‖U‖ + ‖m A (W s₀)‖ := by
              rw [h2]; exact norm_sub_le U (m A (W s₀))
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h3
            have h4 : ‖m A (W s₀)‖ ≤ CL * ‖W s₀‖ := hL_bdd (W s₀)
            linarith
          have q24 : 0 < 2 * s₀ - CL := by linarith
          rw [le_div_iff₀ q24]
          linarith
        have q50 : ‖(2 * s₀) • W s₀ - U‖ < δU / (n : ℝ) ^ 2 := by
          rw [heq, norm_neg]
          have h1 : ‖m A (W s₀)‖ ≤ CL * ‖W s₀‖ := hL_bdd (W s₀)
          have q24 : 0 < 2 * s₀ - CL := by linarith
          have h2 : CL * ‖W s₀‖ ≤ CL * (‖U‖ / (2 * s₀ - CL)) :=
            mul_le_mul_of_nonneg_left q72 hCL_nn
          have h3 : (CL + 1) * (‖U‖ + 1) * (n : ℝ) ^ 2 / δU ≤ 2 * s₀ - CL := by
            have hmax : (CL + 1) * (‖U‖ + 1) * (n : ℝ) ^ 2 / δU + CL ≤ s₀ := le_max_right _ _
            linarith
          have h4 : CL * ‖U‖ * (n : ℝ) ^ 2 < δU * (2 * s₀ - CL) := by
            have h5 : (CL + 1) * (‖U‖ + 1) * (n : ℝ) ^ 2 ≤ (2 * s₀ - CL) * δU :=
              (div_le_iff₀ hδU_pos).mp h3
            have h6 : CL * ‖U‖ < (CL + 1) * (‖U‖ + 1) := by nlinarith [hCL_nn, norm_nonneg U]
            nlinarith
          have h5 : CL * (‖U‖ / (2 * s₀ - CL)) < δU / (n : ℝ) ^ 2 := by
            rw [← mul_div_assoc, div_lt_div_iff₀ q24 q23]
            exact h4
          linarith
        have herr := V ((2 * s₀) • W s₀ - U) v hv
        have q52 : |v ⬝ᵥ (((2 * s₀) • W s₀ - U) *ᵥ v)| < δU := by
          have h1 : (n : ℝ) ^ 2 * ‖(2 * s₀) • W s₀ - U‖ < (n : ℝ) ^ 2 * (δU / (n : ℝ) ^ 2) :=
            mul_lt_mul_of_pos_left q50 q23
          rw [mul_div_cancel₀ _ (ne_of_gt q23)] at h1
          linarith
        have q97 : v ⬝ᵥ (((2 * s₀) • W s₀) *ᵥ v) =
            v ⬝ᵥ (U *ᵥ v) + v ⬝ᵥ (((2 * s₀) • W s₀ - U) *ᵥ v) := by
          simp only [Matrix.sub_mulVec, dotProduct_sub]
          ring
        have hUlb := hδU v hv
        linarith [(abs_lt.mp q52).1]
      · ext i j
        have hij : W s₀ j i = W s₀ i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (q22 s₀ (le_of_lt hs₀_pos)).eq i) j
        simp [Matrix.conjTranspose_apply, hij]
    have q47 : (2 * s₀)⁻¹ • ((2 * s₀) • W s₀) = W s₀ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [← q47]
    exact q92.smul (by positivity)
  -- Step 2: Connectedness on [0, s₀]
  let I := Set.Icc (0 : ℝ) s₀
  have q90 : IsConnected I := isConnected_Icc (le_of_lt hs₀_pos)
  haveI : ConnectedSpace I := Subtype.connectedSpace q90
  let O₁ : Set I := {s | (W s.1).PosDef}
  let O₂ : Set I := {s | ∃ v : Fin n → ℝ, v ⬝ᵥ (W s.1 *ᵥ v) < 0}
  have q38 : Continuous (fun s : I => W s.1) :=
    (q85.mono (fun x hx => hx.1)).restrict
  have hO₁_open : IsOpen O₁ := by
    rw [Metric.isOpen_iff]
    intro s hs
    obtain ⟨δ, hδ_pos, hδ⟩ := q2 hn hs
    obtain ⟨r, hr_pos, hr⟩ := q15 s.1 s.2.1 (δ / (n : ℝ) ^ 2) (by positivity)
    refine ⟨r, hr_pos, fun t ht => ?_⟩
    have q30 : ‖W t.1 - W s.1‖ < δ / (n : ℝ) ^ 2 := by
      have hts : |t.1 - s.1| < r := by simpa [Subtype.dist_eq, Real.dist_eq] using ht
      exact hr t.1 t.2.1 hts
    change (W t.1).PosDef
    rw [z (q22 t.1 t.2.1)]
    intro v hv
    have herr := V (W t.1 - W s.1) v hv
    have hlt : |v ⬝ᵥ ((W t.1 - W s.1) *ᵥ v)| < δ := by
      have h1 : (n : ℝ) ^ 2 * ‖W t.1 - W s.1‖ < (n : ℝ) ^ 2 * (δ / (n : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_left q30 q23
      rw [mul_div_cancel₀ _ (ne_of_gt q23)] at h1
      linarith
    have q97 : v ⬝ᵥ (W t.1 *ᵥ v) = v ⬝ᵥ (W s.1 *ᵥ v) + v ⬝ᵥ ((W t.1 - W s.1) *ᵥ v) := by
      simp only [Matrix.sub_mulVec, dotProduct_sub]
      ring
    linarith [hδ v hv, (abs_lt.mp hlt).1]
  have hO₂_open : IsOpen O₂ := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    rcases hs with ⟨v, hv⟩
    have q87 : Continuous (fun t : I => v ⬝ᵥ (W t.1 *ᵥ v)) := by
      have h1 : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => v ⬝ᵥ (M *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact h1.comp q38
    have q113 : IsOpen {t : I | v ⬝ᵥ (W t.1 *ᵥ v) < 0} := isOpen_lt q87 continuous_const
    exact Filter.mem_of_superset (q113.mem_nhds hv) (fun t ht => ⟨v, ht⟩)
  have q103 : Disjoint O₁ O₂ := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    rcases hs2 with ⟨v, hv⟩
    have hge : 0 ≤ v ⬝ᵥ (W s.1 *ᵥ v) := by simpa [star] using hs1.posSemidef.dotProduct_mulVec_nonneg v
    linarith
  have q95 : O₁ ∪ O₂ = Set.univ := by
    ext s
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases h2 : s ∈ O₂
    · exact Or.inr h2
    · left
      have q31 : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (W s.1 *ᵥ v) := by
        intro v
        by_contra hlt
        push Not at hlt
        exact h2 ⟨v, hlt⟩
      have hpsd : (W s.1).PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (q22 s.1 s.2.1) (fun v => by simpa [star] using q31 v)
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (q22 s.1 s.2.1) fun v q80 => ?_
      have hge := q31 v
      rcases lt_or_eq_of_le hge with q21 | heq0
      · simpa [star] using q21
      · exfalso
        have hWv : W s.1 *ᵥ v = 0 := H hpsd heq0.symm
        have hAs : m (A - s.1 • 1) (W s.1) = U := by
          simp only [W, dif_pos s.2.1]
          exact (e (A - s.1 • 1) (g hA s.2.1)).apply_symm_apply U
        have hU0 : v ⬝ᵥ (U *ᵥ v) = 0 := by
          rw [← hAs]
          dsimp [m]
          simp only [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_neg, dotProduct_add,
            ← Matrix.mulVec_mulVec, hWv, Matrix.mulVec_zero, dotProduct_zero, zero_add]
          have q14 : (W s.1)ᵀ = W s.1 := by simpa [Matrix.IsHermitian] using q22 s.1 s.2.1
          have h1 : v ⬝ᵥ (W s.1 *ᵥ ((A - s.1 • 1)ᵀ *ᵥ v)) =
              ((A - s.1 • 1)ᵀ *ᵥ v) ⬝ᵥ (W s.1 *ᵥ v) := by
            let w := (A - s.1 • 1)ᵀ *ᵥ v
            change v ⬝ᵥ (W s.1 *ᵥ w) = w ⬝ᵥ (W s.1 *ᵥ v)
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hij : (W s.1) j i = (W s.1) i j := (congrFun (congrFun q14 j) i).symm
            rw [hij]; ring
          rw [h1, hWv, dotProduct_zero, neg_zero]
        have hUpos : 0 < v ⬝ᵥ (U *ᵥ v) := by simpa [star] using hU.dotProduct_mulVec_pos q80
        linarith
  have hO₁_clopen : IsClopen O₁ := by
    refine ⟨?_, hO₁_open⟩
    have q100 : O₁ᶜ = O₂ := by
      ext s
      constructor
      · intro hnot
        have : s ∈ O₁ ∪ O₂ := by rw [q95]; trivial
        exact this.resolve_left hnot
      · intro hs2 hs1
        exact Set.disjoint_left.mp q103 hs1 hs2
    rw [← isOpen_compl_iff, q100]
    exact hO₂_open
  have hO₁_ne : O₁.Nonempty := ⟨⟨s₀, le_of_lt hs₀_pos, le_rfl⟩, hs₀_posDef⟩
  have hO₁_univ : O₁ = Set.univ := hO₁_clopen.eq_univ hO₁_ne
  have q98 : (⟨0, le_rfl, le_of_lt hs₀_pos⟩ : I) ∈ O₁ := by rw [hO₁_univ]; trivial
  have hW0 : W 0 = (e A hA).symm U := by
    simp only [W, dif_pos (le_refl (0 : ℝ))]
    have hA0 : A - (0 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) = A := by simp
    apply q0 hA
    have h1 : m (A - (0 : ℝ) • 1)
        ((e (A - (0 : ℝ) • 1) (g hA le_rfl)).symm U) = U :=
      (e (A - (0 : ℝ) • 1) (g hA le_rfl)).apply_symm_apply U
    have q53 : ∀ X, m A X = m (A - (0 : ℝ) • 1) X := fun X => by rw [hA0]
    have h1' : m A
        ((e (A - (0 : ℝ) • 1) (g hA le_rfl)).symm U) = U := by
      rw [q53]; exact h1
    have h2 : m A ((e A hA).symm U) = U :=
      (e A hA).apply_symm_apply U
    exact h1'.trans h2.symm
  rw [← hW0]
  exact q98

lemma q6 {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsHurwitz A) {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.PosSemidef) :
    ((e A hA).symm U).PosSemidef := by
  have q32 : Uᵀ = U := by simpa [Matrix.IsHermitian] using hU.isHermitian
  have q14 : ((e A hA).symm U).IsHermitian := by
    simpa [Matrix.IsHermitian] using y hA q32
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg q14 fun v => ?_
  have q41 : 0 ≤ v ⬝ᵥ ((e A hA).symm U *ᵥ v) := by
    by_contra hlt
    push Not at hlt
    let a := v ⬝ᵥ ((e A hA).symm U *ᵥ v)
    let b := v ⬝ᵥ ((e A hA).symm 1 *ᵥ v)
    have q77 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := Matrix.PosDef.one
    have hP1 : ((e A hA).symm 1).PosDef := J hn hA q77
    have hb : 0 ≤ b := by simpa [b, star] using hP1.posSemidef.dotProduct_mulVec_nonneg v
    let ε := (-a) / (2 * (b + 1))
    have hε : 0 < ε := div_pos (by dsimp [a]; linarith) (by linarith)
    have hUe : (U + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
      have q76 : (U + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
        ext i j
        have hij : U j i = U i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hU.isHermitian.eq i) j
        by_cases h : i = j
        · subst h; simp [Matrix.conjTranspose_apply]
        · simp [Matrix.conjTranspose_apply, Matrix.one_apply, h, Ne.symm h, hij]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos q76 fun w hw => ?_
      have hw1 : 0 ≤ w ⬝ᵥ (U *ᵥ w) := by simpa [star] using hU.dotProduct_mulVec_nonneg w
      have hw2 : 0 < w ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by simpa [star] using q77.dotProduct_mulVec_pos hw
      have q35 : w ⬝ᵥ ((U + ε • 1) *ᵥ w) = w ⬝ᵥ (U *ᵥ w) + ε * (w ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w)) := by
        simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      simpa [star, q35] using add_pos_of_nonneg_of_pos hw1 (mul_pos hε hw2)
    have hPe := J hn hA hUe
    have hge : 0 ≤ v ⬝ᵥ ((e A hA).symm (U + ε • 1) *ᵥ v) := by
      simpa [star] using hPe.posSemidef.dotProduct_mulVec_nonneg v
    rw [map_add, map_smul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at hge
    have q29 : ε * b < -a := by
      dsimp [ε]
      have q24 : 0 < 2 * (b + 1) := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ q24]
      nlinarith
    dsimp [a, b] at q29
    linarith
  simpa [star] using q41

/-! ### Part 4: Spectral, trace, and 2-norm inequalities -/

lemma D {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) : 0 ≤ (M * N).trace := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hM.isHermitian.eigenvalues
  have F : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have q12 : M = U * diagonal d * Uᵀ := by
    have h := hM.isHermitian.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, F] using h
  have hcyc : (M * N).trace = (diagonal d * (Uᵀ * N * U)).trace := by
    rw [q12, Matrix.mul_assoc U (diagonal d) Uᵀ, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  have htr : (diagonal d * (Uᵀ * N * U)).trace = ∑ i : Fin n, d i * (Uᵀ * N * U) i i := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal]
  rw [htr]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (hM.eigenvalues_nonneg i) ?_
  have q19 : (Uᵀ * N * U) i i = (Uᵀ i) ⬝ᵥ (N *ᵥ (Uᵀ i)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [q19]
  simpa only [star_trivial] using hN.dotProduct_mulVec_nonneg (Uᵀ i)

lemma q3 {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let d : Fin n → ℝ := hY.isHermitian.eigenvalues
    Y⁻¹ = U * diagonal (fun i => (d i)⁻¹) * Uᵀ := by
  intro U d
  have F : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have q12 : Y = U * diagonal d * Uᵀ := by
    have h := hY.isHermitian.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, F] using h
  have G : Uᵀ * U = 1 := by
    rw [← F]; exact Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary
  have hU_mul' : U * Uᵀ = 1 := by
    rw [← F]; exact Unitary.coe_mul_star_self hY.isHermitian.eigenvectorUnitary
  have hmul : Y * (U * diagonal (fun i => (d i)⁻¹) * Uᵀ) = 1 := by
    rw [q12]
    calc U * diagonal d * Uᵀ * (U * diagonal (fun i => (d i)⁻¹) * Uᵀ)
        = U * diagonal d * (Uᵀ * U) * diagonal (fun i => (d i)⁻¹) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal d * diagonal (fun i => (d i)⁻¹)) * Uᵀ := by
          rw [G, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases h : i = j
          · subst h
            have q21 : 0 < d i := hY.eigenvalues_pos i
            simp [mul_inv_cancel₀ (ne_of_gt q21)]
          · simp [h]
      _ = 1 := by rw [mul_one, hU_mul']
  exact Matrix.inv_eq_right_inv hmul

lemma q10 {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.PosDef) (hge : (Y - 1).PosSemidef) : (1 - Y⁻¹).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hY.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hY.isHermitian.eigenvalues
  have F : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have q12 : Y = U * diagonal d * Uᵀ := by
    have h := hY.isHermitian.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, F] using h
  have G : Uᵀ * U = 1 := by
    rw [← F]; exact Unitary.coe_star_mul_self hY.isHermitian.eigenvectorUnitary
  have hU_mul' : U * Uᵀ = 1 := by
    rw [← F]; exact Unitary.coe_mul_star_self hY.isHermitian.eigenvectorUnitary
  have q47 := q3 hY
  have q110 : ∀ i, 1 ≤ d i := by
    intro i
    have h1 : 0 ≤ (Uᵀ i) ⬝ᵥ ((Y - 1) *ᵥ (Uᵀ i)) := by
      simpa only [star_trivial] using hge.dotProduct_mulVec_nonneg (Uᵀ i)
    have q19 : (Uᵀ * (Y - 1) * U) i i = (Uᵀ i) ⬝ᵥ ((Y - 1) *ᵥ (Uᵀ i)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have q45 : Uᵀ * (Y - 1) * U = diagonal d - 1 := by
      rw [q12, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, G]
      calc Uᵀ * (U * diagonal d * Uᵀ) * U - 1
          = (Uᵀ * U) * diagonal d * (Uᵀ * U) - 1 := by simp only [Matrix.mul_assoc]
        _ = diagonal d - 1 := by rw [G, one_mul, mul_one]
    rw [← q19, q45] at h1
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h1
    linarith
  have heq : 1 - Y⁻¹ = U * diagonal (fun i => 1 - (d i)⁻¹) * Uᵀ := by
    rw [q47]
    calc (1 : Matrix (Fin n) (Fin n) ℝ) - U * diagonal (fun i => (d i)⁻¹) * Uᵀ
        = U * 1 * Uᵀ - U * diagonal (fun i => (d i)⁻¹) * Uᵀ := by rw [mul_one, hU_mul']
      _ = U * (1 - diagonal (fun i => (d i)⁻¹)) * Uᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun i => 1 - (d i)⁻¹) * Uᵀ := by
          congr 2
          ext i j
          by_cases h : i = j <;> simp [h]
  rw [heq]
  have q18 : (diagonal (fun i => 1 - (d i)⁻¹)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ 1 - (d i)⁻¹
    have h1 : 1 ≤ d i := q110 i
    have h2 : (d i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have q51 := q18.conjTranspose_mul_mul_same Uᵀ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using q51

lemma q4 {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {α : ℝ} (hα : (α • 1 - P).PosSemidef) : (α • P⁻¹ - 1).PosSemidef := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hP.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hP.isHermitian.eigenvalues
  have F : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have q12 : P = U * diagonal d * Uᵀ := by
    have h := hP.isHermitian.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, F] using h
  have G : Uᵀ * U = 1 := by
    rw [← F]; exact Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
  have hU_mul' : U * Uᵀ = 1 := by
    rw [← F]; exact Unitary.coe_mul_star_self hP.isHermitian.eigenvectorUnitary
  have q47 := q3 hP
  have q56 : ∀ i, d i ≤ α := by
    intro i
    have h1 : 0 ≤ (Uᵀ i) ⬝ᵥ ((α • 1 - P) *ᵥ (Uᵀ i)) := by
      simpa only [star_trivial] using hα.dotProduct_mulVec_nonneg (Uᵀ i)
    have q19 : (Uᵀ * (α • 1 - P) * U) i i = (Uᵀ i) ⬝ᵥ ((α • 1 - P) *ᵥ (Uᵀ i)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have q45 : Uᵀ * (α • 1 - P) * U = α • 1 - diagonal d := by
      rw [q12, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, G]
      calc α • (1 : Matrix (Fin n) (Fin n) ℝ) - Uᵀ * (U * diagonal d * Uᵀ) * U
          = α • 1 - (Uᵀ * U) * diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = α • 1 - diagonal d := by rw [G, one_mul, mul_one]
    rw [← q19, q45] at h1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h1
    linarith
  have heq : α • P⁻¹ - 1 = U * diagonal (fun i => α * (d i)⁻¹ - 1) * Uᵀ := by
    rw [q47]
    calc α • (U * diagonal (fun i => (d i)⁻¹) * Uᵀ) - (1 : Matrix (Fin n) (Fin n) ℝ)
        = U * (α • diagonal (fun i => (d i)⁻¹)) * Uᵀ - U * 1 * Uᵀ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, hU_mul']
      _ = U * (α • diagonal (fun i => (d i)⁻¹) - 1) * Uᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun i => α * (d i)⁻¹ - 1) * Uᵀ := by
          congr 2
          ext i j
          by_cases h : i = j <;> simp [h]
  rw [heq]
  have q18 : (diagonal (fun i => α * (d i)⁻¹ - 1)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change 0 ≤ α * (d i)⁻¹ - 1
    have q21 : 0 < d i := hP.eigenvalues_pos i
    have hle : d i ≤ α := q56 i
    have h1 : 1 ≤ α * (d i)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div q21]
      exact hle
    linarith
  have q51 := q18.conjTranspose_mul_mul_same Uᵀ
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using q51

lemma q1 {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) {α : ℝ} (hα : 0 ≤ α) (hle : (α • 1 - P).PosSemidef) :
    matrixTwoNorm P ≤ α := by
  unfold matrixTwoNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hα (fun x => ?_)
  let b := hP.isHermitian.eigenvectorBasis
  let d := hP.isHermitian.eigenvalues
  have q56 : ∀ i, d i ≤ α := by
    intro i
    let U : Matrix (Fin n) (Fin n) ℝ := (hP.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have F : star U = Uᵀ := by
      simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have q12 : P = U * diagonal d * Uᵀ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, F] using hP.isHermitian.spectral_theorem
    have G : Uᵀ * U = 1 := by
      rw [← F]; exact Unitary.coe_star_mul_self hP.isHermitian.eigenvectorUnitary
    have h1 : 0 ≤ (Uᵀ i) ⬝ᵥ ((α • 1 - P) *ᵥ (Uᵀ i)) := by
      simpa only [star_trivial] using hle.dotProduct_mulVec_nonneg (Uᵀ i)
    have q19 : (Uᵀ * (α • 1 - P) * U) i i = (Uᵀ i) ⬝ᵥ ((α • 1 - P) *ᵥ (Uᵀ i)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have q45 : Uᵀ * (α • 1 - P) * U = α • 1 - diagonal d := by
      rw [q12, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, G]
      calc α • (1 : Matrix (Fin n) (Fin n) ℝ) - Uᵀ * (U * diagonal d * Uᵀ) * U
          = α • 1 - (Uᵀ * U) * diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = α • 1 - diagonal d := by rw [G, one_mul, mul_one]
    rw [← q19, q45] at h1
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at h1
    linarith
  have hsq : ‖(Matrix.toEuclideanLin P).toContinuousLinearMap x‖ ^ 2 ≤ (α * ‖x‖) ^ 2 := by
    have q69 : ‖Matrix.toEuclideanLin P x‖ ^ 2 = ∑ i, ‖@inner ℝ _ _ (b i) (Matrix.toEuclideanLin P x)‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right (Matrix.toEuclideanLin P x)).symm
    have q73 : ‖x‖ ^ 2 = ∑ i, ‖@inner ℝ _ _ (b i) x‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using (b.sum_sq_norm_inner_right x).symm
    change ‖Matrix.toEuclideanLin P x‖ ^ 2 ≤ (α * ‖x‖) ^ 2
    rw [q69, mul_pow, q73, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have q64 : (Matrix.toEuclideanLin P).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    have heig : Matrix.toEuclideanLin P (b i) = (d i) • b i := by
      ext k
      simpa [Matrix.toEuclideanLin_apply, b, d] using
        congrFun (hP.isHermitian.mulVec_eigenvectorBasis i) k
    have q99 : @inner ℝ _ _ (b i) (Matrix.toEuclideanLin P x) = d i * @inner ℝ _ _ (b i) x := by
      rw [← q64 (b i) x, heig, inner_smul_left]
      simp
    rw [q99, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hd_nn : 0 ≤ d i := hP.eigenvalues_nonneg i
    have q114 : (d i) ^ 2 ≤ α ^ 2 := by nlinarith [q56 i]
    exact mul_le_mul_of_nonneg_right q114 (sq_nonneg _)
  have q31 : 0 ≤ α * ‖x‖ := mul_nonneg hα (norm_nonneg x)
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin P).toContinuousLinearMap x)]

lemma Q {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) : (matrixTwoNorm P • 1 - P).PosSemidef := by
  have q14 : (matrixTwoNorm P • (1 : Matrix (Fin n) (Fin n) ℝ) - P).IsHermitian := by
    ext i j
    have hij : P j i = P i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP.isHermitian.eq i) j
    by_cases h : i = j
    · subst h; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, Matrix.one_apply, h, Ne.symm h, hij]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg q14 fun v => ?_
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have q96 : v ⬝ᵥ v = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [x, dotProduct, sq]
  have q91 : v ⬝ᵥ (P *ᵥ v) = @inner ℝ _ _ x (Matrix.toEuclideanLin P x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, Matrix.toEuclideanLin_apply, dotProduct_comm]
  have hle : v ⬝ᵥ (P *ᵥ v) ≤ matrixTwoNorm P * (v ⬝ᵥ v) := by
    rw [q91, q96]
    calc @inner ℝ _ _ x (Matrix.toEuclideanLin P x)
        ≤ |@inner ℝ _ _ x (Matrix.toEuclideanLin P x)| := le_abs_self _
      _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin P x‖ := abs_real_inner_le_norm x _
      _ ≤ ‖x‖ * (matrixTwoNorm P * ‖x‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg x)
          exact (Matrix.toEuclideanLin P).toContinuousLinearMap.le_opNorm x
      _ = matrixTwoNorm P * ‖x‖ ^ 2 := by ring
  have q104 : v ⬝ᵥ ((matrixTwoNorm P • 1 - P) *ᵥ v) = matrixTwoNorm P * (v ⬝ᵥ v) - v ⬝ᵥ (P *ᵥ v) := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  simpa [star, q104] using sub_nonneg.mpr hle

/-! ### Part 5: Main Hahn–Banach separation proof -/

lemma main_proof :
    ∀ (n : ℕ), 0 < n →
    ∀ (A : Matrix (Fin n) (Fin n) ℝ), IsHurwitz A →
      ∃ (X P : Matrix (Fin n) (Fin n) ℝ),
        X.PosSemidef ∧
        X.trace = 1 ∧
        P.PosSemidef ∧
        A * P + P * A.transpose = -X ∧
        matrixTwoNorm P = 1 / (-2 * A.trace) := by
  intro n hn A hA
  let c : ℝ := -2 * A.trace
  have q13 : 0 < c := by
    have := q9 hn hA
    dsimp [c]; linarith
  let E := Fin n → Fin n → ℝ
  let toE : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] E :=
    { toFun := fun M i j => M i j
      invFun := Matrix.of
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (e A hA).symm.toLinearMap
  have hΦ_apply : ∀ U, Φ U = (e A hA).symm U := fun _ => rfl
  let ΦE : E →L[ℝ] E :=
    ((toE.toLinearMap.comp Φ).comp toE.symm.toLinearMap).toContinuousLinearMap
  have hΦE_apply : ∀ M : Matrix (Fin n) (Fin n) ℝ, ΦE (toE M) = toE (Φ M) := fun _ => rfl
  let PSD : Set E := {Z | (Matrix.of Z).PosSemidef}
  let Δ : Set E := {U | (Matrix.of U).PosSemidef ∧ (Matrix.of U).trace = 1}
  have q28 : Convex ℝ PSD := by
    intro Z₁ hZ₁ Z₂ hZ₂ a b ha hb _
    change (a • Matrix.of Z₁ + b • Matrix.of Z₂).PosSemidef
    exact (hZ₁.smul ha).add (hZ₂.smul hb)
  have q25 : IsClosed PSD := by
    have hEq : PSD = ({Z : E | (Matrix.of Z)ᵀ = Matrix.of Z} ∩
        ⋂ v : Fin n → ℝ, {Z : E | 0 ≤ v ⬝ᵥ ((Matrix.of Z) *ᵥ v)}) := by
      ext Z
      simp only [PSD, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hZ
        exact ⟨by simpa [Matrix.IsHermitian] using hZ.isHermitian,
          fun v => by simpa [star] using hZ.dotProduct_mulVec_nonneg v⟩
      · rintro ⟨hT, hv⟩
        exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (by simpa [Matrix.IsHermitian] using hT) (fun v => by simpa [star] using hv v)
    rw [hEq]
    refine IsClosed.inter ?_ (isClosed_iInter fun v => ?_)
    · have hEqT : {Z : E | (Matrix.of Z)ᵀ = Matrix.of Z} =
          ⋂ i : Fin n, ⋂ j : Fin n, {Z : E | Z j i = Z i j} := by
        ext Z
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h i j; exact congrFun (congrFun h i) j
        · intro h; ext i j; exact h i j
      rw [hEqT]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        ((continuous_apply j).comp (continuous_apply i))
    · have q17 : Continuous (fun Z : E => v ⬝ᵥ ((Matrix.of Z) *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
        fun_prop
      exact isClosed_le continuous_const q17
  have hΔ_conv : Convex ℝ Δ := by
    intro U₁ hU₁ U₂ hU₂ a b ha hb hab
    refine ⟨q28 hU₁.1 hU₂.1 ha hb hab, ?_⟩
    change (a • Matrix.of U₁ + b • Matrix.of U₂).trace = 1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hU₁.2, hU₂.2]
    simp [hab]
  have hΔ_closed : IsClosed Δ := by
    have hEq : Δ = PSD ∩ {U : E | (Matrix.of U).trace = 1} := rfl
    rw [hEq]
    refine q25.inter (isClosed_eq ?_ continuous_const)
    have q17 : Continuous (fun U : E => ∑ i : Fin n, U i i) := by fun_prop
    exact q17
  have hΔ_compact : IsCompact Δ := by
    have q71 : Bornology.IsBounded Δ := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun U hU => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j
      rw [Real.norm_eq_abs]
      let Um : Matrix (Fin n) (Fin n) ℝ := Matrix.of U
      have q63 : ∀ k, 0 ≤ Um k k := fun k => by
        have := hU.1.dotProduct_mulVec_nonneg (Pi.single k 1)
        simpa [Um, star, dotProduct, Matrix.mulVec, Pi.single_apply] using this
      have q33 : ∀ k, Um k k ≤ 1 := fun k => by
        have h1 : Um k k ≤ ∑ l, Um l l :=
          Finset.single_le_sum (fun l _ => q63 l) (Finset.mem_univ k)
        have h2 : ∑ l, Um l l = 1 := hU.2
        linarith
      have q14 : Um j i = Um i j := by
        have hT : Umᵀ = Um := by simpa [Um, Matrix.IsHermitian] using hU.1.isHermitian
        exact congrFun (congrFun hT i) j
      have hplus : 0 ≤ Um i i + Um j j + 2 * Um i j := by
        have h1 := hU.1.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
        have h2 : (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
            (Um *ᵥ (Pi.single i 1 + Pi.single j 1)) = Um i i + Um i j + Um j i + Um j j := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_add_distrib,
            Finset.mul_sum, add_mul, mul_add]
          ring
        have h1' : 0 ≤ (Pi.single i (1 : ℝ) + Pi.single j 1) ⬝ᵥ
            (Um *ᵥ (Pi.single i 1 + Pi.single j 1)) := by simpa only [Um, star_trivial] using h1
        rw [h2, q14] at h1'
        linarith
      have hminus : 0 ≤ Um i i + Um j j - 2 * Um i j := by
        have h1 := hU.1.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
        have h2 : (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
            (Um *ᵥ (Pi.single i 1 - Pi.single j 1)) = Um i i - Um i j - Um j i + Um j j := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_sub_distrib,
            Finset.mul_sum, sub_mul, mul_sub]
          ring
        have h1' : 0 ≤ (Pi.single i (1 : ℝ) - Pi.single j 1) ⬝ᵥ
            (Um *ᵥ (Pi.single i 1 - Pi.single j 1)) := by simpa only [Um, star_trivial] using h1
        rw [h2, q14] at h1'
        linarith
      change |Um i j| ≤ 1
      rw [abs_le]
      constructor <;> linarith [q33 i, q33 j]
    exact Metric.isCompact_of_isClosed_isBounded hΔ_closed q71
  let K : Set E := (ΦE '' Δ) + PSD
  have q88 : Convex ℝ K := (hΔ_conv.linear_image ΦE.toLinearMap).add q28
  have q54 : IsClosed K := q25.add_left_of_isCompact (hΔ_compact.image ΦE.continuous)
  have q36 : toE (c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∈ K := by
    by_contra hnot
    obtain ⟨f, α, hlt, hgt⟩ := geometric_hahn_banach_point_closed q88 q54 hnot
    -- Represent f by a symmetric matrix R
    let R₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => f (toE (Matrix.single j i 1))
    have q109 : ∀ M : Matrix (Fin n) (Fin n) ℝ, f (toE M) = (R₀ * M).trace := by
      intro M
      have hM : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
        ext a b
        simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
      conv_lhs => rw [hM]
      simp only [map_sum, map_smul, smul_eq_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, R₀, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    let R : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ)⁻¹ • (R₀ + R₀ᵀ)
    have q42 : Rᵀ = R := by
      simp [R, Matrix.transpose_smul, Matrix.transpose_add, add_comm]
    have q58 : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = M → f (toE M) = (R * M).trace := by
      intro M hM
      rw [q109 M]
      have h1 : (R₀ᵀ * M).trace = (R₀ * M).trace := by
        calc (R₀ᵀ * M).trace = ((R₀ᵀ * M)ᵀ).trace := (Matrix.trace_transpose _).symm
          _ = (Mᵀ * R₀).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = (M * R₀).trace := by rw [hM]
          _ = (R₀ * M).trace := Matrix.trace_mul_comm M R₀
      simp only [R, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h1,
        smul_eq_mul]
      ring
    have hlt' : c⁻¹ * R.trace < α := by
      have h1 : f (toE (c⁻¹ • 1)) = (R * (c⁻¹ • 1)).trace :=
        q58 _ (by simp)
      rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at hlt
      exact hlt
    have hgt' : ∀ U : Matrix (Fin n) (Fin n) ℝ, U.PosSemidef ∧ U.trace = 1 →
        ∀ Z : Matrix (Fin n) (Fin n) ℝ, Z.PosSemidef →
        α < (R * Φ U).trace + (R * Z).trace := by
      intro U hU Z hZ
      have q115 : toE (Φ U + Z) ∈ K := by
        have h1 : toE (Φ U + Z) = ΦE (toE U) + toE Z := rfl
        rw [h1]
        exact Set.add_mem_add (Set.mem_image_of_mem ΦE hU) hZ
      have q106 : (Φ U + Z)ᵀ = Φ U + Z := by
        rw [Matrix.transpose_add]
        have q32 : Uᵀ = U := by simpa [Matrix.IsHermitian] using hU.1.isHermitian
        have q116 : Zᵀ = Z := by simpa [Matrix.IsHermitian] using hZ.isHermitian
        rw [hΦ_apply, y hA q32, q116]
      have h1 := hgt (toE (Φ U + Z)) q115
      rw [q58 _ q106, Matrix.mul_add, Matrix.trace_add] at h1
      exact h1
    -- Pick a witness U₀
    let U₀ : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ)⁻¹) • 1
    have hU₀ : U₀.PosSemidef ∧ U₀.trace = 1 := by
      refine ⟨Matrix.PosSemidef.one.smul (by positivity), ?_⟩
      simp [U₀, Matrix.trace_smul, Matrix.trace_one, Finset.card_univ, Fintype.card_fin,
        inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0)]
    -- R is PosSemidef
    have q59 : R.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by simpa [Matrix.IsHermitian] using q42) fun v => ?_
      let Zv : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec v v
      have hZv : Zv.PosSemidef := by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
        · ext i j; simp [Zv, Matrix.vecMulVec_apply, mul_comm]
        · have h1 : w ⬝ᵥ (Zv *ᵥ w) = (w ⬝ᵥ v) ^ 2 := by
            simp [Zv, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          simpa [star, h1] using sq_nonneg (w ⬝ᵥ v)
      have q94 : (R * Zv).trace = v ⬝ᵥ (R *ᵥ v) := by
        simp [Zv, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : R j i = R i j := congrFun (congrFun q42 i) j
        rw [hij]
        ring
      have hnn : 0 ≤ v ⬝ᵥ (R *ᵥ v) := by
        by_contra hneg
        push Not at hneg
        let b := (R * Φ U₀).trace
        let t := (|b| + |α| + 1) / (-(v ⬝ᵥ (R *ᵥ v)))
        have ht : 0 ≤ t := div_nonneg (by positivity) (by linarith)
        have q82 := hgt' U₀ hU₀ (t • Zv) (hZv.smul ht)
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, q94] at q82
        have q29 : t * (v ⬝ᵥ (R *ᵥ v)) = -(|b| + |α| + 1) := by
          dsimp [t]
          have hne : v ⬝ᵥ (R *ᵥ v) ≠ 0 := ne_of_lt hneg
          field_simp
        rw [q29] at q82
        have q105 : b ≤ |b| := le_abs_self b
        have hα_le : -α ≤ |α| := neg_le_abs α
        dsimp [b] at q105
        linarith
      simpa [star] using hnn
    -- α > 0
    have q65 : 0 ≤ R.trace := by
      have h1 : (R * 1).trace = R.trace := by simp
      rw [← h1]
      exact D q59 Matrix.PosSemidef.one
    have hα_pos : 0 < α := lt_of_le_of_lt (mul_nonneg (inv_nonneg.mpr (le_of_lt q13)) q65) hlt'
    -- Define Y = (lyapEquiv Aᵀ).symm R
    let Y := (e Aᵀ (o hA)).symm R
    have q107 : -(Aᵀ * Y + Y * A) = R := by
      have h1 := (e Aᵀ (o hA)).apply_symm_apply R
      change -(Aᵀ * Y + Y * Aᵀᵀ) = R at h1
      simpa [Matrix.transpose_transpose] using h1
    have q60 : Yᵀ = Y := y (o hA) q42
    -- Every unit vector v satisfies α < v ⬝ᵥ (Y *ᵥ v)
    have q74 : ∀ v : Fin n → ℝ, v ⬝ᵥ v = 1 → α < v ⬝ᵥ (Y *ᵥ v) := by
      intro v hv
      let Uv : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec v v
      have hUv : Uv.PosSemidef ∧ Uv.trace = 1 := by
        refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_, ?_⟩
        · ext i j; simp [Uv, Matrix.vecMulVec_apply, mul_comm]
        · have h1 : w ⬝ᵥ (Uv *ᵥ w) = (w ⬝ᵥ v) ^ 2 := by
            simp [Uv, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
          simpa [star, h1] using sq_nonneg (w ⬝ᵥ v)
        · simpa [Uv, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct] using hv
      have h1 := hgt' Uv hUv 0 Matrix.PosSemidef.zero
      rw [Matrix.mul_zero, Matrix.trace_zero, add_zero, hΦ_apply,
        q8 hA R Uv] at h1
      have htr : (Y * Uv).trace = v ⬝ᵥ (Y *ᵥ v) := by
        simp [Uv, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
          dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : Y j i = Y i j := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun q60 i) j
        rw [hij]
        ring
      rwa [htr] at h1
    -- Scale by α⁻¹: Ỹ = α⁻¹ • Y, R̃ = α⁻¹ • R
    let Yt := α⁻¹ • Y
    let Rt := α⁻¹ • R
    have q48 : Yt.IsHermitian := by
      simpa [Matrix.IsHermitian, Yt, Matrix.transpose_smul] using congrArg (α⁻¹ • ·) q60
    have q26 : Yt.PosDef := by
      rw [z q48]
      intro v hv
      have h1 := q74 v hv
      have h2 : v ⬝ᵥ (Yt *ᵥ v) = α⁻¹ * (v ⬝ᵥ (Y *ᵥ v)) := by
        simp [Yt, Matrix.smul_mulVec, dotProduct_smul]
      rw [h2]
      exact mul_pos (inv_pos.mpr hα_pos) (lt_trans hα_pos h1)
    have q44 : (Yt - 1).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (q48.sub Matrix.isHermitian_one) fun v => ?_
      by_cases hv0 : v = 0
      · subst hv0; simp
      · have q5 : 0 < v ⬝ᵥ v := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
          have h1 : (v i) ^ 2 ≤ ∑ j, (v j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
          have h2 : v ⬝ᵥ v = ∑ j, (v j) ^ 2 := by simp [dotProduct, sq]
          linarith [sq_pos_of_ne_zero hi]
        let r := Real.sqrt (v ⬝ᵥ v)
        have hr : 0 < r := Real.sqrt_pos.mpr q5
        let u := r⁻¹ • v
        have hu : u ⬝ᵥ u = 1 := by
          simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          have hrr : r * r = v ⬝ᵥ v := Real.mul_self_sqrt (le_of_lt q5)
          rw [← hrr]
          field_simp [ne_of_gt hr]
        have h1 : 1 < u ⬝ᵥ (Yt *ᵥ u) := by
          have h2 := q74 u hu
          have h3 : u ⬝ᵥ (Yt *ᵥ u) = α⁻¹ * (u ⬝ᵥ (Y *ᵥ u)) := by
            simp [Yt, Matrix.smul_mulVec, dotProduct_smul]
          rw [h3]
          calc 1 = α⁻¹ * α := (inv_mul_cancel₀ (ne_of_gt hα_pos)).symm
            _ < α⁻¹ * (u ⬝ᵥ (Y *ᵥ u)) := mul_lt_mul_of_pos_left h2 (inv_pos.mpr hα_pos)
        have h4 : 0 ≤ u ⬝ᵥ ((Yt - 1) *ᵥ u) := by
          simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hu]
          linarith
        have h5 : v ⬝ᵥ ((Yt - 1) *ᵥ v) = r ^ 2 * (u ⬝ᵥ ((Yt - 1) *ᵥ u)) := by
          simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          have hrr : r ^ 2 * (r⁻¹ * r⁻¹) = 1 := by
            field_simp [ne_of_gt hr]
          calc v ⬝ᵥ ((Yt - 1) *ᵥ v)
              = 1 * (v ⬝ᵥ ((Yt - 1) *ᵥ v)) := (one_mul _).symm
            _ = (r ^ 2 * (r⁻¹ * r⁻¹)) * (v ⬝ᵥ ((Yt - 1) *ᵥ v)) := by rw [hrr]
            _ = r ^ 2 * (r⁻¹ * (r⁻¹ * (v ⬝ᵥ ((Yt - 1) *ᵥ v)))) := by ring
        simpa [star, h5] using mul_nonneg (sq_nonneg r) h4
    have q86 : Rt.PosSemidef := q59.smul (inv_nonneg.mpr (le_of_lt hα_pos))
    have q93 : -(Aᵀ * Yt + Yt * A) = Rt := by
      simp only [Yt, Rt, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← smul_neg, q107]
    have hRt_tr_lt : Rt.trace < c := by
      rw [Matrix.trace_smul, smul_eq_mul]
      have h1 : R.trace < α * c := by
        have := (mul_lt_mul_of_pos_left hlt' q13)
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt q13), one_mul] at this
        linarith
      calc α⁻¹ * R.trace < α⁻¹ * (α * c) := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hα_pos)
        _ = c := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα_pos), one_mul]
    -- Contradiction via trace((1 - Yt⁻¹) * Rt) >= 0
    have q40 : 0 ≤ ((1 - Yt⁻¹) * Rt).trace :=
      D (q10 q26 q44) q86
    have q16 : IsUnit Yt.det := isUnit_iff_ne_zero.mpr q26.det_pos.ne'
    have q37 : Yt⁻¹ * Yt = 1 := Matrix.nonsing_inv_mul Yt q16
    have q39 : Yt * Yt⁻¹ = 1 := Matrix.mul_nonsing_inv Yt q16
    have q83 : (Yt⁻¹ * Rt).trace = c := by
      rw [← q93, Matrix.mul_neg, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add]
      rw [← Matrix.mul_assoc Yt⁻¹ Yt A, q37, one_mul]
      rw [← Matrix.mul_assoc Yt⁻¹ Aᵀ Yt, Matrix.trace_mul_cycle Yt⁻¹ Aᵀ Yt, q39,
        Matrix.one_mul, Matrix.trace_transpose]
      dsimp [c]; ring
    rw [Matrix.sub_mul, one_mul, Matrix.trace_sub, q83] at q40
    linarith
  -- Extract X ∈ Δ and Z ∈ PSD with Φ X + Z = c⁻¹ • 1
  rcases Set.mem_add.mp q36 with ⟨_, ⟨U, hU, rfl⟩, Z, hZ, q84⟩
  let X : Matrix (Fin n) (Fin n) ℝ := Matrix.of U
  let Zm : Matrix (Fin n) (Fin n) ℝ := Matrix.of Z
  have hX : X.PosSemidef ∧ X.trace = 1 := hU
  have hZm : Zm.PosSemidef := hZ
  have q117 : Φ X + Zm = c⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    exact congrFun (congrFun q84 i) j
  let P := Φ X
  have q27 : P.PosSemidef := q6 hn hA hX.1
  have q53 : A * P + P * Aᵀ = -X := by
    have h1 : m A P = X := (e A hA).apply_symm_apply X
    dsimp [m] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have q66 : matrixTwoNorm P ≤ c⁻¹ := by
    have q79 : c⁻¹ • 1 - P = Zm := (eq_sub_of_add_eq' q117).symm
    exact q1 q27 (inv_nonneg.mpr (le_of_lt q13)) (by rw [q79]; exact hZm)
  have q62 : c⁻¹ ≤ matrixTwoNorm P := by
    by_contra hlt
    push Not at hlt
    let P₀ := Φ 1
    have hP₀_posDef : P₀.PosDef := J hn hA Matrix.PosDef.one
    have hgap : 0 < 1 - c * matrixTwoNorm P := by
      have h1 : c * matrixTwoNorm P < c * c⁻¹ := mul_lt_mul_of_pos_left hlt q13
      rw [mul_inv_cancel₀ (ne_of_gt q13)] at h1
      linarith
    let ε := (1 - c * matrixTwoNorm P) / (2 * (c * matrixTwoNorm P₀ + 1))
    have hε_pos : 0 < ε := by
      have : 0 ≤ matrixTwoNorm P₀ := norm_nonneg _
      positivity
    let Pε := P + ε • P₀
    let Xε := X + ε • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hPε_posDef : Pε.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (q27.isHermitian.add (hP₀_posDef.posSemidef.smul (le_of_lt hε_pos)).isHermitian) fun v hv => ?_
      have h1 : 0 ≤ v ⬝ᵥ (P *ᵥ v) := by simpa [star] using q27.dotProduct_mulVec_nonneg v
      have h2 : 0 < v ⬝ᵥ (P₀ *ᵥ v) := by simpa [star] using hP₀_posDef.dotProduct_mulVec_pos hv
      have h3 : v ⬝ᵥ (Pε *ᵥ v) = v ⬝ᵥ (P *ᵥ v) + ε * (v ⬝ᵥ (P₀ *ᵥ v)) := by
        simp [Pε, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
      simpa [star, h3] using add_pos_of_nonneg_of_pos h1 (mul_pos hε_pos h2)
    have hXε_psd : Xε.PosSemidef := hX.1.add (Matrix.PosSemidef.one.smul (le_of_lt hε_pos))
    have hlyap_ε : -(A * Pε + Pε * Aᵀ) = Xε := by
      have h1 : m A P₀ = 1 := (e A hA).apply_symm_apply 1
      have h2 : m A P = X := (e A hA).apply_symm_apply X
      have h3 : m A Pε = Xε := by
        dsimp [Pε, Xε]
        rw [map_add, map_smul, h2, h1]
      exact h3
    have hPε_det_unit : IsUnit Pε.det := isUnit_iff_ne_zero.mpr hPε_posDef.det_pos.ne'
    have hPε_inv_mul : Pε⁻¹ * Pε = 1 := Matrix.nonsing_inv_mul Pε hPε_det_unit
    have hPε_mul_inv : Pε * Pε⁻¹ = 1 := Matrix.mul_nonsing_inv Pε hPε_det_unit
    have htr_Pε : (Pε⁻¹ * Xε).trace = c := by
      rw [← hlyap_ε, Matrix.mul_neg, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add]
      rw [← Matrix.mul_assoc Pε⁻¹ Pε Aᵀ, hPε_inv_mul, one_mul, Matrix.trace_transpose]
      rw [← Matrix.mul_assoc Pε⁻¹ A Pε, Matrix.trace_mul_cycle Pε⁻¹ A Pε, hPε_mul_inv, one_mul]
      dsimp [c]; ring
    have q40 : 0 ≤ ((matrixTwoNorm Pε • Pε⁻¹ - 1) * Xε).trace :=
      D
        (q4 hPε_posDef
          (Q hPε_posDef.posSemidef))
        hXε_psd
    rw [Matrix.sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, htr_Pε] at q40
    have hXε_tr : 1 ≤ Xε.trace := by
      simp only [Xε, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hX.2,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have : 0 ≤ ε * (n : ℝ) := by positivity
      linarith
    have htri : matrixTwoNorm Pε ≤ matrixTwoNorm P + ε * matrixTwoNorm P₀ := by
      unfold matrixTwoNorm
      have hlin : (Matrix.toEuclideanLin Pε).toContinuousLinearMap =
          (Matrix.toEuclideanLin P).toContinuousLinearMap +
            ε • (Matrix.toEuclideanLin P₀).toContinuousLinearMap := by
        ext x i
        simp [Pε, Matrix.toEuclideanLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [hlin]
      calc ‖(Matrix.toEuclideanLin P).toContinuousLinearMap +
            ε • (Matrix.toEuclideanLin P₀).toContinuousLinearMap‖
          ≤ ‖(Matrix.toEuclideanLin P).toContinuousLinearMap‖ +
            ‖ε • (Matrix.toEuclideanLin P₀).toContinuousLinearMap‖ := norm_add_le _ _
        _ = ‖(Matrix.toEuclideanLin P).toContinuousLinearMap‖ +
            ε * ‖(Matrix.toEuclideanLin P₀).toContinuousLinearMap‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have q57 : c * matrixTwoNorm Pε ≤ c * matrixTwoNorm P + c * (ε * matrixTwoNorm P₀) := by
      nlinarith
    have hε_small : c * (ε * matrixTwoNorm P₀) < 1 - c * matrixTwoNorm P := by
      dsimp [ε]
      have hnn : 0 ≤ c * matrixTwoNorm P₀ := mul_nonneg (le_of_lt q13) (norm_nonneg _)
      have q24 : 0 < 2 * (c * matrixTwoNorm P₀ + 1) := by linarith
      have h1 : c * ((1 - c * matrixTwoNorm P) / (2 * (c * matrixTwoNorm P₀ + 1)) * matrixTwoNorm P₀) =
          (1 - c * matrixTwoNorm P) * (c * matrixTwoNorm P₀) / (2 * (c * matrixTwoNorm P₀ + 1)) := by ring
      rw [h1, div_lt_iff₀ q24]
      nlinarith
    linarith
  have q68 : matrixTwoNorm P = 1 / (-2 * A.trace) := by
    rw [one_div]
    exact le_antisymm q66 q62
  exact ⟨X, P, hX.1, hX.2, q27, q53, q68⟩

end OMA.S_mse_2922967_Proof

theorem OMA.solution : type_of% @OMA.S_mse_2922967.main :=
  OMA.S_mse_2922967_Proof.main_proof
