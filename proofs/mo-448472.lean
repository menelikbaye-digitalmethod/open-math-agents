import OMAStatements.S_mo_448472

namespace OMA.S_mo_448472

open Matrix

theorem det_sq_ge {n : ℕ} (hn : 1 ≤ n) (m : Matrix (Fin n) (Fin n) ℝ) (hm : IsSignMatrix m)
    (hdet : m.det ≠ 0) : (4 : ℝ) ^ (n - 1) ≤ m.det ^ 2 := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    let P : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      fun i j => if i = j then 1 else if j = 0 then -1 else 0
    let d : Fin (k + 1) → ℝ := fun i => if i = 0 then 1 else 2
    let Kz : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
      fun i j =>
        if i = 0 then (if m 0 j = 1 then 1 else -1)
        else (if m i j = m 0 j then 0 else if m i j = 1 then 1 else -1)
    have hP_lt : P.IsLowerTriangular := by
      intro i j hij
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      have hij_ne : i ≠ j := ne_of_lt hij'
      have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij')
      simp [P, hij_ne, hj0]
    have hP_det : P.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular P hP_lt]
      simp [P]
    have hPm : P * m = diagonal d * (Int.castRingHom ℝ).mapMatrix Kz := by
      ext i j
      rw [Matrix.mul_apply, Matrix.diagonal_mul]
      change (∑ l : Fin (k + 1), P i l * m l j) = d i * (Kz i j : ℝ)
      refine Fin.cases ?_ ?_ i
      · rw [Fin.sum_univ_succ]
        have hP0 : ∀ l : Fin k, P 0 l.succ = 0 := fun l => by
          simp [P, Fin.succ_ne_zero, (Fin.succ_ne_zero l).symm]
        simp only [hP0, zero_mul, Finset.sum_const_zero, add_zero]
        have hP00 : P 0 0 = 1 := by simp [P]
        rw [hP00, one_mul]
        rcases hm 0 j with h | h <;> simp [d, Kz, h]
      · intro i'
        rw [Fin.sum_univ_succ]
        have hPi0 : P i'.succ 0 = -1 := by
          simp [P, Fin.succ_ne_zero]
        have hPis : ∀ l : Fin k, P i'.succ l.succ = if i' = l then 1 else 0 := fun l => by
          by_cases h : i' = l
          · subst h; simp [P]
          · have hne : i'.succ ≠ l.succ := fun h' => h (Fin.succ_inj.mp h')
            simp [P, h, hne, Fin.succ_ne_zero]
        simp only [hPi0, hPis, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        rcases hm i'.succ j with h1 | h1 <;> rcases hm 0 j with h2 | h2 <;>
          simp [d, Kz, h1, h2, Fin.succ_ne_zero]
        all_goals norm_num
    have hd_det : (diagonal d).det = (2 : ℝ) ^ k := by
      rw [Matrix.det_diagonal, Fin.prod_univ_succ]
      have hd0 : d 0 = 1 := by simp [d]
      have hds : ∀ i : Fin k, d i.succ = 2 := fun i => by simp [d, Fin.succ_ne_zero]
      simp [hd0, hds]
    have hdet_eq : m.det = (2 : ℝ) ^ k * (Kz.det : ℝ) := by
      have h := congr_arg Matrix.det hPm
      rw [Matrix.det_mul, hP_det, one_mul, Matrix.det_mul, hd_det, ← RingHom.map_det] at h
      simpa using h
    have hK_ne : Kz.det ≠ 0 := by
      intro h0
      apply hdet
      rw [hdet_eq, h0]
      simp
    have hK_sq_int : (1 : ℤ) ≤ Kz.det ^ 2 := by
      have hcases : Kz.det ≤ -1 ∨ 1 ≤ Kz.det := by omega
      rcases hcases with h | h <;> nlinarith
    have hK_sq : (1 : ℝ) ≤ (Kz.det : ℝ) ^ 2 := by
      exact_mod_cast hK_sq_int
    have hm_sq : m.det ^ 2 = (4 : ℝ) ^ k * (Kz.det : ℝ) ^ 2 := by
      rw [hdet_eq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [hm_sq]
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
    nlinarith

lemma amgm_prod_le_sum_div_pow {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i, z i) ≤ ((∑ i, z i) / (n : ℝ)) ^ n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (n : ℝ)⁻¹) z
    (fun _ _ => by positivity)
    (by simp [hn_pos.ne'])
    (fun i _ => hz i)
  have h_pow : (∏ i : Fin n, z i ^ (n : ℝ)⁻¹) ^ n ≤ (∑ i : Fin n, (n : ℝ)⁻¹ * z i) ^ n :=
    pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _) h_amgm n
  have h_lhs : (∏ i : Fin n, z i ^ (n : ℝ)⁻¹) ^ n = ∏ i : Fin n, z i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hz i), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  have h_rhs : ∑ i : Fin n, (n : ℝ)⁻¹ * z i = (∑ i : Fin n, z i) / (n : ℝ) := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rwa [h_lhs, h_rhs] at h_pow

theorem det_sq_mul_le {n : ℕ} (hn : 1 ≤ n) (m : Matrix (Fin n) (Fin n) ℝ) (hm : IsSignMatrix m)
    (hdet : m.det ≠ 0) :
    m.det ^ 2 * (1 + (m⁻¹ *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ (m⁻¹ *ᵥ fun _ => (1 : ℝ))) ≤
      ((n : ℝ) + 1) ^ n := by
  let e : Fin n → ℝ := fun _ => (1 : ℝ)
  let G : Matrix (Fin n) (Fin n) ℝ := m * mᵀ + replicateCol Unit e * replicateRow Unit e
  have h_mmT_det : (m * mᵀ).det = m.det ^ 2 := by
    rw [det_mul, det_transpose, sq]
  have h_unit : IsUnit (m * mᵀ).det := by
    rw [h_mmT_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hdet)
  have h_det_G : G.det = m.det ^ 2 * (1 + (m⁻¹ *ᵥ e) ⬝ᵥ (m⁻¹ *ᵥ e)) := by
    have h1 := det_add_replicateCol_mul_replicateRow (ι := Unit) h_unit e e
    change G.det = _ at h1
    rw [h1, h_mmT_det]
    congr 1
    rw [det_unique]
    simp only [Matrix.mul_assoc]
    change 1 + e ⬝ᵥ ((m * mᵀ)⁻¹ *ᵥ e) = 1 + (m⁻¹ *ᵥ e) ⬝ᵥ (m⁻¹ *ᵥ e)
    congr 1
    rw [Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
  have hG_psd : G.PosSemidef := by
    have h1 : (m * mᵀ).PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose m
    have h2 : (replicateCol Unit e * replicateRow Unit e).PosSemidef := by
      have h_eq : replicateRow Unit e = (replicateCol Unit e)ᴴ := by
        ext i j
        simp
      rw [h_eq]
      exact posSemidef_self_mul_conjTranspose (replicateCol Unit e)
    exact h1.add h2
  have h_trace_G : G.trace = (n : ℝ) * ((n : ℝ) + 1) := by
    have h_tr1 : (m * mᵀ).trace = (n : ℝ) * (n : ℝ) := by
      simp only [trace, diag_apply, mul_apply, transpose_apply]
      have h_sq : ∀ i j : Fin n, m i j * m i j = 1 := fun i j => by
        rcases hm i j with h | h <;> simp [h]
      simp [h_sq]
    have h_tr2 : (replicateCol Unit e * replicateRow Unit e).trace = (n : ℝ) := by
      rw [trace_replicateCol_mul_replicateRow]
      simp [e, dotProduct]
    rw [trace_add, h_tr1, h_tr2]
    ring
  have h_det_eig : G.det = ∏ i : Fin n, hG_psd.isHermitian.eigenvalues i :=
    hG_psd.isHermitian.det_eq_prod_eigenvalues
  have h_trace_eig : G.trace = ∑ i : Fin n, hG_psd.isHermitian.eigenvalues i :=
    hG_psd.isHermitian.trace_eq_sum_eigenvalues
  have h_amgm := amgm_prod_le_sum_div_pow hn hG_psd.isHermitian.eigenvalues
    (fun i => hG_psd.eigenvalues_nonneg i)
  rw [← h_det_eig, ← h_trace_eig, h_det_G, h_trace_G] at h_amgm
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rwa [mul_div_cancel_left₀ _ hn_ne] at h_amgm

private lemma vertex_neg {n : ℕ} (s : Fin n → Bool) :
    vertex (fun i => !s i) = -vertex s := by
  ext i
  cases h : s i <;> simp [vertex, h]

private lemma vertex_single_eq {n : ℕ} (j : Fin n) :
    (1 / 2 : ℝ) • (vertex (fun _ => true) - vertex (fun i => decide (i ≠ j))) =
      Pi.single j (1 : ℝ) := by
  ext i
  by_cases hi : i = j
  · simp [vertex, hi]
    norm_num
  · simp [vertex, hi]

private lemma vertex_pos_span_eq_top {n : ℕ} (a : Fin n → ℝ) (ha : Avoids a) :
    Submodule.span ℝ (vertex '' {s : Fin n → Bool | 0 < a ⬝ᵥ vertex s}) = ⊤ := by
  set S : Submodule ℝ (Fin n → ℝ) :=
    Submodule.span ℝ (vertex '' {s : Fin n → Bool | 0 < a ⬝ᵥ vertex s})
  have hmem : ∀ s : Fin n → Bool, vertex s ∈ S := by
    intro s
    rcases lt_or_gt_of_ne (ha s) with hs | hs
    · have hpos : 0 < a ⬝ᵥ vertex (fun i => !s i) := by
        rw [vertex_neg, dotProduct_neg]
        linarith
      have hneg_mem : -vertex s ∈ S := by
        rw [← vertex_neg]
        exact Submodule.subset_span ⟨fun i => !s i, hpos, rfl⟩
      simpa using S.neg_mem hneg_mem
    · exact Submodule.subset_span ⟨s, hs, rfl⟩
  have hsingle : ∀ j : Fin n, Pi.single j (1 : ℝ) ∈ S := by
    intro j
    rw [← vertex_single_eq j]
    exact S.smul_mem (1 / 2 : ℝ) (S.sub_mem (hmem _) (hmem _))
  rw [Submodule.eq_top_iff']
  intro v
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  exact S.sum_mem fun j _ => S.smul_mem (v j) (hsingle j)

private lemma vertex_pos_nonempty {n : ℕ} (a : Fin n → ℝ) (ha : Avoids a) :
    ∃ s : Fin n → Bool, 0 < a ⬝ᵥ vertex s := by
  let s₀ : Fin n → Bool := fun _ => true
  rcases lt_or_gt_of_ne (ha s₀) with hs | hs
  · refine ⟨fun i => !s₀ i, ?_⟩
    rw [vertex_neg, dotProduct_neg]
    linarith
  · exact ⟨s₀, hs⟩

private lemma vertex_feasible_nonempty {n : ℕ} (a : Fin n → ℝ) (ha : Avoids a) :
    ∃ w : Fin n → ℝ, ∀ s : Fin n → Bool, 0 < a ⬝ᵥ vertex s → 1 ≤ w ⬝ᵥ vertex s := by
  classical
  let posFin : Finset (Fin n → Bool) := Finset.univ.filter (fun s => 0 < a ⬝ᵥ vertex s)
  have hne : posFin.Nonempty := by
    obtain ⟨s₀, hs₀⟩ := vertex_pos_nonempty a ha
    exact ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
  obtain ⟨s_min, hs_min_mem, hs_min_le⟩ := posFin.exists_min_image (fun s => a ⬝ᵥ vertex s) hne
  have hm_pos : 0 < a ⬝ᵥ vertex s_min := (Finset.mem_filter.mp hs_min_mem).2
  refine ⟨(a ⬝ᵥ vertex s_min)⁻¹ • a, ?_⟩
  intro s hs
  have hs_mem : s ∈ posFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  have hle := hs_min_le s hs_mem
  rw [smul_dotProduct, smul_eq_mul]
  calc
    (1 : ℝ) = (a ⬝ᵥ vertex s_min)⁻¹ * (a ⬝ᵥ vertex s_min) :=
      (inv_mul_cancel₀ (ne_of_gt hm_pos)).symm
    _ ≤ (a ⬝ᵥ vertex s_min)⁻¹ * (a ⬝ᵥ vertex s) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (le_of_lt hm_pos))

private def vertex_active {n : ℕ} (a w : Fin n → ℝ) : Set (Fin n → Bool) :=
  {s | 0 < a ⬝ᵥ vertex s ∧ w ⬝ᵥ vertex s = 1}

private def vertex_activeSpan {n : ℕ} (a w : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (vertex '' vertex_active a w)

private lemma vertex_of_activeSpan_eq_top {n : ℕ} (a w : Fin n → ℝ)
    (hw : ∀ s, 0 < a ⬝ᵥ vertex s → 1 ≤ w ⬝ᵥ vertex s)
    (htop : vertex_activeSpan a w = ⊤) :
    ∃ B : Fin n → Fin n → Bool, (Matrix.of fun i => vertex (B i)).det ≠ 0 ∧
      ∀ s, 0 < a ⬝ᵥ vertex s →
        1 ≤ ((Matrix.of fun i => vertex (B i))⁻¹ *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ vertex s := by
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent ℝ (vertex '' vertex_active a w)
  have hb_top : Submodule.span ℝ b = ⊤ := by
    rw [hb_span]
    exact htop
  have hb_fin : b.Finite := (Set.Finite.image vertex (Set.toFinite _)).subset hb_sub
  let : Fintype b := hb_fin.fintype
  let basis : Module.Basis b ℝ (Fin n → ℝ) :=
    Module.Basis.mk hb_li (by rw [Subtype.range_coe]; exact hb_top.ge)
  have hcard : Fintype.card (Fin n) = Fintype.card b := by
    have hfr := Module.finrank_eq_card_basis basis
    rw [Module.finrank_fin_fun] at hfr
    rw [Fintype.card_fin]
    exact hfr
  let e : Fin n ≃ b := Fintype.equivOfCardEq hcard
  have hex : ∀ i : Fin n, ∃ s ∈ vertex_active a w, vertex s = (e i).1 :=
    fun i => hb_sub (e i).2
  let B : Fin n → Fin n → Bool := fun i => Classical.choose (hex i)
  have hB_act : ∀ i : Fin n, B i ∈ vertex_active a w :=
    fun i => (Classical.choose_spec (hex i)).1
  have hB_eq : ∀ i : Fin n, vertex (B i) = (e i).1 :=
    fun i => (Classical.choose_spec (hex i)).2
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i => vertex (B i)
  have hM_li : LinearIndependent ℝ M.row := by
    have hrow : M.row = Subtype.val ∘ e := by
      ext i j
      simp [M, hB_eq]
    rw [hrow]
    exact hb_li.comp e e.injective
  have hM_unit : IsUnit M := (Matrix.linearIndependent_rows_iff_isUnit).mp hM_li
  have hdet_unit : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hM_mul : M *ᵥ w = fun _ => (1 : ℝ) := by
    ext i
    change vertex (B i) ⬝ᵥ w = 1
    rw [dotProduct_comm]
    exact (hB_act i).2
  have hMinv : M⁻¹ *ᵥ (fun _ => (1 : ℝ)) = w := by
    rw [← hM_mul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet_unit, Matrix.one_mulVec]
  refine ⟨B, hdet_unit.ne_zero, ?_⟩
  intro s hs
  change (M⁻¹ *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ vertex s ≥ 1
  rw [hMinv]
  exact hw s hs

private lemma vertex_step {n : ℕ} (a : Fin n → ℝ) (ha : Avoids a) (w : Fin n → ℝ)
    (hw : ∀ s, 0 < a ⬝ᵥ vertex s → 1 ≤ w ⬝ᵥ vertex s)
    (hlt : vertex_activeSpan a w < ⊤) :
    ∃ w' : Fin n → ℝ, (∀ s, 0 < a ⬝ᵥ vertex s → 1 ≤ w' ⬝ᵥ vertex s) ∧
      vertex_activeSpan a w < vertex_activeSpan a w' := by
  classical
  obtain ⟨f, hf_ne, hf_ker⟩ := Submodule.exists_le_ker_of_lt_top (vertex_activeSpan a w) hlt
  have hs0_ex : ∃ s₀ : Fin n → Bool, 0 < a ⬝ᵥ vertex s₀ ∧ f (vertex s₀) ≠ 0 := by
    by_contra! hzero
    have hspan_ker :
        Submodule.span ℝ (vertex '' {s : Fin n → Bool | 0 < a ⬝ᵥ vertex s}) ≤
          LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro v ⟨s, hs, rfl⟩
      exact hzero s hs
    rw [vertex_pos_span_eq_top a ha] at hspan_ker
    apply hf_ne
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ LinearMap.ker f := hspan_ker Submodule.mem_top
    simpa using hv
  obtain ⟨s₀, hs0_pos, hs0_ne⟩ := hs0_ex
  let g : (Fin n → ℝ) →ₗ[ℝ] ℝ := if f (vertex s₀) < 0 then f else -f
  have hg_zero : ∀ x ∈ vertex_activeSpan a w, g x = 0 := by
    intro x hx
    have hfx : f x = 0 := hf_ker hx
    by_cases hneg : f (vertex s₀) < 0 <;> simp [g, hneg, hfx]
  have hg_s0 : g (vertex s₀) < 0 := by
    by_cases hneg : f (vertex s₀) < 0
    · simp [g, hneg]
    · have hpos : 0 < f (vertex s₀) := lt_of_le_of_ne (not_lt.mp hneg) hs0_ne.symm
      simp [g, hneg, hpos]
  let d : Fin n → ℝ := fun j => g (Pi.single j (1 : ℝ))
  have hg_dot : ∀ v : Fin n → ℝ, g v = d ⬝ᵥ v := by
    intro v
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp [d, dotProduct, mul_comm]
  let negFin : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun s => 0 < a ⬝ᵥ vertex s ∧ d ⬝ᵥ vertex s < 0)
  have hneg_ne : negFin.Nonempty := by
    refine ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_pos, ?_⟩⟩
    rw [← hg_dot]
    exact hg_s0
  let step : (Fin n → Bool) → ℝ := fun s => (w ⬝ᵥ vertex s - 1) / (-(d ⬝ᵥ vertex s))
  obtain ⟨s_star, hs_star_mem, hs_star_min⟩ := negFin.exists_min_image step hneg_ne
  have hs_star_pos : 0 < a ⬝ᵥ vertex s_star := (Finset.mem_filter.mp hs_star_mem).2.1
  have hs_star_neg : d ⬝ᵥ vertex s_star < 0 := (Finset.mem_filter.mp hs_star_mem).2.2
  let t : ℝ := step s_star
  have ht_nonneg : 0 ≤ t := by
    apply div_nonneg
    · linarith [hw s_star hs_star_pos]
    · linarith
  let w' : Fin n → ℝ := w + t • d
  refine ⟨w', ?_, ?_⟩
  · intro s hs
    have hdot : w' ⬝ᵥ vertex s = w ⬝ᵥ vertex s + t * (d ⬝ᵥ vertex s) := by
      simp [w', add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hdot]
    by_cases hds : d ⬝ᵥ vertex s < 0
    · have hs_mem : s ∈ negFin := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hds⟩
      have hle : t ≤ step s := hs_star_min s hs_mem
      have hneg_pos : 0 < -(d ⬝ᵥ vertex s) := by linarith
      have hmul : t * (-(d ⬝ᵥ vertex s)) ≤ w ⬝ᵥ vertex s - 1 :=
        (le_div_iff₀ hneg_pos).mp hle
      linarith
    · have hnonneg : 0 ≤ t * (d ⬝ᵥ vertex s) := mul_nonneg ht_nonneg (not_lt.mp hds)
      linarith [hw s hs]
  · have hsub : vertex_active a w ⊆ vertex_active a w' := by
      rintro s ⟨hs_pos, hs_eq⟩
      refine ⟨hs_pos, ?_⟩
      have hmem : vertex s ∈ vertex_activeSpan a w :=
        Submodule.subset_span ⟨s, ⟨hs_pos, hs_eq⟩, rfl⟩
      have hds : d ⬝ᵥ vertex s = 0 := by
        rw [← hg_dot]
        exact hg_zero _ hmem
      simp [w', add_dotProduct, smul_dotProduct, hs_eq, hds]
    have hle : vertex_activeSpan a w ≤ vertex_activeSpan a w' :=
      Submodule.span_mono (Set.image_mono hsub)
    have hs_star_tight : w' ⬝ᵥ vertex s_star = 1 := by
      have hne : d ⬝ᵥ vertex s_star ≠ 0 := ne_of_lt hs_star_neg
      simp only [w', add_dotProduct, smul_dotProduct, smul_eq_mul, t, step]
      field_simp [hne]
      ring
    have hs_star_in : vertex s_star ∈ vertex_activeSpan a w' :=
      Submodule.subset_span ⟨s_star, ⟨hs_star_pos, hs_star_tight⟩, rfl⟩
    have hs_star_notin : vertex s_star ∉ vertex_activeSpan a w := by
      intro hmem
      have hzero : d ⬝ᵥ vertex s_star = 0 := by
        rw [← hg_dot]
        exact hg_zero _ hmem
      linarith
    exact lt_of_le_of_ne hle (fun heq => hs_star_notin (heq ▸ hs_star_in))

private lemma vertex_induct {n : ℕ} (a : Fin n → ℝ) (ha : Avoids a) :
    ∀ k : ℕ, ∀ w : Fin n → ℝ,
      (∀ s, 0 < a ⬝ᵥ vertex s → 1 ≤ w ⬝ᵥ vertex s) →
      n - Module.finrank ℝ (vertex_activeSpan a w) ≤ k →
      ∃ B : Fin n → Fin n → Bool, (Matrix.of fun i => vertex (B i)).det ≠ 0 ∧
        ∀ s, 0 < a ⬝ᵥ vertex s →
          1 ≤ ((Matrix.of fun i => vertex (B i))⁻¹ *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ vertex s := by
  intro k
  induction k with
  | zero =>
    intro w hw hk
    have hle : Module.finrank ℝ (vertex_activeSpan a w) ≤ n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (vertex_activeSpan a w)
    have heq : Module.finrank ℝ (vertex_activeSpan a w) = Module.finrank ℝ (Fin n → ℝ) := by
      rw [Module.finrank_fin_fun]
      omega
    exact vertex_of_activeSpan_eq_top a w hw (Submodule.eq_top_of_finrank_eq heq)
  | succ k ih =>
    intro w hw hk
    by_cases htop : vertex_activeSpan a w = ⊤
    · exact vertex_of_activeSpan_eq_top a w hw htop
    · have hlt : vertex_activeSpan a w < ⊤ := lt_top_iff_ne_top.mpr htop
      obtain ⟨w', hw', hlt_span⟩ := vertex_step a ha w hw hlt
      have hlt_rank :
          Module.finrank ℝ (vertex_activeSpan a w) <
            Module.finrank ℝ (vertex_activeSpan a w') :=
        Submodule.finrank_lt_finrank_of_lt hlt_span
      have hle_rank : Module.finrank ℝ (vertex_activeSpan a w') ≤ n := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (vertex_activeSpan a w')
      exact ih w' hw' (by omega)

theorem exists_vertex {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) (ha : Avoids a) :
    ∃ B : Fin n → Fin n → Bool, (Matrix.of fun i => vertex (B i)).det ≠ 0 ∧
      ∀ s, 0 < a ⬝ᵥ vertex s →
        1 ≤ ((Matrix.of fun i => vertex (B i))⁻¹ *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ vertex s := by
  let _ := hn
  obtain ⟨w₀, hw₀⟩ := vertex_feasible_nonempty a ha
  exact vertex_induct a ha n w₀ hw₀ (Nat.sub_le n _)

/-- The sign matrix with rows `vertex (B i)`. -/
noncomputable def sgnMat {n : ℕ} (B : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => vertex (B i)

/-- The solution of `sgnMat B *ᵥ x = 1`. -/
noncomputable def solVec {n : ℕ} (B : Fin n → Fin n → Bool) : Fin n → ℝ :=
  (sgnMat B)⁻¹ *ᵥ fun _ => (1 : ℝ)

theorem vertex_not {n : ℕ} (s : Fin n → Bool) : vertex (fun i => !s i) = -vertex s := by
  funext i
  simp only [vertex, Pi.neg_apply]
  by_cases h : s i <;> simp [h]

theorem dot_self_nonneg' {n : ℕ} (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ u := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

theorem dot_self_pos' {n : ℕ} (u : Fin n → ℝ) (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  rcases lt_or_eq_of_le (dot_self_nonneg' u) with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hu

theorem cs_abs {n : ℕ} (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ √(u ⬝ᵥ u) * √(v ⬝ᵥ v) := by
  rw [← Real.sqrt_mul (dot_self_nonneg' u)]
  apply Real.abs_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [dotProduct, sq] using this

theorem margin_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ margin u := by
  unfold margin
  apply div_nonneg _ (Real.sqrt_nonneg _)
  exact le_ciInf (fun s => abs_nonneg _)

theorem inf_le_dot {n : ℕ} (u : Fin n → ℝ) (s : Fin n → Bool) :
    (⨅ t : Fin n → Bool, |u ⬝ᵥ vertex t|) ≤ |u ⬝ᵥ vertex s| :=
  ciInf_le (Set.finite_range _).bddBelow s

theorem margin_le_sqrt {n : ℕ} (u : Fin n → ℝ) (t : Fin n → Bool) :
    margin u ≤ √(vertex t ⬝ᵥ vertex t) := by
  unfold margin
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (u ⬝ᵥ u)) with h | h
  · rw [← h, div_zero]
    exact Real.sqrt_nonneg _
  · rw [div_le_iff₀ h]
    calc _ ≤ |u ⬝ᵥ vertex t| := inf_le_dot u t
      _ ≤ √(u ⬝ᵥ u) * √(vertex t ⬝ᵥ vertex t) := cs_abs u (vertex t)
      _ = _ := mul_comm _ _

theorem bddAbove_margins {n : ℕ} (a : Fin n → ℝ) :
    BddAbove {γ : ℝ | ∃ u : Fin n → ℝ, SamePartition u a ∧ γ = margin u} := by
  refine ⟨√(vertex (fun _ : Fin n => true) ⬝ᵥ vertex (fun _ : Fin n => true)), ?_⟩
  rintro γ ⟨u, -, rfl⟩
  exact margin_le_sqrt u _

theorem optMargin_nonneg {n : ℕ} (a : Fin n → ℝ) : 0 ≤ optMargin a := by
  apply Real.sSup_nonneg
  rintro γ ⟨u, -, rfl⟩
  exact margin_nonneg u

theorem le_optMargin {n : ℕ} (a u : Fin n → ℝ) (h : SamePartition u a) :
    margin u ≤ optMargin a :=
  le_csSup (bddAbove_margins a) ⟨u, h, rfl⟩

theorem isSignMatrix_sgnMat {n : ℕ} (B : Fin n → Fin n → Bool) : IsSignMatrix (sgnMat B) := by
  intro i j
  simp only [sgnMat, of_apply, vertex]
  cases B i j <;> simp

theorem exists_B_of_isSign {n : ℕ} (m : Matrix (Fin n) (Fin n) ℝ) (hm : IsSignMatrix m) :
    ∃ B : Fin n → Fin n → Bool, m = sgnMat B := by
  refine ⟨fun i j => decide (m i j = 1), ?_⟩
  ext i j
  simp only [sgnMat, of_apply, vertex]
  rcases hm i j with h | h <;> norm_num [h]

theorem a0_avoids {n : ℕ} (hn : 1 ≤ n) :
    Avoids (fun i : Fin n => if i.val = 0 then (n : ℝ) else 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro s
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_true, Fin.val_succ, Nat.succ_ne_zero, if_false, one_mul]
  have hb : |∑ j : Fin k, vertex s j.succ| ≤ k := by
    calc _ ≤ ∑ j : Fin k, |vertex s j.succ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin k, (1 : ℝ) := by
          congr 1
          funext j
          simp only [vertex]
          split_ifs <;> simp
      _ = k := by simp
  have h0 : vertex s 0 = 1 ∨ vertex s 0 = -1 := by
    simp only [vertex]
    split_ifs <;> simp
  intro h
  rcases h0 with h0 | h0 <;> rw [h0] at h <;> push_cast at h <;>
    rcases abs_le.mp hb with ⟨h1, h2⟩ <;> linarith

theorem solVec_spec {n : ℕ} (B : Fin n → Fin n → Bool) (hB : (sgnMat B).det ≠ 0) :
    sgnMat B *ᵥ solVec B = fun _ => (1 : ℝ) := by
  have hu : IsUnit (sgnMat B).det := isUnit_iff_ne_zero.mpr hB
  simp only [solVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

theorem solVec_row {n : ℕ} (B : Fin n → Fin n → Bool) (hB : (sgnMat B).det ≠ 0) (i : Fin n) :
    solVec B ⬝ᵥ vertex (B i) = 1 := by
  have := congrFun (solVec_spec B hB) i
  rw [dotProduct_comm]
  exact this

theorem solVec_pos {n : ℕ} (hn : 1 ≤ n) (B : Fin n → Fin n → Bool) (hB : (sgnMat B).det ≠ 0) :
    0 < solVec B ⬝ᵥ solVec B := by
  apply dot_self_pos'
  intro h
  have := congrFun (solVec_spec B hB) ⟨0, hn⟩
  rw [h, mulVec_zero] at this
  simp at this

theorem exists_max {n : ℕ} (hn : 1 ≤ n) : ∃ B : Fin n → Fin n → Bool, (sgnMat B).det ≠ 0 ∧
    ∀ B' : Fin n → Fin n → Bool, (sgnMat B').det ≠ 0 → solVec B' ⬝ᵥ solVec B' ≤ solVec B ⬝ᵥ solVec B := by
  classical
  obtain ⟨B0, hB0, -⟩ := exists_vertex hn _ (a0_avoids hn)
  have hne : (Finset.univ.filter (fun B : Fin n → Fin n → Bool => (sgnMat B).det ≠ 0)).Nonempty :=
    ⟨B0, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hB0⟩⟩
  obtain ⟨B, hBm, hmax⟩ := Finset.exists_max_image _ (fun B => solVec B ⬝ᵥ solVec B) hne
  refine ⟨B, (Finset.mem_filter.mp hBm).2, fun B' hB' => hmax B' ?_⟩
  simpa using hB'

theorem lam_nonneg {n : ℕ} (B : Fin n → Fin n → Bool) (hB : (sgnMat B).det ≠ 0)
    (hmax : ∀ B' : Fin n → Fin n → Bool, (sgnMat B').det ≠ 0 → solVec B' ⬝ᵥ solVec B' ≤ solVec B ⬝ᵥ solVec B)
    (i : Fin n) : 0 ≤ (solVec B ᵥ* (sgnMat B)⁻¹) i := by
  classical
  set m := sgnMat B with hmdef
  set x := solVec B with hxdef
  set g := m⁻¹ *ᵥ Pi.single i 1 with hgdef
  set B' := Function.update B i (fun j => !B i j) with hB'def
  have hu : IsUnit m.det := isUnit_iff_ne_zero.mpr hB
  have hm' : sgnMat B' = m.updateRow i (-(m i)) := by
    ext k j
    by_cases hk : k = i
    · subst hk
      simp only [hB'def, sgnMat, hmdef, of_apply, updateRow_self, Function.update_self,
        Pi.neg_apply, vertex]
      cases B k j <;> simp
    · simp [hB'def, sgnMat, hmdef, hk]
  have hdet' : (sgnMat B').det ≠ 0 := by
    rw [hm', ← neg_one_smul ℝ (m i), det_updateRow_smul, updateRow_eq_self]
    simpa using hB
  have hmx : m *ᵥ x = fun _ => (1 : ℝ) := solVec_spec B hB
  have hmg : m *ᵥ g = Pi.single i 1 := by
    simp only [hgdef, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hx' : sgnMat B' *ᵥ (x - (2 : ℝ) • g) = fun _ => (1 : ℝ) := by
    funext k
    rw [hm']
    have e1 := congrFun hmx k
    have e2 := congrFun hmg k
    simp only [mulVec, dotProduct] at e1 e2 ⊢
    by_cases hk : k = i
    · subst hk
      simp only [updateRow_self, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Pi.single_eq_same] at e2
      have : ∑ x_1, -m k x_1 * (x x_1 - 2 * g x_1) =
          -(∑ x_1, m k x_1 * x x_1) + 2 * ∑ x_1, m k x_1 * g x_1 := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        congr 1; funext j; ring
      rw [this, e1, e2]; norm_num
    · simp only [updateRow_ne hk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne hk] at e2
      have : ∑ x_1, m k x_1 * (x x_1 - 2 * g x_1) =
          (∑ x_1, m k x_1 * x x_1) - 2 * ∑ x_1, m k x_1 * g x_1 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1; funext j; ring
      rw [this, e1, e2]; norm_num
  have hxB' : solVec B' = x - (2 : ℝ) • g := by
    have hu' : IsUnit (sgnMat B').det := isUnit_iff_ne_zero.mpr hdet'
    simp only [solVec]
    rw [← hx', mulVec_mulVec, nonsing_inv_mul _ hu', one_mulVec]
  have hle := hmax B' hdet'
  rw [hxB'] at hle
  have hlam : (x ᵥ* m⁻¹) i = x ⬝ᵥ g := by
    rw [hgdef, dotProduct_mulVec, dotProduct_single, mul_one]
  rw [hlam]
  have hg := dot_self_nonneg' g
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm g x] at hle
  nlinarith

theorem margin_le_inv {n : ℕ} (hn : 1 ≤ n) (B : Fin n → Fin n → Bool) (hB : (sgnMat B).det ≠ 0)
    (hlam : ∀ i, 0 ≤ (solVec B ᵥ* (sgnMat B)⁻¹) i) (u : Fin n → ℝ)
    (hu : ∀ i, 0 < u ⬝ᵥ vertex (B i)) : margin u ≤ 1 / √(solVec B ⬝ᵥ solVec B) := by
  set m := sgnMat B with hmdef
  set x := solVec B with hxdef
  set lam := x ᵥ* m⁻¹ with hlamdef
  have hU : IsUnit m.det := isUnit_iff_ne_zero.mpr hB
  have hlm : lam ᵥ* m = x := by
    rw [hlamdef, vecMul_vecMul, nonsing_inv_mul _ hU, vecMul_one]
  have hmx : m *ᵥ x = fun _ => (1 : ℝ) := solVec_spec B hB
  set M := ⨅ t : Fin n → Bool, |u ⬝ᵥ vertex t| with hMdef
  have hMi : ∀ i, M ≤ (m *ᵥ u) i := by
    intro i
    have h1 := inf_le_dot u (B i)
    rw [abs_of_pos (hu i)] at h1
    have : (m *ᵥ u) i = u ⬝ᵥ vertex (B i) := by
      rw [dotProduct_comm]; rfl
    rw [this]; exact h1
  have hsum : lam ⬝ᵥ (fun _ => (1 : ℝ)) = x ⬝ᵥ x := by
    rw [← hmx, dotProduct_mulVec, hlm]
  have hlu : lam ⬝ᵥ (m *ᵥ u) = x ⬝ᵥ u := by
    rw [dotProduct_mulVec, hlm]
  have key : M * (x ⬝ᵥ x) ≤ x ⬝ᵥ u := by
    rw [← hsum, ← hlu]
    simp only [dotProduct, mul_one, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hMi i) (hlam i)
  have hx : 0 < x ⬝ᵥ x := solVec_pos hn B hB
  have hu0 : u ≠ 0 := by
    intro h
    have := hu ⟨0, hn⟩
    rw [h, zero_dotProduct] at this
    exact lt_irrefl _ this
  have huu := dot_self_pos' u hu0
  have hcs : x ⬝ᵥ u ≤ √(x ⬝ᵥ x) * √(u ⬝ᵥ u) := le_trans (le_abs_self _) (cs_abs x u)
  have sx := Real.sqrt_pos.mpr hx
  have su := Real.sqrt_pos.mpr huu
  have sxx := Real.sq_sqrt hx.le
  unfold margin
  rw [← hMdef, div_le_div_iff₀ su sx, one_mul]
  have : M * √(x ⬝ᵥ x) * √(x ⬝ᵥ x) ≤ √(u ⬝ᵥ u) * √(x ⬝ᵥ x) := by
    rw [mul_assoc, Real.mul_self_sqrt hx.le, mul_comm (√(u ⬝ᵥ u))]
    exact key.trans hcs
  exact le_of_mul_le_mul_right this sx

theorem exists_perturb {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∃ a, Avoids a ∧ ∀ s, x ⬝ᵥ vertex s = 1 → 0 < a ⬝ᵥ vertex s := by
  classical
  set a0 : Fin n → ℝ := fun i => if i.val = 0 then (n : ℝ) else 1 with ha0def
  have ha0 : Avoids a0 := a0_avoids hn
  set K : ℝ := 1 + ∑ s : Fin n → Bool, |a0 ⬝ᵥ vertex s| with hK
  have hKpos : 0 < K := by
    have := Finset.sum_nonneg (fun (s : Fin n → Bool) (_ : s ∈ Finset.univ) =>
      abs_nonneg (a0 ⬝ᵥ vertex s))
    linarith
  set bad : Finset ℝ :=
    Finset.univ.image (fun s : Fin n → Bool => -(x ⬝ᵥ vertex s) / (a0 ⬝ᵥ vertex s))
  obtain ⟨ε, hε, hεbad⟩ :=
    (Set.Ioo_infinite (show (0 : ℝ) < 1 / K by positivity)).exists_notMem_finset bad
  obtain ⟨hε0, hε1⟩ := hε
  refine ⟨x + ε • a0, ?_, ?_⟩
  · intro s h
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    apply hεbad
    rw [Finset.mem_image]
    refine ⟨s, Finset.mem_univ _, ?_⟩
    rw [div_eq_iff (ha0 s)]
    linarith
  · intro s hs
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hs]
    have hle : |a0 ⬝ᵥ vertex s| ≤ K - 1 := by
      rw [hK]
      have := Finset.single_le_sum (f := fun s : Fin n → Bool => |a0 ⬝ᵥ vertex s|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
      linarith
    have h1 : -|a0 ⬝ᵥ vertex s| ≤ a0 ⬝ᵥ vertex s := neg_abs_le _
    have h2 : ε * K < 1 := by
      rw [lt_div_iff₀ hKpos] at hε1
      linarith
    nlinarith

theorem dMat_eq {n : ℕ} (hn : 1 ≤ n) (B : Fin n → Fin n → Bool) (hB : (sgnMat B).det ≠ 0)
    (hmax : ∀ B' : Fin n → Fin n → Bool, (sgnMat B').det ≠ 0 → solVec B' ⬝ᵥ solVec B' ≤ solVec B ⬝ᵥ solVec B) :
    dMat n = 1 / √(solVec B ⬝ᵥ solVec B) := by
  apply IsLeast.csInf_eq
  refine ⟨⟨sgnMat B, isSignMatrix_sgnMat B, hB, rfl⟩, ?_⟩
  rintro γ ⟨m, hm, hdet, rfl⟩
  obtain ⟨B', rfl⟩ := exists_B_of_isSign m hm
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (solVec_pos hn B' hdet))
  exact Real.sqrt_le_sqrt (hmax B' hdet)

end OMA.S_mo_448472

open OMA.S_mo_448472 in
theorem OMA.solution : type_of% @OMA.S_mo_448472.main := by
  intro n hn
  obtain ⟨B, hB, hmax⟩ := exists_max hn
  have hlam := lam_nonneg B hB hmax
  have hdm := dMat_eq hn B hB hmax
  have hd : d n = dMat n := by
    apply le_antisymm
    · obtain ⟨a, ha, hpos⟩ := exists_perturb hn (solVec B)
      have h1 : d n ≤ optMargin a := by
        apply csInf_le
        · refine ⟨0, ?_⟩
          rintro γ ⟨a', -, rfl⟩
          exact optMargin_nonneg a'
        · exact ⟨a, ha, rfl⟩
      have h2 : optMargin a ≤ 1 / √(solVec B ⬝ᵥ solVec B) := by
        refine csSup_le ⟨margin a, ⟨a, fun s => Iff.rfl, rfl⟩⟩ ?_
        rintro γ ⟨u, hu, rfl⟩
        exact margin_le_inv hn B hB hlam u
          (fun i => (hu (B i)).2 (hpos _ (solVec_row B hB i)))
      rw [hdm]
      exact h1.trans h2
    · refine le_csInf ⟨optMargin _, ⟨_, a0_avoids hn, rfl⟩⟩ ?_
      rintro γ ⟨a, ha, rfl⟩
      obtain ⟨B', hB', hfeas⟩ := exists_vertex hn a ha
      have hB'' : (sgnMat B').det ≠ 0 := hB'
      have hfeas' : ∀ s, 0 < a ⬝ᵥ vertex s → 1 ≤ solVec B' ⬝ᵥ vertex s := hfeas
      have hw : ∀ s, 1 ≤ |solVec B' ⬝ᵥ vertex s| := by
        intro s
        rcases lt_or_gt_of_ne (ha s) with h | h
        · have h' : 0 < a ⬝ᵥ vertex (fun i => !s i) := by
            rw [vertex_not, dotProduct_neg]; linarith
          have := hfeas' _ h'
          rw [vertex_not, dotProduct_neg] at this
          rw [abs_of_neg (by linarith)]
          linarith
        · have := hfeas' s h
          rw [abs_of_pos (by linarith)]
          exact this
      have hsame : SamePartition (solVec B') a := by
        intro s
        constructor
        · intro h
          by_contra h'
          have hlt : a ⬝ᵥ vertex s < 0 := lt_of_le_of_ne (not_lt.mp h') (ha s)
          have h'' : 0 < a ⬝ᵥ vertex (fun i => !s i) := by
            rw [vertex_not, dotProduct_neg]; linarith
          have := hfeas' _ h''
          rw [vertex_not, dotProduct_neg] at this
          linarith
        · intro h
          have := hfeas' s h
          linarith
      have hx := solVec_pos hn B' hB''
      have sx := Real.sqrt_pos.mpr hx
      calc dMat n ≤ 1 / √(solVec B' ⬝ᵥ solVec B') := by
            apply csInf_le
            · refine ⟨0, ?_⟩
              rintro γ ⟨m, -, -, rfl⟩
              positivity
            · exact ⟨sgnMat B', isSignMatrix_sgnMat B', hB'', rfl⟩
        _ ≤ margin (solVec B') := by
            unfold margin
            apply div_le_div_of_nonneg_right _ sx.le
            exact le_ciInf hw
        _ ≤ optMargin a := le_optMargin a _ hsame
  refine ⟨hd, ?_⟩
  rw [hd, hdm]
  have hX := solVec_pos hn B hB
  have h1 := det_sq_ge hn _ (isSignMatrix_sgnMat B) hB
  have h2 := det_sq_mul_le hn _ (isSignMatrix_sgnMat B) hB
  have h4 : (0 : ℝ) < 4 ^ (n - 1) := by positivity
  change (sgnMat B).det ^ 2 * (1 + solVec B ⬝ᵥ solVec B) ≤ ((n : ℝ) + 1) ^ n at h2
  rw [div_pow, one_pow, Real.sq_sqrt hX.le, one_div_mul_eq_div, le_div_iff₀ hX, one_mul,
    le_sub_iff_add_le, le_div_iff₀ h4]
  nlinarith
