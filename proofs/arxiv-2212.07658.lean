import OMAStatements.S_arxiv_2212_07658

open OMA.S_arxiv_2212_07658 Finset in
theorem OMA.kexp (d p : ℕ) (a : ℝ) (u v : Fin d → ℝ) :
    (a + ∑ k, u k * v k) ^ p =
      ∑ ζ ∈ idx d p a, (∏ k, u k ^ ζ k) * weight p a ζ * ∏ k, v k ^ ζ k := by
  classical
  set T : Finset (Fin d → ℕ) :=
    (Fintype.piFinset fun _ : Fin d => Finset.range (p + 1)).filter fun ζ => ∑ i, ζ i ≤ p with hT
  have hidx : idx d p a = T.filter fun ζ => a = 0 → ∑ i, ζ i = p := by
    unfold idx
    rw [hT, Finset.filter_filter]
  have hterm : ∀ ζ : Fin d → ℕ, ∑ i, ζ i ≤ p →
      weight p a ζ = (p.choose (∑ i, ζ i) : ℝ) * (Nat.multinomial univ ζ : ℝ) *
        a ^ (p - ∑ i, ζ i) := by
    intro ζ hζ
    have h1 : ((∏ i, (ζ i).factorial : ℕ) : ℝ) * (Nat.multinomial univ ζ : ℝ) =
        ((∑ i, ζ i).factorial : ℝ) := by
      exact_mod_cast Nat.multinomial_spec univ ζ
    have h2 : (p.choose (∑ i, ζ i) : ℝ) * ((∑ i, ζ i).factorial : ℝ) *
        ((p - ∑ i, ζ i).factorial : ℝ) = (p.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hζ
    push_cast at h1
    unfold weight
    rw [div_eq_iff (by positivity), ← h2, ← h1]
    ring
  rw [hidx, Finset.sum_filter]
  have hz : ∀ ζ ∈ T, (if a = 0 → ∑ i, ζ i = p then
        (∏ k, u k ^ ζ k) * weight p a ζ * ∏ k, v k ^ ζ k else 0) =
      (∏ k, u k ^ ζ k) * weight p a ζ * ∏ k, v k ^ ζ k := by
    intro ζ hζ
    split_ifs with h
    · rfl
    · rw [Classical.not_imp] at h
      have hle : ∑ i, ζ i ≤ p := (Finset.mem_filter.mp hζ).2
      have hlt : p - ∑ i, ζ i ≠ 0 := by have := h.2; omega
      rw [hterm ζ hle, h.1, zero_pow hlt]
      ring
  rw [Finset.sum_congr rfl hz]
  rw [← Finset.sum_fiberwise_of_maps_to (s := T) (t := Finset.range (p + 1))
    (g := fun ζ : Fin d → ℕ => ∑ i, ζ i)
    (fun ζ hζ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hζ).2))]
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hfib : T.filter (fun ζ : Fin d → ℕ => ∑ i, ζ i = m) = Finset.piAntidiag univ m := by
    ext ζ
    simp only [hT, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
    constructor
    · exact fun h => h.2
    · intro h
      have h' : ∑ j, ζ j = m := h
      refine ⟨⟨fun i => ?_, by omega⟩, h⟩
      have : ζ i ≤ ∑ j, ζ j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
  rw [hfib, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ζ hζ => ?_
  have hs : ∑ i, ζ i = m := (Finset.mem_piAntidiag.mp hζ).1
  rw [hterm ζ (by omega), hs]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

open OMA.S_arxiv_2212_07658 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_07658.main := by
  intro d p N a x ha
  have hfac : kernelMatrix p a x =
      vandermonde p a x * Matrix.diagonal (fun ζ : idx d p a => weight p a ζ.1) *
        (vandermonde p a x).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    unfold kernelMatrix vandermonde
    rw [OMA.kexp]
    exact (Finset.sum_coe_sort (idx d p a)
      (fun ζ => (∏ k, x i k ^ ζ k) * weight p a ζ * ∏ k, x j k ^ ζ k)).symm
  refine ⟨hfac, ?_⟩
  set V := vandermonde p a x with hV
  set D : Matrix (idx d p a) (idx d p a) ℝ :=
    Matrix.diagonal (fun ζ : idx d p a => weight p a ζ.1) with hD
  constructor
  · intro hdet
    have h1 : (kernelMatrix p a x).rank = N := by
      rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))]
      simp
    have h2 : (kernelMatrix p a x).rank ≤ V.rank := by
      rw [hfac, Matrix.mul_assoc]
      exact Matrix.rank_mul_le_left _ _
    have h3 : V.rank ≤ N := by
      simpa using Matrix.rank_le_card_height V
    omega
  · intro hrank
    have hDpos : D.PosDef := by
      rw [hD, Matrix.posDef_diagonal_iff]
      intro ζ
      have hmem := ζ.2
      unfold idx at hmem
      have hcond := (Finset.mem_filter.mp hmem).2
      unfold weight
      rcases ha.lt_or_eq with hpos | hzero
      · positivity
      · have hs := hcond.2 hzero.symm
        rw [hs]
        simp only [Nat.sub_self, pow_zero]
        positivity
    have hinj : Function.Injective V.transpose.mulVec := by
      have hr : V.transpose.rank = N := by rw [Matrix.rank_transpose]; exact hrank
      have hrn := LinearMap.finrank_range_add_finrank_ker V.transpose.mulVecLin
      have hk : Module.finrank ℝ (LinearMap.ker V.transpose.mulVecLin) = 0 := by
        have : Module.finrank ℝ (LinearMap.range V.transpose.mulVecLin) = N := hr
        simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
        omega
      have hbot : LinearMap.ker V.transpose.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk
      exact LinearMap.ker_eq_bot.mp hbot
    have hpd : (V.transpose.conjTranspose * D * V.transpose).PosDef :=
      hDpos.conjTranspose_mul_mul_same hinj
    have hct : V.transpose.conjTranspose = V := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hct] at hpd
    rw [hfac]
    exact hpd.det_pos.ne'
