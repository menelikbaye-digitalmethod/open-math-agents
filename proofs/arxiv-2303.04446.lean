import OMAStatements.S_arxiv_2303_04446
import Mathlib

open OMA.S_arxiv_2303_04446 Polynomial
open scoped Matrix

private lemma dotProduct_self_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  have hnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hall : ∀ i : Fin n, x i * x i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (x j)).mp h0.symm i
        (Finset.mem_univ i)
    apply hx
    ext i
    exact mul_self_eq_zero.mp (hall i)
  · exact hpos

private lemma dotProduct_mulVec_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (x y : Fin n → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  calc dotProduct x (M *ᵥ y)
      = dotProduct (x ᵥ* M) y := Matrix.dotProduct_mulVec x M y
    _ = dotProduct y (x ᵥ* M) := dotProduct_comm _ _
    _ = dotProduct y (Mᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
    _ = dotProduct y (M *ᵥ x) := by rw [hM.eq]

private lemma psd_mulVec_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hMs : M.IsSymm) (hMp : ∀ v, 0 ≤ dotProduct v (M *ᵥ v))
    {u : Fin n → ℝ} (hu : dotProduct u (M *ᵥ u) = 0) :
    M *ᵥ u = 0 := by
  have hzero : ∀ w : Fin n → ℝ, dotProduct w (M *ᵥ u) = 0 := by
    intro w
    by_contra hne
    set c : ℝ := dotProduct w (M *ᵥ u)
    set b : ℝ := dotProduct w (M *ᵥ w)
    have hb : 0 ≤ b := hMp w
    set t : ℝ := -c / (b + 1)
    have hquad : dotProduct (u + t • w) (M *ᵥ (u + t • w)) = 2 * t * c + t ^ 2 * b := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsym : dotProduct u (M *ᵥ w) = c := dotProduct_mulVec_symm hMs u w
      rw [hu, hsym]
      ring
    have hnn : 0 ≤ 2 * t * c + t ^ 2 * b := by rw [← hquad]; exact hMp (u + t • w)
    have hneg : 2 * t * c + t ^ 2 * b < 0 := by
      have hbp : 0 < b + 1 := by linarith
      have hbp' : b + 1 ≠ 0 := hbp.ne'
      have heq : 2 * t * c + t ^ 2 * b = -(c ^ 2 * (b + 2)) / (b + 1) ^ 2 := by
        dsimp only [t]; field_simp; ring
      rw [heq]
      have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hne
      have hnum : 0 < c ^ 2 * (b + 2) := mul_pos hc2 (by linarith)
      have hden : 0 < (b + 1) ^ 2 := sq_pos_of_pos hbp
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
    linarith
  have hself : dotProduct (M *ᵥ u) (M *ᵥ u) = 0 := hzero (M *ᵥ u)
  by_contra hne
  exact (dotProduct_self_pos hne).ne' hself

private lemma continuous_mat_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma exists_posDef_matrix_neg_on_subspace {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ))
    (hNoInv : ∀ U : Submodule ℝ (Fin n → ℝ), U ≤ W → (∀ x ∈ U, A *ᵥ x ∈ U) → U = ⊥) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ,
      Q.IsSymm ∧
      (∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (Q *ᵥ x)) ∧
      (∀ x ∈ W, x ≠ 0 → dotProduct x (Q *ᵥ (A *ᵥ x)) < 0) := by
  by_cases hW : W = ⊥
  · refine ⟨1, Matrix.isSymm_one, ?_, ?_⟩
    · intro x hx; simpa using dotProduct_self_pos hx
    · intro x hxW hxne
      rw [hW, Submodule.mem_bot] at hxW
      exact absurd hxW hxne
  let SY : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {Y | Y.IsSymm ∧ (∀ v : Fin n → ℝ, 0 ≤ dotProduct v (Y *ᵥ v)) ∧
      Y.trace = 1 ∧ (∀ v : Fin n → ℝ, Y *ᵥ v ∈ W)}
  have hSY_conv : Convex ℝ SY := by
    intro Y1 ⟨h1s, h1p, h1t, h1w⟩ Y2 ⟨h2s, h2p, h2t, h2w⟩ a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (h1s.smul a).add (h2s.smul b)
    · intro v
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (h1p v)) (mul_nonneg hb (h2p v))
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        h1t, h2t, mul_one, mul_one, hab]
    · intro v
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      exact W.add_mem (W.smul_mem a (h1w v)) (W.smul_mem b (h2w v))
  have hClosed_symm : IsClosed {Y : Matrix (Fin n) (Fin n) ℝ | Y.IsSymm} := by
    have heq : {Y : Matrix (Fin n) (Fin n) ℝ | Y.IsSymm} =
        ⋂ i : Fin n, ⋂ j : Fin n, {Y : Matrix (Fin n) (Fin n) ℝ | Y j i = Y i j} := by
      ext Y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h i j => congrFun (congrFun h.eq i) j, fun h => by ext i j; exact h i j⟩
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_mat_entry j i) (continuous_mat_entry i j)
  have hClosed_psd : IsClosed {Y : Matrix (Fin n) (Fin n) ℝ |
      ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (Y *ᵥ v)} := by
    have heq : {Y : Matrix (Fin n) (Fin n) ℝ | ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (Y *ᵥ v)} =
        ⋂ v : Fin n → ℝ, {Y : Matrix (Fin n) (Fin n) ℝ | 0 ≤ dotProduct v (Y *ᵥ v)} := by
      ext Y; simp
    rw [heq]
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    change Continuous (fun Y : Matrix (Fin n) (Fin n) ℝ =>
      ∑ i : Fin n, v i * ∑ j : Fin n, Y i j * v j)
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact continuous_finsetSum _ fun j _ => (continuous_mat_entry i j).mul continuous_const
  have hSY_closed : IsClosed SY := by
    have h3 : IsClosed {Y : Matrix (Fin n) (Fin n) ℝ | Y.trace = 1} := by
      refine isClosed_eq ?_ continuous_const
      change Continuous (fun Y : Matrix (Fin n) (Fin n) ℝ => ∑ i : Fin n, Y i i)
      exact continuous_finsetSum _ fun i _ => continuous_mat_entry i i
    have h4 : IsClosed {Y : Matrix (Fin n) (Fin n) ℝ | ∀ v : Fin n → ℝ, Y *ᵥ v ∈ W} := by
      have heq : {Y : Matrix (Fin n) (Fin n) ℝ | ∀ v : Fin n → ℝ, Y *ᵥ v ∈ W} =
          ⋂ v : Fin n → ℝ, (fun Y : Matrix (Fin n) (Fin n) ℝ => Y *ᵥ v) ⁻¹' (W : Set (Fin n → ℝ)) := by
        ext Y; simp
      rw [heq]
      have hWclosed : IsClosed (W : Set (Fin n → ℝ)) := Submodule.closed_of_finiteDimensional W
      refine isClosed_iInter fun v => hWclosed.preimage ?_
      refine continuous_pi fun i => ?_
      change Continuous (fun Y : Matrix (Fin n) (Fin n) ℝ => ∑ j : Fin n, Y i j * v j)
      exact continuous_finsetSum _ fun j _ => (continuous_mat_entry i j).mul continuous_const
    have hSY_eq : SY = ({Y | Y.IsSymm} ∩ {Y | ∀ v, 0 ≤ dotProduct v (Y *ᵥ v)}) ∩
        ({Y | Y.trace = 1} ∩ {Y | ∀ v, Y *ᵥ v ∈ W}) := by
      ext Y; simp only [SY, Set.mem_ofPred_eq, Set.mem_inter_iff]; tauto
    rw [hSY_eq]
    exact (hClosed_symm.inter hClosed_psd).inter (h3.inter h4)
  have hSY_comp : IsCompact SY := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n =>
        Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1 : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    refine hbox.of_isClosed_subset hSY_closed ?_
    intro Y ⟨hYs, hYp, hYt, _⟩ i _ j _
    let Ym : Matrix (Fin n) (Fin n) ℝ := Y
    have hsingle : ∀ a b : Fin n,
        dotProduct (Pi.single a (1 : ℝ)) (Ym *ᵥ Pi.single b (1 : ℝ)) = Ym a b := fun a b => by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hdiag_nn : ∀ k : Fin n, 0 ≤ Ym k k := fun k => by
      have := hYp (Pi.single k (1 : ℝ)); rwa [hsingle] at this
    have hdiag_le : ∀ k : Fin n, Ym k k ≤ 1 := fun k => by
      have hle : Ym k k ≤ ∑ r : Fin n, Ym r r :=
        Finset.single_le_sum (fun r _ => hdiag_nn r) (Finset.mem_univ k)
      linarith [show (∑ r : Fin n, Ym r r) = 1 from hYt]
    have hYji : Ym j i = Ym i j := congrFun (congrFun hYs.eq i) j
    have hquad : ∀ s : ℝ, dotProduct (Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ))
        (Ym *ᵥ (Pi.single i (1 : ℝ) + s • Pi.single j (1 : ℝ))) =
        Ym i i + 2 * s * Ym i j + s ^ 2 * Ym j j := fun s => by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsingle, hYji]
      ring
    have hp1 : 0 ≤ Ym i i + 2 * Ym i j + Ym j j := by
      have h := hquad 1
      have hp := hYp (Pi.single i (1 : ℝ) + (1 : ℝ) • Pi.single j (1 : ℝ))
      linarith
    have hm1 : 0 ≤ Ym i i - 2 * Ym i j + Ym j j := by
      have h := hquad (-1)
      have hm := hYp (Pi.single i (1 : ℝ) + (-1 : ℝ) • Pi.single j (1 : ℝ))
      linarith
    exact ⟨by linarith [hdiag_le i, hdiag_le j], by linarith [hdiag_le i, hdiag_le j]⟩
  let symA : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun Y => A * Y + (A * Y)ᵀ
      map_add' := fun X Y => by rw [mul_add, Matrix.transpose_add]; abel
      map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.transpose_smul, smul_add]; rfl }
  let C1 : Set (Matrix (Fin n) (Fin n) ℝ) := symA '' SY
  have hC1_conv : Convex ℝ C1 := hSY_conv.linear_image symA
  have hC1_comp : IsCompact C1 := hSY_comp.image symA.continuous_of_finiteDimensional
  let C2 : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {P | P.IsSymm ∧ ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (P *ᵥ v)}
  have hC2_conv : Convex ℝ C2 := by
    intro P1 ⟨h1s, h1p⟩ P2 ⟨h2s, h2p⟩ a b ha hb _
    refine ⟨(h1s.smul a).add (h2s.smul b), fun v => ?_⟩
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h1p v)) (mul_nonneg hb (h2p v))
  have hC2_closed : IsClosed C2 := hClosed_symm.inter hClosed_psd
  have hdisj : Disjoint C1 C2 := by
    rw [Set.disjoint_left]
    intro M hM1 hM2
    rcases hM1 with ⟨Y, ⟨hYs, _, hYt, hYw⟩, rfl⟩
    rcases hM2 with ⟨hMs, hMp⟩
    let U : Submodule ℝ (Fin n → ℝ) := LinearMap.range Y.mulVecLin
    have hUW : U ≤ W := by
      rintro y ⟨v, rfl⟩
      exact hYw v
    have hUne : U ≠ ⊥ := by
      intro hbot
      have hY0 : Y = 0 := by
        ext i j
        have hv : Y *ᵥ Pi.single j (1 : ℝ) = 0 := by
          have hmem : Y *ᵥ Pi.single j (1 : ℝ) ∈ U := ⟨Pi.single j 1, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hmem
        have hvi := congrFun hv i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hvi
      have htr0 : Y.trace = 0 := by rw [hY0, Matrix.trace_zero]
      linarith [hYt, htr0]
    let Korth : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {x | ∀ u : Fin n → ℝ, Y *ᵥ u = 0 → dotProduct x u = 0}
        add_mem' := fun hx hy u hu => by rw [add_dotProduct, hx u hu, hy u hu, add_zero]
        zero_mem' := fun u _ => by simp
        smul_mem' := fun c x hx u hu => by rw [smul_dotProduct, hx u hu, smul_zero] }
    have hUK : U ≤ Korth := by
      rintro y ⟨z, rfl⟩ u hu
      change dotProduct (Y *ᵥ z) u = 0
      rw [dotProduct_comm, dotProduct_mulVec_symm hYs u z, hu, dotProduct_zero]
    have hKU : U = Korth := by
      apply Submodule.eq_of_le_of_finrank_le hUK
      have hinf : Korth ⊓ LinearMap.ker Y.mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro u ⟨hu1, hu2⟩
        have h0 : dotProduct u u = 0 := hu1 u hu2
        by_contra hne
        exact (dotProduct_self_pos hne).ne' h0
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq Korth (LinearMap.ker Y.mulVecLin)
      rw [hinf, finrank_bot, add_zero] at hsum
      have hle_n : Module.finrank ℝ (Korth ⊔ LinearMap.ker Y.mulVecLin : Submodule ℝ (Fin n → ℝ)) ≤
          Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
      have hrk := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
      dsimp only [U]
      omega
    have hUinv : ∀ y ∈ U, A *ᵥ y ∈ U := by
      rintro y ⟨z, rfl⟩
      rw [hKU]
      intro u hu
      have hMm_eq : symA Y = A * Y + Y * Aᵀ := by
        change A * Y + (A * Y)ᵀ = A * Y + Y * Aᵀ
        rw [Matrix.transpose_mul, hYs.eq]
      have hMuu : dotProduct u (symA Y *ᵥ u) = 0 := by
        rw [hMm_eq, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero, dotProduct_zero, zero_add]
        rw [dotProduct_mulVec_symm hYs u (Aᵀ *ᵥ u), hu, dotProduct_zero]
      have hMu : symA Y *ᵥ u = 0 := psd_mulVec_eq_zero hMs hMp hMuu
      have hYAtu : Y *ᵥ (Aᵀ *ᵥ u) = 0 := by
        rw [hMm_eq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hu, Matrix.mulVec_zero, zero_add] at hMu
        exact hMu
      change dotProduct (A *ᵥ (Y *ᵥ z)) u = 0
      calc dotProduct (A *ᵥ (Y *ᵥ z)) u
          = dotProduct u (A *ᵥ (Y *ᵥ z)) := dotProduct_comm _ _
        _ = dotProduct (u ᵥ* A) (Y *ᵥ z) := Matrix.dotProduct_mulVec u A (Y *ᵥ z)
        _ = dotProduct (Aᵀ *ᵥ u) (Y *ᵥ z) := by rw [Matrix.mulVec_transpose]
        _ = dotProduct z (Y *ᵥ (Aᵀ *ᵥ u)) := dotProduct_mulVec_symm hYs (Aᵀ *ᵥ u) z
        _ = 0 := by rw [hYAtu, dotProduct_zero]
    exact hUne (hNoInv U hUW hUinv)
  have : LocallyConvexSpace ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    (inferInstance : LocallyConvexSpace ℝ (Fin n → Fin n → ℝ))
  obtain ⟨f, s, t, hfs, hst, hft⟩ :=
    geometric_hahn_banach_compact_closed hC1_conv hC1_comp hC2_conv hC2_closed hdisj
  have h0C2 : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ C2 := ⟨Matrix.isSymm_zero, fun v => by simp⟩
  have ht_neg : t < 0 := by have := hft 0 h0C2; simpa using this
  have hs_neg : s < 0 := lt_trans hst ht_neg
  have hf_nonneg : ∀ P ∈ C2, 0 ≤ f P := by
    intro P hP
    by_contra hneg
    have hneg' : f P < 0 := lt_of_not_ge hneg
    let c : ℝ := (t - 1) / f P
    have hc : 0 ≤ c := le_of_lt (div_pos_of_neg_of_neg (by linarith) hneg')
    have hcP : c • P ∈ C2 := by
      refine ⟨hP.1.smul c, fun v => ?_⟩
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg hc (hP.2 v)
    have hgt : t < f (c • P) := hft (c • P) hcP
    rw [map_smul, smul_eq_mul] at hgt
    have heq : c * f P = t - 1 := div_mul_cancel₀ (t - 1) hneg'.ne
    linarith
  let Q0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => f (Matrix.single i j (1 : ℝ))
  let Q1 : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (Q0 + Q0ᵀ)
  have hQ1_symm : Q1.IsSymm := by
    ext i j
    simp only [Q1, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hf_eq_Q0 : ∀ M : Matrix (Fin n) (Fin n) ℝ, f M = ∑ i : Fin n, ∑ j : Fin n, Q0 i j * M i j := by
    intro M
    have hM : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℝ) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [hi]
      · intro h; exact absurd (Finset.mem_univ r) h
    conv_lhs => rw [hM]
    simp only [map_sum, map_smul, smul_eq_mul, Q0, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hf_eq_Q1 : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm →
      f M = ∑ i : Fin n, ∑ j : Fin n, Q1 i j * M i j := by
    intro M hMs
    rw [hf_eq_Q0 M]
    have hswap : ∑ i : Fin n, ∑ j : Fin n, Q0 j i * M i j =
        ∑ i : Fin n, ∑ j : Fin n, Q0 i j * M i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show M j i = M i j from congrFun (congrFun hMs.eq i) j]
    simp only [Q1, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, (1 / 2 : ℝ) * (Q0 i j + Q0 j i) * M i j =
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q0 i j * M i j) +
        (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, Q0 j i * M i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hswap]
    ring
  have hQ1_nn : ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (Q1 *ᵥ x) := by
    intro x
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec x x
    have hPC2 : P ∈ C2 := by
      refine ⟨?_, ?_⟩
      · ext i j; simp [P, Matrix.vecMulVec_apply, mul_comm]
      · intro v
        have heq : dotProduct v (P *ᵥ v) = (dotProduct x v) ^ 2 := by
          simp only [P, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq]; exact sq_nonneg _
    have h1 := hf_nonneg P hPC2
    rw [hf_eq_Q1 P hPC2.1] at h1
    have h2 : dotProduct x (Q1 *ᵥ x) = ∑ i : Fin n, ∑ j : Fin n, Q1 i j * P i j := by
      simp only [dotProduct, Matrix.mulVec, P, Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rwa [h2]
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, |A i j| + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp only [B]; linarith
  let δ : ℝ := (-s) / (4 * B)
  have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hs_neg) (by linarith)
  let Q : Matrix (Fin n) (Fin n) ℝ := Q1 + δ • 1
  refine ⟨Q, hQ1_symm.add (Matrix.isSymm_one.smul δ), ?_, ?_⟩
  · intro x hx
    have hsplit : dotProduct x (Q *ᵥ x) = dotProduct x (Q1 *ᵥ x) + δ * dotProduct x x := by
      simp [Q, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add]
    rw [hsplit]
    have h1 := hQ1_nn x
    have h2 := mul_pos hδ_pos (dotProduct_self_pos hx)
    linarith
  · intro w hwW hwne
    have hww : 0 < dotProduct w w := dotProduct_self_pos hwne
    let c : ℝ := (Real.sqrt (dotProduct w w))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hww)
    let u : Fin n → ℝ := c • w
    have huW : u ∈ W := W.smul_mem c hwW
    have huu : dotProduct u u = 1 := by
      simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul, c]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hww.le, inv_mul_cancel₀ hww.ne']
    let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec u u
    have hYSY : Y ∈ SY := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext i j; simp [Y, Matrix.vecMulVec_apply, mul_comm]
      · intro v
        have heq : dotProduct v (Y *ᵥ v) = (dotProduct u v) ^ 2 := by
          simp only [Y, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq]; exact sq_nonneg _
      · change ∑ i : Fin n, u i * u i = 1
        exact huu
      · intro v
        have heq : Y *ᵥ v = dotProduct u v • u := by
          ext i
          simp only [Y, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
            smul_eq_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        exact W.smul_mem _ huW
    have hM_mem : symA Y ∈ C1 := ⟨Y, hYSY, rfl⟩
    have hfM : f (symA Y) < s := hfs (symA Y) hM_mem
    have hM_symm : (symA Y).IsSymm := by
      ext i j
      simp only [symA, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply, Matrix.add_apply]
      ring
    rw [hf_eq_Q1 (symA Y) hM_symm] at hfM
    have hAY_entry : ∀ i j : Fin n, (A * Y) i j = (A *ᵥ u) i * u j := by
      intro i j
      simp only [Matrix.mul_apply, Y, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h2Q1 : ∑ i : Fin n, ∑ j : Fin n, Q1 i j * (symA Y) i j =
        2 * dotProduct u (Q1 *ᵥ (A *ᵥ u)) := by
      have hterm : ∀ i j : Fin n, Q1 i j * (symA Y) i j =
          Q1 i j * ((A *ᵥ u) i * u j) + Q1 i j * (u i * (A *ᵥ u) j) := by
        intro i j
        change Q1 i j * ((A * Y) i j + (A * Y) j i) = _
        rw [hAY_entry, hAY_entry]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin n, ∑ j : Fin n, Q1 i j * ((A *ᵥ u) i * u j) =
          dotProduct (A *ᵥ u) (Q1 *ᵥ u) := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hs2 : ∑ i : Fin n, ∑ j : Fin n, Q1 i j * (u i * (A *ᵥ u) j) =
          dotProduct u (Q1 *ᵥ (A *ᵥ u)) := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hs1, hs2, dotProduct_mulVec_symm hQ1_symm (A *ᵥ u) u]
      ring
    rw [h2Q1] at hfM
    have hu_abs : ∀ i : Fin n, |u i| ≤ 1 := by
      intro i
      have hsq : u i ^ 2 ≤ 1 := by
        have hle : u i * u i ≤ ∑ k : Fin n, u k * u k :=
          Finset.single_le_sum (fun k _ => mul_self_nonneg (u k)) (Finset.mem_univ i)
        have hsum1 : ∑ k : Fin n, u k * u k = 1 := huu
        rw [sq]; linarith
      have : |u i| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (u i)]
    have huAu : dotProduct u (A *ᵥ u) ≤ B := by
      have h1 : dotProduct u (A *ᵥ u) = ∑ i : Fin n, ∑ j : Fin n, u i * A i j * u j := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]
      have h2 : ∑ i : Fin n, ∑ j : Fin n, u i * A i j * u j ≤
          ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc u i * A i j * u j ≤ |u i * A i j * u j| := le_abs_self _
          _ = |u i| * |A i j| * |u j| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |A i j| * 1 := by
              have h1' : |u i| * |A i j| ≤ 1 * |A i j| :=
                mul_le_mul_of_nonneg_right (hu_abs i) (abs_nonneg _)
              exact mul_le_mul h1' (hu_abs j) (abs_nonneg _) (by positivity)
          _ = |A i j| := by ring
      dsimp only [B]; linarith
    have huQu : dotProduct u (Q *ᵥ (A *ᵥ u)) < 0 := by
      have hsplit : dotProduct u (Q *ᵥ (A *ᵥ u)) =
          dotProduct u (Q1 *ᵥ (A *ᵥ u)) + δ * dotProduct u (A *ᵥ u) := by
        simp only [Q, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      rw [hsplit]
      have hδB : δ * dotProduct u (A *ᵥ u) ≤ (-s) / 4 := by
        calc δ * dotProduct u (A *ᵥ u) ≤ δ * B := mul_le_mul_of_nonneg_left huAu hδ_pos.le
          _ = (-s) / 4 := by dsimp only [δ]; field_simp
      linarith
    have hscale : dotProduct u (Q *ᵥ (A *ᵥ u)) = c ^ 2 * dotProduct w (Q *ᵥ (A *ᵥ w)) := by
      simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hscale] at huQu
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    nlinarith

private noncomputable def S0 : System :=
  { diffusion := 1
    reaction := 2
    length := Real.pi
    sensor := 0
    a := -1
    b := 0
    c := 0 }

private lemma growingMode_S0 : GrowingMode S0 := by
  refine ⟨1, 0, Real.sin, zero_lt_one, Real.contDiff_sin, ?_, ?_, ?_, ?_, ?_⟩
  · right
    refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by simp only [S0]; linarith [Real.pi_pos]⟩, ?_⟩
    simp
  · simp [S0]
  · simp [S0]
  · simp [S0]
  · intro t _
    have hd1 : deriv Real.sin = Real.cos := by
      funext s; exact Real.hasDerivAt_sin s |>.deriv
    have hd2 : deriv (deriv Real.sin) t = -Real.sin t := by
      rw [hd1]; exact Real.hasDerivAt_cos t |>.deriv
    rw [hd2]
    simp only [S0]
    ring

private noncomputable def degLTEquiv (n : ℕ) : degreeLT ℝ n ≃ₗ[ℝ] (Fin n → ℝ) :=
  { toFun := fun p i => (p : Polynomial ℝ).coeff i.val
    map_add' := fun p q => by ext i; simp
    map_smul' := fun c p => by ext i; simp
    invFun := fun v => ⟨∑ i : Fin n, Polynomial.monomial i.val (v i), by
      refine Submodule.sum_mem (degreeLT ℝ n) fun i _ => ?_
      rw [mem_degreeLT]
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le i.val (v i))
        (WithBot.coe_lt_coe.mpr i.isLt)⟩
    left_inv := fun p => by
      apply Subtype.ext
      ext k
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hk : k < n
      · rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro i _ hi
          have hne : i.val ≠ k := fun h => hi (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : (p : Polynomial ℝ).coeff k = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          exact lt_of_lt_of_le (mem_degreeLT.mp p.property) (WithBot.coe_le_coe.mpr (not_lt.mp hk))
        rw [hzero]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : i.val ≠ k := by omega
        simp [hne]
    right_inv := fun v => by
      ext i
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h }

private lemma no_inv_subspace_S0 (n : ℕ) :
    let e := degLTEquiv n
    let T : degreeLT ℝ n →ₗ[ℝ] degreeLT ℝ n :=
      (1 : ℝ) • ((diff n).comp (diff n)) + (2 : ℝ) • LinearMap.id
    let A : Matrix (Fin n) (Fin n) ℝ :=
      LinearMap.toMatrix' (e.toLinearMap.comp (T.comp e.symm.toLinearMap))
    let W : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {v | ((e.symm v : degreeLT ℝ n) : Polynomial ℝ).eval 0 = 0 ∧
          ((e.symm v : degreeLT ℝ n) : Polynomial ℝ).eval Real.pi = 0}
        add_mem' := fun ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ => by
          refine ⟨?_, ?_⟩
          · simp [map_add, h1a, h2a]
          · simp [map_add, h1b, h2b]
        zero_mem' := by simp
        smul_mem' := fun c v ⟨h1, h2⟩ => by
          refine ⟨?_, ?_⟩
          · simp [map_smul, h1]
          · simp [map_smul, h2] }
    ∀ U : Submodule ℝ (Fin n → ℝ), U ≤ W → (∀ x ∈ U, A *ᵥ x ∈ U) → U = ⊥ := by
  intro e T A W U hUW hUinv
  have hT_eq : ∀ v : Fin n → ℝ, A *ᵥ v = e (T (e.symm v)) := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hD2 : ∀ v ∈ U, e (diff n (diff n (e.symm v))) ∈ U := by
    intro v hv
    have hAv : A *ᵥ v ∈ U := hUinv v hv
    rw [hT_eq] at hAv
    have hlin : e (T (e.symm v)) = e (diff n (diff n (e.symm v))) + (2 : ℝ) • v := by
      simp [T, map_add, map_smul]
    rw [hlin] at hAv
    have hsub : (e (diff n (diff n (e.symm v))) + (2 : ℝ) • v) - (2 : ℝ) • v ∈ U :=
      U.sub_mem hAv (U.smul_mem 2 hv)
    simpa using hsub
  have hvanish : ∀ d : ℕ, ∀ v ∈ U, ((e.symm v : degreeLT ℝ n) : Polynomial ℝ).natDegree ≤ d → v = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hv hdeg
      set p : Polynomial ℝ := (e.symm v).1
      have hp0 : p.eval 0 = 0 := (hUW hv).1
      have hppi : p.eval Real.pi = 0 := (hUW hv).2
      by_cases hpzero : p = 0
      · have hes : e.symm v = 0 := Subtype.ext hpzero
        exact e.symm.injective (by simpa using hes)
      · by_cases hd : p.natDegree < 2
        · have hp_lin : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
            ext k
            rcases k with _ | _ | k
            · simp
            · simp
            · have hk : p.natDegree < k + 2 := by omega
              simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
          have hc0 : p.coeff 0 = 0 := by
            have := hp0; rw [hp_lin] at this; simpa using this
          have hc1 : p.coeff 1 = 0 := by
            have := hppi; rw [hp_lin, hc0] at this
            simp only [map_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, mul_eq_zero] at this
            exact this.resolve_right Real.pi_pos.ne'
          have hpz : p = 0 := by rw [hp_lin, hc0, hc1]; simp
          exact absurd hpz hpzero
        · have hd2 : 2 ≤ p.natDegree := not_lt.mp hd
          let v2 := e (diff n (diff n (e.symm v)))
          have hv2U : v2 ∈ U := hD2 v hv
          have hp2_eq : ((e.symm v2 : degreeLT ℝ n) : Polynomial ℝ) = p.derivative.derivative := by
            simp [v2, diff, p]
          have hp2_deg : p.derivative.derivative.natDegree ≤ p.natDegree - 2 := by
            have h1 := Polynomial.natDegree_derivative_le (p := p)
            have h2 := Polynomial.natDegree_derivative_le (p := p.derivative)
            omega
          have hv2_zero : v2 = 0 := by
            apply ih (p.natDegree - 2) (by omega) v2 hv2U
            rw [hp2_eq]; exact hp2_deg
          have hp2_zero : p.derivative.derivative = 0 := by
            rw [← hp2_eq, hv2_zero]; simp
          have hcoeff : (p.derivative.derivative).coeff (p.natDegree - 2) =
              ((p.natDegree - 1 : ℕ) : ℝ) * (p.natDegree : ℝ) * p.coeff p.natDegree := by
            rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
            have h1 : p.natDegree - 2 + 1 = p.natDegree - 1 := by omega
            have h2 : p.natDegree - 1 + 1 = p.natDegree := by omega
            have hc1 : ((p.natDegree - 2 : ℕ) : ℝ) + 1 = ((p.natDegree - 1 : ℕ) : ℝ) := by
              exact_mod_cast h1
            have hc2 : ((p.natDegree - 1 : ℕ) : ℝ) + 1 = (p.natDegree : ℝ) := by
              exact_mod_cast h2
            rw [h1, h2, hc1, hc2]
            ring
          rw [hp2_zero, Polynomial.coeff_zero] at hcoeff
          have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpzero
          have h1 : ((p.natDegree - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h2 : (p.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hprod : ((p.natDegree - 1 : ℕ) : ℝ) * (p.natDegree : ℝ) * p.coeff p.natDegree ≠ 0 :=
            mul_ne_zero (mul_ne_zero h1 h2) hlead
          exact absurd hcoeff.symm hprod
  rw [Submodule.eq_bot_iff]
  intro v hv
  exact hvanish _ v hv le_rfl

private lemma feasible_S0 (n : ℕ) : Feasible S0 n := by
  let e := degLTEquiv n
  let T : degreeLT ℝ n →ₗ[ℝ] degreeLT ℝ n :=
    (1 : ℝ) • ((diff n).comp (diff n)) + (2 : ℝ) • LinearMap.id
  let A : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix' (e.toLinearMap.comp (T.comp e.symm.toLinearMap))
  let W : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | ((e.symm v : degreeLT ℝ n) : Polynomial ℝ).eval 0 = 0 ∧
        ((e.symm v : degreeLT ℝ n) : Polynomial ℝ).eval Real.pi = 0}
      add_mem' := fun ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ => by
        refine ⟨?_, ?_⟩
        · simp [map_add, h1a, h2a]
        · simp [map_add, h1b, h2b]
      zero_mem' := by simp
      smul_mem' := fun c v ⟨h1, h2⟩ => by
        refine ⟨?_, ?_⟩
        · simp [map_smul, h1]
        · simp [map_smul, h2] }
  obtain ⟨Q, hQsymm, hQpos, hQneg⟩ :=
    exists_posDef_matrix_neg_on_subspace A W (no_inv_subspace_S0 n)
  let Bform : LinearMap.BilinForm ℝ (States n) :=
    LinearMap.mk₂ ℝ
      (fun u v => u.1 * v.1 + dotProduct (e u.2) (Q *ᵥ (e v.2)))
      (fun u1 u2 v => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_dotProduct]; ring)
      (fun c u v => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_dotProduct, smul_eq_mul]; ring)
      (fun u v1 v2 => by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.mulVec_add, dotProduct_add]; ring)
      (fun c u v => by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.mulVec_smul, dotProduct_smul,
          smul_eq_mul]; ring)
  refine ⟨Bform, ?_, ?_, ?_⟩
  · intro u v
    simp only [Bform, LinearMap.mk₂_apply]
    rw [mul_comm u.1 v.1, dotProduct_mulVec_symm hQsymm (e u.2) (e v.2)]
  · intro ⟨x, p⟩ hne
    simp only [Bform, LinearMap.mk₂_apply]
    by_cases hp : p = 0
    · have hx : x ≠ 0 := fun hx0 => hne (Prod.ext hx0 hp)
      rw [hp, map_zero, Matrix.mulVec_zero, dotProduct_zero, add_zero]
      exact mul_self_pos.mpr hx
    · have hep : e p ≠ 0 := fun h0 => hp (e.injective (by simpa using h0))
      have h1 : 0 ≤ x * x := mul_self_nonneg x
      have h2 : 0 < dotProduct (e p) (Q *ᵥ (e p)) := hQpos (e p) hep
      linarith
  · intro ⟨x, p⟩ hne hbd
    have hT_eq : e ((generator S0 n (x, p)).2) = A *ᵥ (e p) := by
      have hA : A *ᵥ (e p) = e (T (e.symm (e p))) := by
        rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
        rfl
      rw [hA, e.symm_apply_apply]
      rfl
    have hgen1 : (generator S0 n (x, p)).1 = -x := by
      simp [generator, S0]
    simp only [Bform, LinearMap.mk₂_apply, hgen1, hT_eq]
    rw [dotProduct_mulVec_symm hQsymm (A *ᵥ e p) (e p)]
    by_cases hp : p = 0
    · have hx : x ≠ 0 := fun hx0 => hne (Prod.ext hx0 hp)
      rw [hp, map_zero, Matrix.mulVec_zero, zero_dotProduct, add_zero]
      nlinarith [mul_self_pos.mpr hx]
    · have hep : e p ≠ 0 := fun h0 => hp (e.injective (by simpa using h0))
      have hepW : e p ∈ W := by
        refine ⟨?_, ?_⟩
        · simpa [W, e.symm_apply_apply, S0] using hbd.1
        · simpa [W, e.symm_apply_apply, S0] using hbd.2
      have h1 : -x * x ≤ 0 := by nlinarith [mul_self_nonneg x]
      have h2 : dotProduct (e p) (Q *ᵥ (A *ᵥ e p)) < 0 := hQneg (e p) hepW hep
      linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_04446.main) := by
  intro hmain
  obtain ⟨n, _, hn⟩ := hmain S0 zero_lt_one Real.pi_pos le_rfl Real.pi_pos.le growingMode_S0
  exact hn (feasible_S0 n)

