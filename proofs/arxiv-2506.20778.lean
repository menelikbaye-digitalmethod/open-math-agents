-- Adapted from lefttosolve2/open-math-agents#58278 (Apache-2.0); modified.
import OMAStatements.S_arxiv_2506_20778
import Mathlib

-- Proof of Theorem 2 of arXiv:2506.20778 (Iverson–Mixon), following the paper: the Gram
-- entries are (x_ij, x_kl) = d δ_jl + conj(z) H_ij H_il + z H_kj H_kl + z conj(z) δ_ik H_ij H_il,
-- with z + conj z = -4 and z conj z = 8; row orthogonality H Hᵀ = d I gives (c), and
-- ∑_j H_mj x_mj = 8 (1 + z) e_m gives (d).

namespace OMA.P_arxiv_2506_20778

open OMA.S_arxiv_2506_20778

universe u

theorem main_aux (K L : Type u) [Field K] [Field L] [Algebra K L]
    (hK : ∀ t : K, t ^ 2 + 1 ≠ 0) (ι : L) (hι : ι ^ 2 + 1 = 0)
    (hL : IntermediateField.adjoin K ({ι} : Set L) = ⊤)
    (conj : L ≃ₐ[K] L) (hconj : conj ι = -ι)
    (d : ℕ) (hd : (d : K) = 8)
    (H : Matrix (Fin d) (Fin d) K) (hH : ∀ i j, H i j ^ 2 = 1)
    (hHH : H.transpose * H = (d : K) • 1) :
    IsSIC conj (12 : K) 16 96 (fun p : Fin d × Fin d => fun k =>
      algebraMap K L (H k p.2) * (1 + if k = p.1 then -2 * (1 + ι) else 0)) := by
  set z : L := -2 * (1 + ι) with hz
  set x : Fin d × Fin d → Fin d → L :=
    fun p k => algebraMap K L (H k p.2) * (1 + if k = p.1 then z else 0) with hx
  have h2K : (2 : K) ≠ 0 := by
    intro h; apply hK 1; linear_combination h
  have hm2 : algebraMap K L 2 = 2 := map_ofNat _ 2
  have hm8 : algebraMap K L 8 = 8 := map_ofNat _ 8
  have hm12 : algebraMap K L 12 = 12 := map_ofNat _ 12
  have hm16 : algebraMap K L 16 = 16 := map_ofNat _ 16
  have hm96 : algebraMap K L 96 = 96 := map_ofNat _ 96
  have hdL : (d : L) = 8 := by
    rw [← map_natCast (algebraMap K L) d, hd, hm8]
  have h2L : (2 : L) ≠ 0 := by
    intro h; apply h2K; apply (algebraMap K L).injective; rw [hm2, map_zero]; exact h
  have h8L : (8 : L) ≠ 0 := by
    have := pow_ne_zero 3 h2L
    norm_num at this
    exact this
  have hD : (d : K) ≠ 0 := by
    rw [hd]
    have := pow_ne_zero 3 h2K
    norm_num at this
    exact this
  have hcφ : ∀ c : K, conj (algebraMap K L c) = algebraMap K L c := fun c => conj.commutes c
  have hc2 : conj (2 : L) = 2 := map_ofNat _ 2
  have hzc : conj z = -2 * (1 - ι) := by
    simp only [hz, map_mul, map_add, map_one, map_neg, hc2, hconj]
    ring
  have hzpz : conj z + z = -4 := by rw [hzc, hz]; ring
  have hzz : conj z * z = 8 := by rw [hzc, hz]; linear_combination (-4 : L) * hι
  have hsq : ∀ a b, algebraMap K L (H a b * H a b) = 1 := by
    intro a b; rw [← sq, hH, map_one]
  have hcol : ∀ j l, ∑ m, H m j * H m l = if j = l then (8 : K) else 0 := by
    intro j l
    have := congrFun (congrFun hHH j) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hd] at this
    rw [this]
    split_ifs <;> simp
  have hrowM : H * H.transpose = (d : K) • 1 := by
    have h1 : ((d : K)⁻¹ • H.transpose) * H = 1 := by
      rw [Matrix.smul_mul, hHH, smul_smul, inv_mul_cancel₀ hD, one_smul]
    have h2 : H * ((d : K)⁻¹ • H.transpose) = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1
    rw [Matrix.mul_smul] at h2
    calc H * H.transpose = (d : K) • ((d : K)⁻¹ • (H * H.transpose)) := by
          rw [smul_smul, mul_inv_cancel₀ hD, one_smul]
      _ = (d : K) • 1 := by rw [h2]
  have hrow : ∀ k l, ∑ j, H k j * H l j = if k = l then (8 : K) else 0 := by
    intro k l
    have := congrFun (congrFun hrowM k) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, hd] at this
    rw [this]
    split_ifs <;> simp
  have hform : ∀ i j k l, form conj (x (i, j)) (x (k, l)) =
      (if j = l then 8 else 0) + conj z * algebraMap K L (H i j * H i l) + z * algebraMap K L (H k j * H k l) +
        (if i = k then conj z * z * algebraMap K L (H i j * H i l) else 0) := by
    intro i j k l
    unfold form
    have hpt : ∀ m, conj (x (i, j) m) * x (k, l) m =
        algebraMap K L (H m j * H m l) + (if m = i then conj z * algebraMap K L (H i j * H i l) else 0) +
        (if m = k then z * algebraMap K L (H k j * H k l) else 0) +
        (if m = i then (if i = k then conj z * z * algebraMap K L (H i j * H i l) else 0) else 0) := by
      intro m
      simp only [hx, map_mul, hcφ, map_add, map_one]
      by_cases hmi : m = i <;> by_cases hmk : m = k
      · subst hmi; subst hmk; simp; ring
      · subst hmi; simp [hmk]; ring
      · subst hmk; simp [hmi, Ne.symm hmi]; ring
      · have hik : ¬ (i = k ∧ m = i) := fun h => hmk (h.2.trans h.1)
        simp [hmi, hmk]
    rw [Finset.sum_congr rfl (fun m _ => hpt m)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← map_sum, hcol]
    split_ifs <;> simp [hm8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply pow_ne_zero 7 h2K
    linear_combination h
  · simp [Fintype.card_prod, sq]
  · rintro ⟨i, j⟩
    rw [hform]
    simp only [if_true, hsq, mul_one, hm2, hm8, hm12, hm16, hm96]
    linear_combination hzpz + hzz
  · rintro ⟨i, j⟩ ⟨k, l⟩ hne
    rw [hform, hform]
    have hsq2 : ∀ a b c, algebraMap K L (H a b * H a c) ^ 2 = 1 := by
      intro a b c
      rw [← map_pow, mul_pow, hH, hH, mul_one, map_one]
    by_cases hik : i = k <;> by_cases hjl : j = l
    · exact absurd (by rw [hik, hjl]) hne
    · subst hik
      have hs2 := hsq2 i j l
      rw [show H i l * H i j = H i j * H i l from mul_comm _ _]
      simp only [hjl, Ne.symm hjl, if_true, if_false, zero_add, hm2, hm8, hm12, hm16, hm96]
      set s := algebraMap K L (H i j * H i l)
      linear_combination s ^ 2 * (conj z + z + conj z * z + 4) * (hzpz + hzz) + 16 * hs2
    · subst hjl
      simp only [hik, Ne.symm hik, if_true, if_false, add_zero, hsq, mul_one, hm2, hm8, hm12, hm16, hm96]
      linear_combination (8 + conj z + z + 4) * hzpz
    · have hs2 := hsq2 i j l
      have ht2 := hsq2 k j l
      rw [show H i l * H i j = H i j * H i l from mul_comm _ _,
        show H k l * H k j = H k j * H k l from mul_comm _ _]
      simp only [hik, Ne.symm hik, hjl, Ne.symm hjl, if_false, zero_add, add_zero, hm2, hm8, hm12, hm16, hm96]
      set s := algebraMap K L (H i j * H i l)
      set t := algebraMap K L (H k j * H k l)
      linear_combination (s * t * (conj z + z - 4)) * hzpz + (s ^ 2 + t ^ 2 - 2 * s * t) * hzz +
        8 * hs2 + 8 * ht2
  · ext k l
    rw [Matrix.sum_apply]
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hpt : ∀ i j, x (i, j) k * conj (x (i, j) l) =
        ((1 + (if k = i then z else 0)) * (1 + (if l = i then conj z else 0))) *
          algebraMap K L (H k j * H l j) := by
      intro i j
      simp only [hx, map_mul, hcφ, map_add, map_one]
      split_ifs <;> (try simp only [map_zero]) <;> ring
    simp_rw [hpt, ← Finset.mul_sum, ← map_sum, hrow]
    by_cases hkl : k = l
    · subst hkl
      simp only [eq_self_iff_true, if_true, hm8]
      have hpt2 : ∀ i, (1 + (if k = i then z else 0)) * (1 + (if k = i then conj z else 0)) *
          (8 : L) = 8 + (if k = i then 8 * (z + conj z + z * conj z) else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [hpt2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdL]
      simp only [hm2, hm8, hm12, hm16, hm96]
      linear_combination 8 * hzpz + 8 * hzz
    · simp [hkl]
  · rw [eq_top_iff, ← (Pi.basisFun L (Fin d)).span_eq, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    have h1z : (1 + z) ≠ 0 := by
      intro h
      have h' : 2 * ι + 1 = 0 := by rw [hz] at h; linear_combination -h
      apply hK (-(2 : K)⁻¹)
      apply (algebraMap K L).injective
      simp only [map_add, map_pow, map_neg, map_inv₀, hm2, hm8, hm12, hm16, hm96, map_one, map_zero, neg_sq]
      field_simp
      linear_combination 4 * hι - (2 * ι - 1) * h'
    have hc : (8 * (1 + z) : L) ≠ 0 := mul_ne_zero h8L h1z
    have hsum : ∑ j, algebraMap K L (H m j) • x (m, j) = (8 * (1 + z)) • Pi.single m (1 : L) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hx]
      have hpt : ∀ j, algebraMap K L (H m j) * (algebraMap K L (H k j) * (1 + if k = m then z else 0)) =
          (1 + if k = m then z else 0) * algebraMap K L (H k j * H m j) := by
        intro j; rw [map_mul]; ring
      simp_rw [hpt, ← Finset.mul_sum, ← map_sum, hrow]
      by_cases hkm : k = m
      · subst hkm; simp [hm8]; ring
      · simp [hkm]
    have hb : (Pi.basisFun L (Fin d)) m = (8 * (1 + z))⁻¹ • ∑ j, algebraMap K L (H m j) • x (m, j) := by
      rw [hsum, smul_smul, inv_mul_cancel₀ hc, one_smul, Pi.basisFun_apply]
    rw [hb]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, j), rfl⟩))

theorem main_proof :
    ∀ (K L : Type u) [Field K] [Field L] [Algebra K L],
    (∀ t : K, t ^ 2 + 1 ≠ 0) → ∀ ι : L, ι ^ 2 + 1 = 0 →
    IntermediateField.adjoin K ({ι} : Set L) = ⊤ →
    ∀ conj : L ≃ₐ[K] L, conj ι = -ι →
    ∀ d : ℕ, (d : K) = 8 →
    ∀ H : Matrix (Fin d) (Fin d) K, (∀ i j, H i j ^ 2 = 1) →
    H.transpose * H = (d : K) • 1 →
    IsSIC conj (12 : K) 16 96 (fun p : Fin d × Fin d => fun k =>
      algebraMap K L (H k p.2) * (1 + if k = p.1 then -2 * (1 + ι) else 0)) := by
  intro K L _ _ _ hK ι hι hL conj hconj d hd H hH hHH
  exact main_aux K L hK ι hι hL conj hconj d hd H hH hHH

end OMA.P_arxiv_2506_20778

open OMA.P_arxiv_2506_20778 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20778.main := main_proof
