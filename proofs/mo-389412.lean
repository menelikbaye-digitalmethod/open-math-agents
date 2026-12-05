import OMAStatements.S_mo_389412

namespace ProofMo389412

open OMA.S_mo_389412

private def M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; -1, 0, 0]

private lemma M_mem_orth : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_three]

private def U : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨M, M_mem_orth⟩

private lemma M_pow_six : (M ^ 6 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  have h3 : M ^ 3 = -1 := by
    rw [pow_succ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  calc M ^ 6 = (M ^ 3) ^ 2 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]
    _ = (-1) ^ 2 := by rw [h3]
    _ = 1 := by simp

private lemma U_pow_coe (k : ℕ) :
    ((U ^ k : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = M ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ((U ^ k * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = M ^ (k + 1)
    rw [Submonoid.coe_mul, ih, pow_succ]
    rfl

private lemma U_pow_six : U ^ 6 = 1 := by
  ext i j
  rw [U_pow_coe 6, M_pow_six]
  rfl

private def G : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ) := Subgroup.zpowers U

private lemma G_finite : Finite G := by
  refine Finite.of_surjective
    (fun i : Fin 6 => (⟨U ^ i.val, Subgroup.pow_mem G (Subgroup.mem_zpowers U) i.val⟩ : G)) ?_
  rintro ⟨T, hT⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hT
  have hk_mod : k = 6 * (k / 6) + k % 6 := by omega
  have hlt : (k % 6).toNat < 6 := by omega
  refine ⟨⟨(k % 6).toNat, hlt⟩, Subtype.ext ?_⟩
  change U ^ (k % 6).toNat = U ^ k
  have hcast : ((k % 6).toNat : ℤ) = k % 6 := by omega
  rw [← zpow_natCast, hcast]
  conv_rhs => rw [hk_mod, zpow_add, zpow_mul]
  have h6 : U ^ (6 : ℤ) = 1 := by simpa using U_pow_six
  rw [h6, one_zpow, one_mul]

private def x0 : Fin 3 → ℝ := ![1, 2, 3]
private def u1 : Fin 3 → ℝ := ![2, 3, -1]
private def w0 : Fin 3 → ℝ := ![3, -1, -2]
private def c0 : Fin 3 → ℝ := ![5, 0, 2]

private lemma u1_mem_orb : u1 ∈ orb 3 G x0 := by
  refine ⟨U, Subgroup.mem_zpowers U, ?_⟩
  ext i
  fin_cases i <;> simp [U, M, x0, u1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma x0_mem_orb : x0 ∈ orb 3 G x0 := by
  refine ⟨1, G.one_mem, ?_⟩
  simp

private lemma w0_mem_orb : w0 ∈ orb 3 G x0 := by
  refine ⟨U ^ 2, Subgroup.pow_mem _ (Subgroup.mem_zpowers U) 2, ?_⟩
  rw [U_pow_coe, pow_two]
  ext i
  fin_cases i <;> simp [M, x0, w0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]

private lemma orb_cases {y : Fin 3 → ℝ} (hy : y ∈ orb 3 G x0) :
    y = x0 ∨ y = u1 ∨ y = w0 ∨ y = -x0 ∨ y = -u1 ∨ y = -w0 := by
  obtain ⟨T, hTG, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hTG
  have hk_mod : k = 6 * (k / 6) + k % 6 := by omega
  have hcast : ((k % 6).toNat : ℤ) = k % 6 := by omega
  have hpow : U ^ k = U ^ (k % 6).toNat := by
    rw [← zpow_natCast, hcast]
    conv_lhs => rw [hk_mod, zpow_add, zpow_mul]
    have h6 : U ^ (6 : ℤ) = 1 := by simpa using U_pow_six
    rw [h6, one_zpow, one_mul]
  rw [hpow, U_pow_coe]
  rcases (by omega : (k % 6).toNat = 0 ∨ (k % 6).toNat = 1 ∨ (k % 6).toNat = 2 ∨
      (k % 6).toNat = 3 ∨ (k % 6).toNat = 4 ∨ (k % 6).toNat = 5) with
    hr | hr | hr | hr | hr | hr <;> rw [hr]
  · left; simp
  · right; left; ext i; fin_cases i <;> simp [M, x0, u1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · right; right; left; rw [pow_two]; ext i
    fin_cases i <;> simp [M, x0, w0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  · right; right; right; left; rw [pow_succ, pow_two]; ext i
    fin_cases i <;> simp [M, x0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  · right; right; right; right; left
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, pow_two]; ext i
    fin_cases i <;> simp [M, x0, u1, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  · right; right; right; right; right
    rw [show (5 : ℕ) = 2 + 2 + 1 by norm_num, pow_add, pow_add, pow_one, pow_two]; ext i
    fin_cases i <;> simp [M, x0, w0, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]

private def lFun : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  { toFun := fun y => c0 ⬝ᵥ y
    map_add' := fun a b => dotProduct_add c0 a b
    map_smul' := fun r a => by simp [dotProduct_smul]
    cont := by
      simp only [dotProduct]
      fun_prop }

private lemma lFun_x0 : lFun x0 = 11 := by
  simp [lFun, c0, x0, dotProduct, Fin.sum_univ_three]; norm_num

private lemma lFun_w0 : lFun w0 = 11 := by
  simp [lFun, c0, w0, dotProduct, Fin.sum_univ_three]; norm_num

private lemma lFun_u1 : lFun u1 = 8 := by
  simp [lFun, c0, u1, dotProduct, Fin.sum_univ_three]; norm_num

end ProofMo389412

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389412.main) := by
  intro hmain
  have hiff := hmain 3 ProofMo389412.G ProofMo389412.G_finite
    ProofMo389412.x0 ProofMo389412.x0 ProofMo389412.w0
    ProofMo389412.x0_mem_orb ProofMo389412.w0_mem_orb (by
      intro heq
      have h0 := congrArg (fun f => f 0) heq
      norm_num [ProofMo389412.x0, ProofMo389412.w0] at h0)
  have hexp : IsExposed ℝ (convexHull ℝ (OMA.S_mo_389412.orb 3 ProofMo389412.G ProofMo389412.x0))
      (segment ℝ ProofMo389412.x0 ProofMo389412.w0) := by
    intro _
    refine ⟨ProofMo389412.lFun, ?_⟩
    let S₁ : Set (Fin 3 → ℝ) :=
      {z | ProofMo389412.lFun z ≤ 11 ∧
        (ProofMo389412.lFun z = 11 → z ∈ segment ℝ ProofMo389412.x0 ProofMo389412.w0)}
    have hS₁_conv : Convex ℝ S₁ := by
      intro a ha b hb s t hs ht hst
      refine ⟨?_, ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul]
        nlinarith [ha.1, hb.1]
      · intro heq
        simp only [map_add, map_smul, smul_eq_mul] at heq
        by_cases hs0 : s = 0
        · subst hs0
          have ht1 : t = 1 := by linarith
          subst ht1
          simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul] at heq ⊢
          exact hb.2 heq
        · by_cases ht0 : t = 0
          · subst ht0
            have hs1 : s = 1 := by linarith
            subst hs1
            simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul] at heq ⊢
            exact ha.2 heq
          · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
            have h1 : ProofMo389412.lFun a = 11 := by nlinarith [ha.1, hb.1]
            have h2 : ProofMo389412.lFun b = 11 := by nlinarith [ha.1, hb.1]
            exact (convex_segment ProofMo389412.x0 ProofMo389412.w0) (ha.2 h1) (hb.2 h2) hs ht hst
    have horb_sub : OMA.S_mo_389412.orb 3 ProofMo389412.G ProofMo389412.x0 ⊆ S₁ := by
      intro y hy
      rcases ProofMo389412.orb_cases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by linarith [ProofMo389412.lFun_x0], fun _ => left_mem_segment ℝ _ _⟩
      · exact ⟨by linarith [ProofMo389412.lFun_u1], fun h => by linarith [ProofMo389412.lFun_u1]⟩
      · exact ⟨by linarith [ProofMo389412.lFun_w0], fun _ => right_mem_segment ℝ _ _⟩
      · have hm : ProofMo389412.lFun (-ProofMo389412.x0) = -11 := by
          rw [map_neg, ProofMo389412.lFun_x0]
        exact ⟨by linarith, fun h => by linarith⟩
      · have hm : ProofMo389412.lFun (-ProofMo389412.u1) = -8 := by
          rw [map_neg, ProofMo389412.lFun_u1]
        exact ⟨by linarith, fun h => by linarith⟩
      · have hm : ProofMo389412.lFun (-ProofMo389412.w0) = -11 := by
          rw [map_neg, ProofMo389412.lFun_w0]
        exact ⟨by linarith, fun h => by linarith⟩
    have hconv_sub : convexHull ℝ (OMA.S_mo_389412.orb 3 ProofMo389412.G ProofMo389412.x0) ⊆ S₁ :=
      convexHull_min horb_sub hS₁_conv
    ext z
    constructor
    · intro hz
      have hseg_sub : segment ℝ ProofMo389412.x0 ProofMo389412.w0 ⊆
          convexHull ℝ (OMA.S_mo_389412.orb 3 ProofMo389412.G ProofMo389412.x0) :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ ProofMo389412.x0_mem_orb)
          (subset_convexHull ℝ _ ProofMo389412.w0_mem_orb)
      refine ⟨hseg_sub hz, ?_⟩
      obtain ⟨t, ht, rfl⟩ := (segment_eq_image ℝ ProofMo389412.x0 ProofMo389412.w0 ▸ hz)
      have hz_val : ProofMo389412.lFun ((1 - t) • ProofMo389412.x0 + t • ProofMo389412.w0) = 11 := by
        simp [ProofMo389412.lFun_x0, ProofMo389412.lFun_w0]; ring
      intro y hy
      calc ProofMo389412.lFun y ≤ 11 := (hconv_sub hy).1
        _ = ProofMo389412.lFun ((1 - t) • ProofMo389412.x0 + t • ProofMo389412.w0) := hz_val.symm
    · rintro ⟨hz, hmax⟩
      have hx0_hull : ProofMo389412.x0 ∈
          convexHull ℝ (OMA.S_mo_389412.orb 3 ProofMo389412.G ProofMo389412.x0) :=
        subset_convexHull ℝ _ ProofMo389412.x0_mem_orb
      have hle : ProofMo389412.lFun z ≤ 11 := (hconv_sub hz).1
      have hge : 11 ≤ ProofMo389412.lFun z := by
        simpa [ProofMo389412.lFun_x0] using hmax ProofMo389412.x0 hx0_hull
      exact (hconv_sub hz).2 (le_antisymm hle hge)
  have hset := hiff.mp hexp
  have hx_mem : ProofMo389412.x0 ∈
      ({u | u ∈ OMA.S_mo_389412.orb 3 ProofMo389412.G ProofMo389412.x0 ∧
        ∀ y ∈ OMA.S_mo_389412.orb 3 ProofMo389412.G ProofMo389412.x0,
          (ProofMo389412.x0 + ProofMo389412.w0) ⬝ᵥ y ≤
            (ProofMo389412.x0 + ProofMo389412.w0) ⬝ᵥ u} : Set (Fin 3 → ℝ)) := by
    rw [hset]
    exact Set.mem_insert _ _
  have hle := hx_mem.2 ProofMo389412.u1 ProofMo389412.u1_mem_orb
  have hv1 : (ProofMo389412.x0 + ProofMo389412.w0) ⬝ᵥ ProofMo389412.u1 = 10 := by
    simp [ProofMo389412.x0, ProofMo389412.w0, ProofMo389412.u1, dotProduct, Fin.sum_univ_three]
    norm_num
  have hv0 : (ProofMo389412.x0 + ProofMo389412.w0) ⬝ᵥ ProofMo389412.x0 = 9 := by
    simp [ProofMo389412.x0, ProofMo389412.w0, dotProduct, Fin.sum_univ_three]
    norm_num
  linarith
