import OMAStatements.S_mo_76701

namespace OMAProof_mo_76701

open Matrix OMA.S_mo_76701
open scoped BigOperators

private lemma perm_eq_iff {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (∀ y : Fin m → ℝ, evalC A y = evalC B y) ↔
      ∃ σ : Equiv.Perm (Fin m), ∀ i j : Fin m, B i j = A i (σ j) := by
  classical
  constructor
  · intro hC
    let d : Fin m → ℝ := fun k => (k : ℝ) + 1
    have hd_inj : Function.Injective d := fun a b hab => by
      dsimp [d] at hab
      exact Fin.ext (by exact_mod_cast add_right_cancel hab)
    have hd_ne : ∀ k, d k ≠ 0 := fun k => by positivity
    have hAT : IsUnit Aᵀ.det := by simpa [det_transpose] using hA
    let y : Fin m → ℝ := Aᵀ⁻¹ *ᵥ d
    have hAy : Aᵀ *ᵥ y = d := by
      dsimp [y]
      rw [mulVec_mulVec, mul_nonsing_inv _ hAT, one_mulVec]
    have hC_eq := hC y
    dsimp [evalC] at hC_eq
    rw [hAy] at hC_eq
    let v : Fin m → ℝ := Bᵀ *ᵥ y
    let M : Matrix (Fin m) (Fin m) ℝ := A⁻¹ * B
    have hM_det : IsUnit M.det := by
      rw [det_mul, det_nonsing_inv]
      exact hA.ringInverse.mul hB
    have hB_eq : B = A * M := by
      dsimp [M]
      rw [← Matrix.mul_assoc, mul_nonsing_inv _ hA, Matrix.one_mul]
    have hdiag_comm : Matrix.diagonal d * M = M * Matrix.diagonal v := by
      have h1 : A⁻¹ * (A * Matrix.diagonal d * A⁻¹) * B =
          A⁻¹ * (B * Matrix.diagonal v * B⁻¹) * B := by
        rw [hC_eq]
      calc
        Matrix.diagonal d * M
          = (A⁻¹ * A) * Matrix.diagonal d * (A⁻¹ * B) := by
              rw [nonsing_inv_mul _ hA, Matrix.one_mul]
        _ = A⁻¹ * (A * Matrix.diagonal d * A⁻¹) * B := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (B * Matrix.diagonal v * B⁻¹) * B := h1
        _ = (A⁻¹ * B) * Matrix.diagonal v * (B⁻¹ * B) := by simp only [Matrix.mul_assoc]
        _ = M * Matrix.diagonal v := by rw [nonsing_inv_mul _ hB, Matrix.mul_one]
    have hentry : ∀ k j : Fin m, d k * M k j = M k j * v j := fun k j => by
      have := congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => X k j) hdiag_comm
      simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this
    have hex_nz : ∀ j : Fin m, ∃ k : Fin m, M k j ≠ 0 := fun j => by
      by_contra hall
      push Not at hall
      let e : Fin m → ℝ := Pi.single j (1 : ℝ)
      have hcol : M *ᵥ e = 0 := by
        ext k
        simp only [mulVec, dotProduct]
        refine Finset.sum_eq_zero fun x _ => by
          by_cases hx : x = j <;> simp [e, hx, hall]
      have h0 : e = 0 := by
        calc
          e = (M⁻¹ * M) *ᵥ e := by
              rw [nonsing_inv_mul _ hM_det, one_mulVec]
          _ = M⁻¹ *ᵥ (M *ᵥ e) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hcol, mulVec_zero]
      have h1 := congrArg (fun x : Fin m → ℝ => x j) h0
      simp [e] at h1
    let f : Fin m → Fin m := fun j => Classical.choose (hex_nz j)
    have hf_nz : ∀ j, M (f j) j ≠ 0 := fun j => Classical.choose_spec (hex_nz j)
    have hv_eq : ∀ j, v j = d (f j) := fun j => by
      have h := hentry (f j) j
      exact mul_left_cancel₀ (hf_nz j) (by linarith)
    have hf_zero : ∀ k j, k ≠ f j → M k j = 0 := fun k j hne => by
      have h := hentry k j
      rw [hv_eq j] at h
      by_contra hM0
      have hd : d k = d (f j) := mul_right_cancel₀ hM0 (by linarith)
      exact hne (hd_inj hd)
    have hf_inj : Function.Injective f := fun j₁ j₂ heq => by
      by_contra hne
      let u : Fin m → ℝ := M (f j₁) j₂ • Pi.single j₁ 1 - M (f j₁) j₁ • Pi.single j₂ 1
      have hMu : M *ᵥ u = 0 := by
        ext k
        simp only [u, mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
          smul_eq_mul, mulVec_single, Matrix.col_apply, MulOpposite.op_one, one_smul]
        by_cases hk : k = f j₁
        · subst hk; ring
        · have h1 : M k j₁ = 0 := hf_zero k j₁ hk
          have h2 : M k j₂ = 0 := hf_zero k j₂ (heq ▸ hk)
          rw [h1, h2]; ring
      have hu0 : u = 0 := by
        calc
          u = (M⁻¹ * M) *ᵥ u := by rw [nonsing_inv_mul _ hM_det, one_mulVec]
          _ = M⁻¹ *ᵥ (M *ᵥ u) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hMu, mulVec_zero]
      have hu1 := congrArg (fun x : Fin m → ℝ => x j₁) hu0
      simp [u, hne] at hu1
      exact hf_nz j₂ (heq ▸ hu1)
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hM_diag : ∀ j, M (σ j) j = 1 := fun j => by
      have hv_calc : v j = ∑ k : Fin m, M k j * d k := by
        dsimp [v]
        rw [hB_eq, transpose_mul, ← mulVec_mulVec, hAy]
        simp [mulVec, dotProduct]
      have hsum : ∑ k : Fin m, M k j * d k = M (σ j) j * d (σ j) := by
        rw [Finset.sum_eq_single (σ j)]
        · intro k _ hk
          rw [hf_zero k j hk, zero_mul]
        · intro hk; exact absurd (Finset.mem_univ _) hk
      rw [hsum, hv_eq j] at hv_calc
      exact mul_right_cancel₀ (hd_ne (σ j)) (by simpa [σ] using hv_calc.symm)
    refine ⟨σ, fun i j => ?_⟩
    rw [hB_eq, Matrix.mul_apply]
    rw [Finset.sum_eq_single (σ j)]
    · rw [hM_diag j, mul_one]
    · intro k _ hk
      rw [hf_zero k j hk, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  · rintro ⟨σ, hB_perm⟩ y
    let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j => if k = σ j then 1 else 0
    have hB_eq : B = A * P := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
      · simp [P, hB_perm i j]
      · intro k _ hk; simp [P, hk]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    have hP_inv : P * Pᵀ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
      · by_cases hij : i = j
        · subst hij; simp [P]
        · simp [P, hij, Ne.symm hij]
      · intro k _ hk
        have hne : i ≠ σ k := fun h => hk (by subst h; simp)
        simp [P, hne]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    have hBinv : B⁻¹ = Pᵀ * A⁻¹ := by
      have hmul : B * (Pᵀ * A⁻¹) = 1 := by
        rw [hB_eq, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᵀ A⁻¹, hP_inv, Matrix.one_mul,
          mul_nonsing_inv _ hA]
      exact inv_eq_right_inv hmul
    have hdiag_eq : P * Matrix.diagonal (Bᵀ *ᵥ y) * Pᵀ = Matrix.diagonal (Aᵀ *ᵥ y) := by
      ext k l
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, transpose_apply, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm k)]
      · by_cases hkl : k = l
        · subst hkl
          simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, mul_one,
            Matrix.diagonal_apply_eq]
          simp [mulVec, dotProduct, hB_perm]
        · simp [Ne.symm hkl, Matrix.diagonal_apply_ne _ hkl]
      · intro r _ hr
        have hne : k ≠ σ r := fun h => hr (by subst h; simp)
        simp [hne]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    dsimp [evalC]
    calc
      A * Matrix.diagonal (Aᵀ *ᵥ y) * A⁻¹
        = A * (P * Matrix.diagonal (Bᵀ *ᵥ y) * Pᵀ) * A⁻¹ := by rw [hdiag_eq]
      _ = (A * P) * Matrix.diagonal (Bᵀ *ᵥ y) * (Pᵀ * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = B * Matrix.diagonal (Bᵀ *ᵥ y) * B⁻¹ := by rw [← hB_eq, ← hBinv]

private lemma eig_reconstruct {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsUnit A.det)
    (y lam : Fin m → ℝ) (q : Fin m → Fin m → ℝ)
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ j, lam j ≠ 0)
    (hq_ne : ∀ j, q j ≠ 0) (heig : ∀ j, evalC A y *ᵥ q j = lam j • q j) :
    ∃ σ : Equiv.Perm (Fin m), ∀ j i : Fin m, (lam j / (q j ⬝ᵥ y)) * q j i = A i (σ j) := by
  classical
  let r : Fin m → Fin m → ℝ := fun j => A⁻¹ *ᵥ q j
  have hr_ne : ∀ j, r j ≠ 0 := fun j hr0 => by
    have hq0 : q j = 0 := by
      calc
        q j = (A * A⁻¹) *ᵥ q j := by rw [mul_nonsing_inv _ hA, one_mulVec]
        _ = A *ᵥ r j := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hr0, mulVec_zero]
    exact hq_ne j hq0
  have hr_eig : ∀ j k, (Aᵀ *ᵥ y) k * r j k = lam j * r j k := fun j k => by
    have h1 : A⁻¹ *ᵥ (evalC A y *ᵥ q j) = A⁻¹ *ᵥ (lam j • q j) := congrArg (A⁻¹ *ᵥ ·) (heig j)
    have h2 : Matrix.diagonal (Aᵀ *ᵥ y) *ᵥ r j = lam j • r j := by
      dsimp [evalC, r] at h1 ⊢
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hA,
        Matrix.one_mul, ← mulVec_mulVec] at h1
      simpa [mulVec_smul] using h1
    have h3 := congrArg (fun x : Fin m → ℝ => x k) h2
    simpa [mulVec_diagonal] using h3
  have hex_nz : ∀ j, ∃ k, r j k ≠ 0 := fun j => by
    by_contra hall
    push Not at hall
    exact hr_ne j (funext hall)
  let f : Fin m → Fin m := fun j => Classical.choose (hex_nz j)
  have hf_nz : ∀ j, r j (f j) ≠ 0 := fun j => Classical.choose_spec (hex_nz j)
  have hAy_eq : ∀ j, (Aᵀ *ᵥ y) (f j) = lam j := fun j =>
    mul_right_cancel₀ (hf_nz j) (hr_eig j (f j))
  have hf_inj : Function.Injective f := fun j₁ j₂ heq => by
    apply hlam_inj
    rw [← hAy_eq j₁, ← hAy_eq j₂, heq]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hr_zero : ∀ j k, k ≠ σ j → r j k = 0 := fun j k hne => by
    by_contra hr0
    have hlam_k : (Aᵀ *ᵥ y) k = lam j := mul_right_cancel₀ hr0 (hr_eig j k)
    have hk_eq : f (σ.symm k) = k := σ.apply_symm_apply k
    have hj'_eq : lam (σ.symm k) = lam j := by
      rw [← hAy_eq (σ.symm k), hk_eq, hlam_k]
    exact hne (by rw [← hlam_inj hj'_eq]; simp [σ])
  have hq_eq : ∀ j i, q j i = A i (σ j) * r j (σ j) := fun j i => by
    have hAr : A *ᵥ r j = q j := by
      dsimp [r]
      rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec]
    rw [← hAr]
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single (σ j)]
    · intro k _ hk; rw [hr_zero j k hk, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ _) hk
  have hqy : ∀ j, q j ⬝ᵥ y = r j (σ j) * lam j := fun j => by
    calc
      q j ⬝ᵥ y = ∑ i : Fin m, (A i (σ j) * r j (σ j)) * y i := by
          simp only [dotProduct, hq_eq]
      _ = r j (σ j) * ∑ i : Fin m, A i (σ j) * y i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = r j (σ j) * (Aᵀ *ᵥ y) (σ j) := by
          simp [mulVec, dotProduct]
      _ = r j (σ j) * lam j := by rw [show (Aᵀ *ᵥ y) (σ j) = lam j from hAy_eq j]
  refine ⟨σ, fun j i => ?_⟩
  rw [hq_eq j i, hqy j]
  have hrj : r j (σ j) ≠ 0 := hf_nz j
  have hlj : lam j ≠ 0 := hlam_ne j
  field_simp [hrj, hlj]

end OMAProof_mo_76701

theorem OMA.solution : type_of% @OMA.S_mo_76701.main := by
  refine ⟨?_, ?_⟩
  · intro m A B hA hB
    exact OMAProof_mo_76701.perm_eq_iff A B hA hB
  · intro m A hA y lam q hlam_inj hlam_ne hq_ne heig
    exact OMAProof_mo_76701.eig_reconstruct A hA y lam q hlam_inj hlam_ne hq_ne heig
