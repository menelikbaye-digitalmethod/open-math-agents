import OMAStatements.S_mo_395121
import Mathlib

namespace OMA.S_mo_395121

open Filter Matrix
open scoped Topology MatrixOrder Matrix.Norms.L2Operator Kronecker

private lemma tendsto_det_of_entrywise {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {M : α → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    (hM : ∀ i j, Tendsto (fun t => M t i j) l (𝓝 (M₀ i j))) :
    Tendsto (fun t => (M t).det) l (𝓝 M₀.det) := by
  simp only [Matrix.det_apply]
  apply tendsto_finset_sum
  intro σ _
  have hprod : Tendsto (fun t => ∏ i : ι, M t (σ i) i) l (𝓝 (∏ i : ι, M₀ (σ i) i)) :=
    tendsto_finset_prod _ fun i _ => hM (σ i) i
  exact hprod.const_smul (Equiv.Perm.sign σ)

private lemma tendsto_inv_entrywise {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {l : Filter α} {M : α → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    (hM : ∀ i j, Tendsto (fun t => M t i j) l (𝓝 (M₀ i j))) (hdet : M₀.det ≠ 0) :
    (∀ᶠ t in l, (M t).det ≠ 0) ∧
    (∀ i j, Tendsto (fun t => (M t)⁻¹ i j) l (𝓝 (M₀⁻¹ i j))) := by
  have hdet_t : Tendsto (fun t => (M t).det) l (𝓝 M₀.det) := tendsto_det_of_entrywise hM
  refine ⟨hdet_t.eventually_ne hdet, fun i j => ?_⟩
  have hadj : Tendsto (fun t => (M t).adjugate i j) l (𝓝 (M₀.adjugate i j)) := by
    simp only [Matrix.adjugate_apply]
    apply tendsto_det_of_entrywise
    intro r c
    by_cases hr : r = j
    · subst hr
      simpa [Matrix.updateRow_self] using tendsto_const_nhds
    · simpa [Matrix.updateRow_ne hr] using hM r c
  have hinv_det : Tendsto (fun t => (M t).det⁻¹) l (𝓝 M₀.det⁻¹) := hdet_t.inv₀ hdet
  have hmul := hinv_det.mul hadj
  simpa [Matrix.inv_def, smul_eq_mul] using hmul

private lemma trace_transpose_mul_self {n : ℕ} (X : Mat n) :
    (Xᵀ * X).trace = ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
  rw [Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma trace_mul_transpose_self {n : ℕ} (X : Mat n) :
    (X * Xᵀ).trace = ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma gram_posDef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : (gram A).det ≠ 0) :
    (gram A).PosDef := by
  have hpsd : (gram A).PosSemidef := by
    simpa [gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  exact hpsd.posDef_iff_det_ne_zero.mpr hA

private lemma root_props {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : (gram A).det ≠ 0) :
    (root A).PosDef ∧ (root A)ᵀ = root A ∧ root A * root A = (gram A)⁻¹ := by
  have hB : (gram A)⁻¹.PosDef := (gram_posDef A hA).inv
  have hBnn : 0 ≤ (gram A)⁻¹ := hB.posSemidef.nonneg
  have hSpsd : (root A).PosSemidef := (CFC.sqrt_nonneg (gram A)⁻¹).posSemidef
  have hSsq : root A * root A = (gram A)⁻¹ := CFC.sqrt_mul_sqrt_self (gram A)⁻¹ hBnn
  have hSdet : (root A).det ≠ 0 := by
    intro h0
    have hBdet := congrArg Matrix.det hSsq
    rw [Matrix.det_mul, h0, zero_mul] at hBdet
    exact hB.det_pos.ne' hBdet.symm
  have hSpos : (root A).PosDef := hSpsd.posDef_iff_det_ne_zero.mpr hSdet
  have hSt : (root A)ᵀ = root A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSpos.isHermitian.eq
  exact ⟨hSpos, hSt, hSsq⟩

private lemma kronecker_sylvester_mulVec {n : ℕ} (S Y X : Mat n) :
    (((1 : Mat n) ⊗ₖ S + Yᵀ ⊗ₖ (1 : Mat n)) *ᵥ X.vec) = (S * X + X * Y).vec := by
  rw [Matrix.add_mulVec, Matrix.kronecker_mulVec_vec, Matrix.kronecker_mulVec_vec,
    Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_transpose]
  ext ⟨j, i⟩
  rfl

private lemma kroneckerSum_det_ne_zero {n : ℕ} {S : Mat n} (hS : S.PosDef) :
    (kroneckerSum S).det ≠ 0 := by
  have hSnn : 0 ≤ S := hS.posSemidef.nonneg
  have hRpsd : (CFC.sqrt S).PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  have hRsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hSnn
  have hRt : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRpsd.isHermitian.eq
  have hRdet : (CFC.sqrt S).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hRsq
    rw [Matrix.det_mul, h0, zero_mul] at this
    exact hS.det_pos.ne' this.symm
  have hinj : ∀ v : Fin n × Fin n → ℝ, kroneckerSum S *ᵥ v = 0 → v = 0 := by
    intro v hv
    let X : Mat n := fun i j => v (j, i)
    have hXv : X.vec = v := by ext ⟨j, i⟩; rfl
    rw [← hXv, kroneckerSum, kronecker_sylvester_mulVec] at hv
    have hSX : S * X + X * S = 0 := by
      ext i j
      exact congrFun hv (j, i)
    have htr0 : (Xᵀ * (S * X + X * S)).trace = 0 := by rw [hSX, Matrix.mul_zero, Matrix.trace_zero]
    rw [Matrix.mul_add, Matrix.trace_add] at htr0
    have h1 : (Xᵀ * (S * X)).trace = ∑ i : Fin n, ∑ j : Fin n, ((CFC.sqrt S * X) i j) ^ 2 := by
      have heq : Xᵀ * (S * X) = (CFC.sqrt S * X)ᵀ * (CFC.sqrt S * X) := by
        rw [Matrix.transpose_mul, hRt, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt S), hRsq]
      rw [heq, trace_transpose_mul_self]
    have h2 : (Xᵀ * (X * S)).trace = ∑ i : Fin n, ∑ j : Fin n, ((X * CFC.sqrt S) i j) ^ 2 := by
      have heq : (Xᵀ * (X * S)).trace = ((X * CFC.sqrt S) * (X * CFC.sqrt S)ᵀ).trace := by
        rw [Matrix.transpose_mul, hRt, Matrix.mul_assoc X (CFC.sqrt S), ← Matrix.mul_assoc (CFC.sqrt S),
          hRsq, Matrix.trace_mul_comm Xᵀ, Matrix.mul_assoc]
      rw [heq, trace_mul_transpose_self]
    rw [h1, h2] at htr0
    have hsum1_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((CFC.sqrt S * X) i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum2_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((X * CFC.sqrt S) i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum1_zero : ∑ i : Fin n, ∑ j : Fin n, ((CFC.sqrt S * X) i j) ^ 2 = 0 := by linarith
    have hRX0 : CFC.sqrt S * X = 0 := by
      ext i j
      have hrow : ∑ j' : Fin n, ((CFC.sqrt S * X) i j') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
          hsum1_zero i (Finset.mem_univ i)
      have hent : ((CFC.sqrt S * X) i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hrow j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hent
    have hX0 : X = 0 := by
      have := congrArg (fun M => (CFC.sqrt S)⁻¹ * M) hRX0
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hRdet),
        Matrix.one_mul, Matrix.mul_zero] at this
      exact this
    rw [← hXv, hX0]
    ext ⟨j, i⟩
    rfl
  intro hdet0
  obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hvne (hinj v hv0)

private lemma frob_mul_le {n : ℕ} (P Q : Mat n) :
    ∑ i : Fin n, ∑ j : Fin n, ((P * Q) i j) ^ 2 ≤
      (∑ i : Fin n, ∑ k : Fin n, (P i k) ^ 2) * (∑ k : Fin n, ∑ j : Fin n, (Q k j) ^ 2) := by
  have hstep : ∀ i j : Fin n, ((P * Q) i j) ^ 2 ≤
      (∑ k : Fin n, (P i k) ^ 2) * (∑ k : Fin n, (Q k j) ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => P i k) (fun k => Q k j)
  calc ∑ i : Fin n, ∑ j : Fin n, ((P * Q) i j) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, (P i k) ^ 2) * (∑ k : Fin n, (Q k j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hstep i j
    _ = (∑ i : Fin n, ∑ k : Fin n, (P i k) ^ 2) * (∑ j : Fin n, ∑ k : Fin n, (Q k j) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : Fin n, ∑ k : Fin n, (P i k) ^ 2) * (∑ k : Fin n, ∑ j : Fin n, (Q k j) ^ 2) := by
        rw [Finset.sum_comm (f := fun j k => (Q k j) ^ 2)]

private lemma gram_add_smul {m n : ℕ} (A E : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    gram (A + t • E) = gram A + t • (Eᵀ * A + Aᵀ * E) + (t ^ 2) • (Eᵀ * E) := by
  unfold gram
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, smul_add]
  abel

private lemma tendsto_gram_entry {m n : ℕ} (A E : Matrix (Fin m) (Fin n) ℝ) (p q : Fin n) :
    Tendsto (fun t : ℝ => gram (A + t • E) p q) (𝓝 0) (𝓝 (gram A p q)) := by
  have hfun : (fun t : ℝ => gram (A + t • E) p q) =
      fun t => gram A p q + t * (Eᵀ * A + Aᵀ * E) p q + t ^ 2 * (Eᵀ * E) p q := by
    funext t
    rw [gram_add_smul]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  have hcont : Continuous (fun t : ℝ => gram A p q + t * (Eᵀ * A + Aᵀ * E) p q + t ^ 2 * (Eᵀ * E) p q) :=
    (continuous_const.add (continuous_id.mul continuous_const)).add
      ((continuous_pow 2).mul continuous_const)
  simpa using hcont.tendsto 0

private lemma tendsto_root_entry_at_zero {m n : ℕ} (A E : Matrix (Fin m) (Fin n) ℝ)
    (hA : (gram A).det ≠ 0) :
    ∀ i j : Fin n, Tendsto (fun t : ℝ => root (A + t • E) i j) (𝓝 (0 : ℝ)) (𝓝 (root A i j)) := by
  set S := root A
  set B := (gram A)⁻¹
  obtain ⟨hSpos, hSt, hSsq⟩ := root_props A hA
  have hSt' : Sᵀ = S := hSt
  have hSsq' : S * S = B := hSsq
  have hSnn : 0 ≤ S := hSpos.posSemidef.nonneg
  obtain ⟨hdet_ev, hinv_entry⟩ := tendsto_inv_entrywise (tendsto_gram_entry A E) hA
  let R := CFC.sqrt S
  have hRpsd : R.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  have hRsq : R * R = S := CFC.sqrt_mul_sqrt_self S hSnn
  have hRt : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hRpsd.isHermitian.eq
  have hRdet : R.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hRsq
    rw [Matrix.det_mul, h0, zero_mul] at this
    exact hSpos.det_pos.ne' this.symm
  let M_R : ℝ := ∑ k : Fin n, ∑ j : Fin n, (R⁻¹ k j) ^ 2
  have hMR_nonneg : 0 ≤ M_R :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let c : ℝ := (2 * (M_R + 1))⁻¹
  have hc_pos : 0 < c := by positivity
  have hfrob_bound : ∀ᶠ t : ℝ in 𝓝 0,
      ∑ i : Fin n, ∑ j : Fin n, ((root (A + t • E) - S) i j) ^ 2 ≤
        (4 * c ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (((gram (A + t • E))⁻¹ - B) i j) ^ 2 := by
    filter_upwards [hdet_ev] with t ht
    obtain ⟨hspos, hst, hssq⟩ := root_props (A + t • E) ht
    have hsnn : 0 ≤ root (A + t • E) := hspos.posSemidef.nonneg
    set Δ := root (A + t • E) - S
    set F := (gram (A + t • E))⁻¹ - B
    have hΔt : Δᵀ = Δ := by simp [Δ, Matrix.transpose_sub, hst, hSt']
    have hident : root (A + t • E) * Δ + Δ * S = F := by
      simp only [Δ, F, Matrix.mul_sub, Matrix.sub_mul, hssq, hSsq']
      abel
    have htr : (Δ * (root (A + t • E) * Δ)).trace + (Δ * (Δ * S)).trace = (Δ * F).trace := by
      rw [← Matrix.trace_add, ← Matrix.mul_add, hident]
    let Q := CFC.sqrt (root (A + t • E))
    have hQpsd : Q.PosSemidef := (CFC.sqrt_nonneg (root (A + t • E))).posSemidef
    have hQsq : Q * Q = root (A + t • E) := CFC.sqrt_mul_sqrt_self (root (A + t • E)) hsnn
    have hQt : Qᵀ = Q := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQpsd.isHermitian.eq
    have htr1_nonneg : 0 ≤ (Δ * (root (A + t • E) * Δ)).trace := by
      have heq : Δ * (root (A + t • E) * Δ) = (Q * Δ)ᵀ * (Q * Δ) := by
        rw [Matrix.transpose_mul, hQt, hΔt, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQsq]
      rw [heq, trace_transpose_mul_self]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have htr2 : (Δ * (Δ * S)).trace = ∑ i : Fin n, ∑ j : Fin n, ((Δ * R) i j) ^ 2 := by
      have heq : (Δ * (Δ * S)).trace = ((Δ * R) * (Δ * R)ᵀ).trace := by
        rw [Matrix.transpose_mul, hRt, hΔt, Matrix.mul_assoc Δ R, ← Matrix.mul_assoc R,
          hRsq, Matrix.trace_mul_comm Δ, Matrix.mul_assoc]
      rw [heq, trace_mul_transpose_self]
    have hΔ_eq : Δ = (Δ * R) * R⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hRdet), Matrix.mul_one]
    have hΔ_frob : ∑ i : Fin n, ∑ j : Fin n, (Δ i j) ^ 2 ≤
        (∑ i : Fin n, ∑ j : Fin n, ((Δ * R) i j) ^ 2) * M_R := by
      conv_lhs => rw [hΔ_eq]
      exact frob_mul_le (Δ * R) R⁻¹
    have htr2_lower : 2 * c * ∑ i : Fin n, ∑ j : Fin n, (Δ i j) ^ 2 ≤ (Δ * (Δ * S)).trace := by
      rw [htr2]
      have hpos : 0 < M_R + 1 := by linarith
      have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((Δ * R) i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hle1 : ∑ i : Fin n, ∑ j : Fin n, (Δ i j) ^ 2 ≤
          (∑ i : Fin n, ∑ j : Fin n, ((Δ * R) i j) ^ 2) * (M_R + 1) := by nlinarith
      have h2c : 2 * c = (M_R + 1)⁻¹ := by unfold c; field_simp
      rw [h2c]
      exact (inv_mul_le_iff₀ hpos).mpr (by linarith)
    have hFt : Fᵀ = F := by
      have hBt : Bᵀ = B := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (gram_posDef A hA).inv.isHermitian.eq
      have hft : ((gram (A + t • E))⁻¹)ᵀ = (gram (A + t • E))⁻¹ := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (gram_posDef (A + t • E) ht).inv.isHermitian.eq
      simp [F, Matrix.transpose_sub, hBt, hft]
    have htr_rhs : (Δ * F).trace ≤
        c * (∑ i : Fin n, ∑ j : Fin n, (Δ i j) ^ 2) +
          (4 * c)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, (F i j) ^ 2) := by
      have htr_exp : (Δ * F).trace = ∑ i : Fin n, ∑ j : Fin n, Δ i j * F i j := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hFji : F j i = F i j := by
          have := congrFun (congrFun hFt i) j
          simpa [Matrix.transpose_apply] using this
        rw [hFji]
      rw [htr_exp, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hsq : 0 ≤ (2 * c * Δ i j - F i j) ^ 2 := sq_nonneg _
      have h4c : 0 < 4 * c := by positivity
      have h1 : 4 * c * (c * (Δ i j) ^ 2 + (4 * c)⁻¹ * (F i j) ^ 2) =
          4 * c * (c * (Δ i j) ^ 2) + (F i j) ^ 2 := by field_simp
      nlinarith
    have hcomb : c * ∑ i : Fin n, ∑ j : Fin n, (Δ i j) ^ 2 ≤
        (4 * c)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (F i j) ^ 2 := by linarith
    have hfinal : (4 * c ^ 2)⁻¹ = c⁻¹ * (4 * c)⁻¹ := by field_simp
    rw [hfinal, mul_assoc]
    exact (le_inv_mul_iff₀ hc_pos).mpr hcomb
  have hF_zero : Tendsto (fun t : ℝ => (4 * c ^ 2)⁻¹ *
      ∑ i : Fin n, ∑ j : Fin n, (((gram (A + t • E))⁻¹ - B) i j) ^ 2) (𝓝 0) (𝓝 0) := by
    have hsum : Tendsto (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n, (((gram (A + t • E))⁻¹ - B) i j) ^ 2)
        (𝓝 0) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ) := by simp
      rw [h0]
      apply tendsto_finset_sum
      intro i _
      apply tendsto_finset_sum
      intro j _
      have hsub : Tendsto (fun t : ℝ => (gram (A + t • E))⁻¹ i j - B i j) (𝓝 0) (𝓝 0) := by
        simpa [B] using (hinv_entry i j).sub (tendsto_const_nhds (x := B i j))
      simpa using hsub.pow 2
    simpa only [mul_zero] using hsum.const_mul (4 * c ^ 2)⁻¹
  intro i j
  have hsq_zero : Tendsto (fun t : ℝ => ((root (A + t • E) - S) i j) ^ 2) (𝓝 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF_zero
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [hfrob_bound] with t ht
      have hrow : ((root (A + t • E) - S) i j) ^ 2 ≤
          ∑ j' : Fin n, ((root (A + t • E) - S) i j') ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hall : ∑ j' : Fin n, ((root (A + t • E) - S) i j') ^ 2 ≤
          ∑ i' : Fin n, ∑ j' : Fin n, ((root (A + t • E) - S) i' j') ^ 2 :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact (hrow.trans hall).trans ht
  have habs_zero : Tendsto (fun t : ℝ => |(root (A + t • E) - S) i j|) (𝓝 0) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  have hdiff_zero : Tendsto (fun t : ℝ => root (A + t • E) i j - S i j) (𝓝 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_zero)
  simpa using hdiff_zero.add_const (S i j)

private lemma main_proof : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : (gram A).det ≠ 0)
    (d : Fin n → ℝ) (i : Fin m) (j : Fin n),
    let E := Matrix.single i j (1 : ℝ)
    let B := (gram A)⁻¹
    let S := root A
    let G := -(B * (Eᵀ * A + Aᵀ * E) * B)
    let H := solve S G
    let D := Matrix.diagonal d
    HasDerivAt (fun t : ℝ => root (A + t • E) * D * root (A + t • E))
      (H * D * S + S * D * H) 0 := by
  intro m n A hA d i j
  dsimp only
  set E := Matrix.single i j (1 : ℝ)
  set B := (gram A)⁻¹
  set S := root A
  set G := -(B * (Eᵀ * A + Aᵀ * E) * B)
  set H := solve S G
  set D := Matrix.diagonal d
  obtain ⟨hSpos, -, hSsq⟩ := root_props A hA
  have hSsq' : S * S = B := hSsq
  obtain ⟨hdet_ev, hinv_entry⟩ := tendsto_inv_entrywise (tendsto_gram_entry A E) hA
  have hf_slope : ∀ p q : Fin n,
      Tendsto (fun t : ℝ => t⁻¹ * ((gram (A + t • E))⁻¹ p q - B p q)) (𝓝[≠] 0) (𝓝 (G p q)) := by
    have hM_slope : ∀ p q : Fin n,
        Tendsto (fun t : ℝ => t⁻¹ * (gram (A + t • E) p q - gram A p q)) (𝓝[≠] 0)
          (𝓝 ((Eᵀ * A + Aᵀ * E) p q)) := by
      intro p q
      have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
          t⁻¹ * (gram (A + t • E) p q - gram A p q) =
            (Eᵀ * A + Aᵀ * E) p q + t * (Eᵀ * E) p q := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := ht
        rw [gram_add_smul]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [ht0]
        ring
      have hlim : Tendsto (fun t : ℝ => (Eᵀ * A + Aᵀ * E) p q + t * (Eᵀ * E) p q)
          (𝓝[≠] 0) (𝓝 ((Eᵀ * A + Aᵀ * E) p q + 0 * (Eᵀ * E) p q)) := by
        exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at hlim
      exact hlim.congr' (hev.mono fun _ h => h.symm)
    intro p q
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ * ((gram (A + t • E))⁻¹ p q - B p q) =
          -(∑ r : Fin n, ∑ s : Fin n,
            B p r * (t⁻¹ * (gram (A + t • E) r s - gram A r s)) * (gram (A + t • E))⁻¹ s q) := by
      have hdet_nhds : ∀ᶠ t : ℝ in 𝓝[≠] 0, (gram (A + t • E)).det ≠ 0 :=
        hdet_ev.filter_mono nhdsWithin_le_nhds
      filter_upwards [hdet_nhds] with t ht
      have hdiff : (gram (A + t • E))⁻¹ - B =
          -(B * (gram (A + t • E) - gram A) * (gram (A + t • E))⁻¹) := by
        have h1 : B * gram A = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)
        have h2 : gram (A + t • E) * (gram (A + t • E))⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)
        calc (gram (A + t • E))⁻¹ - B
            = (B * gram A) * (gram (A + t • E))⁻¹ - B * (gram (A + t • E) * (gram (A + t • E))⁻¹) := by
              rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
          _ = -(B * (gram (A + t • E) - gram A) * (gram (A + t • E))⁻¹) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
              abel
      have hcent := congrFun (congrFun hdiff p) q
      rw [Matrix.sub_apply] at hcent
      rw [hcent]
      simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.sub_apply, mul_neg, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      ring
    have hlim : Tendsto (fun t : ℝ => -(∑ r : Fin n, ∑ s : Fin n,
        B p r * (t⁻¹ * (gram (A + t • E) r s - gram A r s)) * (gram (A + t • E))⁻¹ s q))
        (𝓝[≠] 0) (𝓝 (G p q)) := by
      have hsum : Tendsto (fun t : ℝ => ∑ r : Fin n, ∑ s : Fin n,
          B p r * (t⁻¹ * (gram (A + t • E) r s - gram A r s)) * (gram (A + t • E))⁻¹ s q)
          (𝓝[≠] 0) (𝓝 (∑ r : Fin n, ∑ s : Fin n, B p r * (Eᵀ * A + Aᵀ * E) r s * B s q)) := by
        apply tendsto_finset_sum
        intro r _
        apply tendsto_finset_sum
        intro s _
        have h1 := (hM_slope r s).const_mul (B p r)
        exact h1.mul ((hinv_entry s q).mono_left nhdsWithin_le_nhds)
      have hGeq : G p q = -(∑ r : Fin n, ∑ s : Fin n, B p r * (Eᵀ * A + Aᵀ * E) r s * B s q) := by
        simp only [G, Matrix.neg_apply, Matrix.mul_apply, Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
      rw [hGeq]
      exact hsum.neg
    exact hlim.congr' (hev.mono fun _ h => h.symm)
  have hroot_entry : ∀ p q : Fin n,
      Tendsto (fun t : ℝ => root (A + t • E) p q) (𝓝 0) (𝓝 (S p q)) :=
    tendsto_root_entry_at_zero A E hA
  let K : Mat n → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    fun Y => (1 : Mat n) ⊗ₖ S + Yᵀ ⊗ₖ (1 : Mat n)
  have hK_entry : ∀ a b : Fin n × Fin n,
      Tendsto (fun t : ℝ => K (root (A + t • E)) a b) (𝓝 0) (𝓝 (K S a b)) := by
    intro ⟨a1, a2⟩ ⟨b1, b2⟩
    simp only [K, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    exact tendsto_const_nhds.add ((hroot_entry b1 a1).mul tendsto_const_nhds)
  have hKS_det : (K S).det ≠ 0 := kroneckerSum_det_ne_zero hSpos
  obtain ⟨hKdet_ev, hKinv_entry⟩ := tendsto_inv_entrywise hK_entry hKS_det
  have hroot_slope : ∀ p q : Fin n,
      Tendsto (fun t : ℝ => t⁻¹ * (root (A + t • E) p q - S p q)) (𝓝[≠] 0) (𝓝 (H p q)) := by
    intro p q
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        t⁻¹ * (root (A + t • E) p q - S p q) =
          ∑ ab : Fin n × Fin n,
            (K (root (A + t • E)))⁻¹ (q, p) ab *
              (t⁻¹ * ((gram (A + t • E))⁻¹ ab.2 ab.1 - B ab.2 ab.1)) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, (gram (A + t • E)).det ≠ 0 :=
        hdet_ev.filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, (K (root (A + t • E))).det ≠ 0 :=
        hKdet_ev.filter_mono nhdsWithin_le_nhds
      filter_upwards [h1, h2] with t ht hKt
      obtain ⟨-, -, hssq⟩ := root_props (A + t • E) ht
      have hlin : K (root (A + t • E)) *ᵥ (t⁻¹ • (root (A + t • E) - S)).vec =
          (t⁻¹ • ((gram (A + t • E))⁻¹ - B)).vec := by
        rw [kronecker_sylvester_mulVec]
        congr 1
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
        congr 1
        simp only [Matrix.mul_sub, Matrix.sub_mul, hssq, hSsq']
        abel
      have hsol := congrArg (fun v => (K (root (A + t • E)))⁻¹ *ᵥ v) hlin
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hKt),
        Matrix.one_mulVec] at hsol
      have hent := congrFun hsol (q, p)
      simpa [Matrix.vec, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul] using hent
    have hlim : Tendsto (fun t : ℝ => ∑ ab : Fin n × Fin n,
        (K (root (A + t • E)))⁻¹ (q, p) ab *
          (t⁻¹ * ((gram (A + t • E))⁻¹ ab.2 ab.1 - B ab.2 ab.1)))
        (𝓝[≠] 0) (𝓝 (H p q)) := by
      have hHeq : H p q = ∑ ab : Fin n × Fin n, (K S)⁻¹ (q, p) ab * G ab.2 ab.1 := by
        simp [H, solve, K, kroneckerSum, Matrix.mulVec, dotProduct, Matrix.vec]
      rw [hHeq]
      apply tendsto_finset_sum
      intro ab _
      exact ((hKinv_entry (q, p) ab).mono_left nhdsWithin_le_nhds).mul (hf_slope ab.2 ab.1)
    exact hlim.congr' (hev.mono fun _ h => h.symm)
  -- Final product rule directly on Matrix (Fin n) (Fin n) ℝ via entrywise slope limit!
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, add_zero]
  change Tendsto (fun t : ℝ => fun p q : Fin n =>
      (t⁻¹ • (root (A + t • E) * D * root (A + t • E) - S * D * S)) p q)
    (𝓝[≠] 0) (𝓝 (fun p q : Fin n => (H * D * S + S * D * H) p q))
  rw [tendsto_pi_nhds]
  intro p
  rw [tendsto_pi_nhds]
  intro q
  have hdecomp : ∀ t : ℝ,
      (t⁻¹ • (root (A + t • E) * D * root (A + t • E) - S * D * S)) p q =
        (∑ r : Fin n, ∑ s : Fin n,
          (t⁻¹ * (root (A + t • E) p r - S p r)) * D r s * root (A + t • E) s q) +
        (∑ r : Fin n, ∑ s : Fin n,
          S p r * D r s * (t⁻¹ * (root (A + t • E) s q - S s q))) := by
    intro t
    have hmat : t⁻¹ • (root (A + t • E) * D * root (A + t • E) - S * D * S) =
        (t⁻¹ • (root (A + t • E) - S)) * D * root (A + t • E) +
          S * D * (t⁻¹ • (root (A + t • E) - S)) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
      congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hmat]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  simp_rw [hdecomp]
  have h1 : Tendsto (fun t : ℝ => ∑ r : Fin n, ∑ s : Fin n,
      (t⁻¹ * (root (A + t • E) p r - S p r)) * D r s * root (A + t • E) s q)
      (𝓝[≠] 0) (𝓝 ((H * D * S) p q)) := by
    have hEq : (H * D * S) p q = ∑ r : Fin n, ∑ s : Fin n, H p r * D r s * S s q := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hEq]
    apply tendsto_finset_sum
    intro r _
    apply tendsto_finset_sum
    intro s _
    exact ((hroot_slope p r).mul_const (D r s)).mul ((hroot_entry s q).mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun t : ℝ => ∑ r : Fin n, ∑ s : Fin n,
      S p r * D r s * (t⁻¹ * (root (A + t • E) s q - S s q)))
      (𝓝[≠] 0) (𝓝 ((S * D * H) p q)) := by
    have hEq : (S * D * H) p q = ∑ r : Fin n, ∑ s : Fin n, S p r * D r s * H s q := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hEq]
    apply tendsto_finset_sum
    intro r _
    apply tendsto_finset_sum
    intro s _
    exact (hroot_slope s q).const_mul (S p r * D r s)
  simpa [Matrix.add_apply] using h1.add h2

end OMA.S_mo_395121

theorem OMA.solution : type_of% @OMA.S_mo_395121.main := OMA.S_mo_395121.main_proof
