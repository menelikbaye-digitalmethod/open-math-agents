import OMAStatements.S_mo_242037
import Mathlib

open OMA.S_mo_242037
open scoped ContDiff

private noncomputable def linFun {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin n, v k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k

private lemma linFun_apply {n : ℕ} (v x : Fin n → ℝ) :
    linFun v x = ∑ k : Fin n, v k * x k := by
  simp [linFun, ContinuousLinearMap.proj_apply]

private lemma linFun_single {n : ℕ} (v : Fin n → ℝ) (m : Fin n) :
    linFun v (Pi.single m 1) = v m := by
  rw [linFun_apply]
  simp [Pi.single_apply]

private lemma partialDeriv_const_mul_sin {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (k : Fin n)
    (x : Fin n → ℝ) :
    partialDeriv k (fun y => c * Real.sin (linFun v y)) x =
      (c * v k) * Real.cos (linFun v x) := by
  unfold partialDeriv
  have hf : HasFDerivAt (fun y => c * Real.sin (linFun v y))
      (c • (Real.cos (linFun v x) • linFun v)) x :=
    ((linFun v).hasFDerivAt.sin).const_mul c
  rw [hf.differentiableAt.lineDeriv_eq_fderiv, hf.fderiv]
  simp [linFun_single]
  ring

private lemma partialDeriv_const_mul_cos {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (k : Fin n)
    (x : Fin n → ℝ) :
    partialDeriv k (fun y => c * Real.cos (linFun v y)) x =
      -(c * v k) * Real.sin (linFun v x) := by
  unfold partialDeriv
  have hf : HasFDerivAt (fun y => c * Real.cos (linFun v y))
      (c • (-Real.sin (linFun v x) • linFun v)) x :=
    ((linFun v).hasFDerivAt.cos).const_mul c
  rw [hf.differentiableAt.lineDeriv_eq_fderiv, hf.fderiv]
  simp [linFun_single]
  ring

private lemma partialDeriv_partialDeriv_const_mul_sin {n : ℕ} (v : Fin n → ℝ) (c : ℝ)
    (m k : Fin n) (x : Fin n → ℝ) :
    partialDeriv m (partialDeriv k (fun y => c * Real.sin (linFun v y))) x =
      -(c * v k * v m) * Real.sin (linFun v x) := by
  have hfun : partialDeriv k (fun y => c * Real.sin (linFun v y)) =
      fun y => (c * v k) * Real.cos (linFun v y) := by
    ext y
    exact partialDeriv_const_mul_sin v c k y
  rw [hfun, partialDeriv_const_mul_cos]

private lemma laplacian_const_mul_sin {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    laplacian (fun y => c * Real.sin (linFun v y)) x =
      -(c * ∑ k : Fin n, v k ^ 2) * Real.sin (linFun v x) := by
  unfold laplacian
  simp_rw [partialDeriv_partialDeriv_const_mul_sin]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  have hsum : ∑ k : Fin n, c * v k * v k = c * ∑ k : Fin n, v k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsum]

private lemma exists_freq_vector {n : ℕ} (i j : Fin n) (C₀ C₁ : ℝ)
    (hC₀ : C₀ ≠ 0) (hC₁ : C₁ ≠ 0) (hij : i = j → C₀ * C₁ < 0) :
    ∃ v : Fin n → ℝ,
      0 < ∑ k : Fin n, v k ^ 2 ∧
      (∑ k : Fin n, v k ^ 2) ^ 2 = -(C₀ * C₁) * (v i * v j) := by
  by_cases h : i = j
  · subst h
    have hneg : 0 < -(C₀ * C₁) := by linarith [hij rfl]
    let r : ℝ := Real.sqrt (-(C₀ * C₁))
    refine ⟨r • Pi.single i 1, ?_, ?_⟩
    · have hsum : ∑ k : Fin n, ((r • Pi.single i (1 : ℝ)) k) ^ 2 = r ^ 2 := by
        simp [Pi.single_apply, Finset.sum_ite_eq']
      rw [hsum, Real.sq_sqrt (le_of_lt hneg)]
      exact hneg
    · have hsum : ∑ k : Fin n, ((r • Pi.single i (1 : ℝ)) k) ^ 2 = r ^ 2 := by
        simp [Pi.single_apply, Finset.sum_ite_eq']
      have hvi : (r • Pi.single i (1 : ℝ)) i = r := by simp
      rw [hsum, hvi, ← sq, Real.sq_sqrt (le_of_lt hneg)]
      ring
  · have hprod : C₀ * C₁ ≠ 0 := mul_ne_zero hC₀ hC₁
    have habs : 0 < |C₀ * C₁| := abs_pos.mpr hprod
    let a : ℝ := Real.sqrt |C₀ * C₁| / 2
    let b : ℝ := if 0 < C₀ * C₁ then -a else a
    let v : Fin n → ℝ := a • Pi.single i 1 + b • Pi.single j 1
    have hvi : v i = a := by simp [v, h]
    have hvj : v j = b := by simp [v, Ne.symm h]
    have ha2 : a ^ 2 = |C₀ * C₁| / 4 := by
      dsimp [a]
      rw [div_pow, Real.sq_sqrt (le_of_lt habs)]
      ring
    have hb2 : b ^ 2 = a ^ 2 := by
      dsimp [b]
      split_ifs <;> ring
    have hsum : ∑ k : Fin n, v k ^ 2 = a ^ 2 + b ^ 2 := by
      have hite : ∀ k : Fin n, v k ^ 2 =
          (if k = i then a ^ 2 else 0) + (if k = j then b ^ 2 else 0) := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp [v, h]
        · by_cases hkj : k = j
          · subst hkj
            simp [v, hki]
          · simp [v, hki, hkj]
      simp_rw [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine ⟨v, ?_, ?_⟩
    · rw [hsum, hb2, ha2]
      linarith
    · rw [hsum, hb2, hvi, hvj]
      dsimp [b]
      split_ifs with hpos
      · have habs_eq : |C₀ * C₁| = C₀ * C₁ := abs_of_pos hpos
        rw [habs_eq] at ha2
        nlinarith [ha2]
      · have hlt : C₀ * C₁ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hprod
        have habs_eq : |C₀ * C₁| = -(C₀ * C₁) := abs_of_neg hlt
        rw [habs_eq] at ha2
        nlinarith [ha2]

theorem OMA.solution : type_of% @OMA.S_mo_242037.main := by
  intro n i j C₀ C₁ hC₀ hC₁ hij
  obtain ⟨v, hS_pos, hS_eq⟩ := exists_freq_vector i j C₀ C₁ hC₀ hC₁ hij
  set S : ℝ := ∑ k : Fin n, v k ^ 2 with hS_def
  let Ω : Set (Fin n → ℝ) := {x | 0 < linFun v x ∧ linFun v x < Real.pi}
  let u₀ : (Fin n → ℝ) → ℝ := fun x => Real.sin (linFun v x)
  let u₁ : (Fin n → ℝ) → ℝ := fun x => (-(S / C₀)) * Real.sin (linFun v x)
  have hLv : linFun v v = S := by
    rw [linFun_apply, hS_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  let x₀ : Fin n → ℝ := (Real.pi / (2 * S)) • v
  have hLx₀ : linFun v x₀ = Real.pi / 2 := by
    simp only [x₀, map_smul, smul_eq_mul, hLv]
    have hS0 : S ≠ 0 := ne_of_gt hS_pos
    field_simp
  have hx₀ : x₀ ∈ Ω := by
    refine ⟨?_, ?_⟩ <;> rw [hLx₀] <;> linarith [Real.pi_pos]
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const (linFun v).continuous).inter
      (isOpen_lt (linFun v).continuous continuous_const)
  have hΩ_convex : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    have hx1 : 0 < linFun v x := hx.1
    have hx2 : linFun v x < Real.pi := hx.2
    have hy1 : 0 < linFun v y := hy.1
    have hy2 : linFun v y < Real.pi := hy.2
    refine ⟨?_, ?_⟩
    · simp only [map_add, map_smul, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
    · simp only [map_add, map_smul, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hΩ_closure : closure Ω = {x | 0 ≤ linFun v x ∧ linFun v x ≤ Real.pi} := by
    apply Set.Subset.antisymm
    · refine closure_minimal ?_ ?_
      · intro x hx
        exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      · exact (isClosed_le continuous_const (linFun v).continuous).inter
          (isClosed_le (linFun v).continuous continuous_const)
    · intro x hx
      rw [mem_closure_iff_seq_limit]
      refine ⟨fun m : ℕ => (1 - (1 / ((m : ℝ) + 2))) • x + (1 / ((m : ℝ) + 2)) • x₀, ?_, ?_⟩
      · intro m
        have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have ht0 : 0 < 1 / ((m : ℝ) + 2) := by positivity
        have ht1 : 1 / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one hm]
          linarith
        refine ⟨?_, ?_⟩
        · simp only [map_add, map_smul, smul_eq_mul, hLx₀]
          nlinarith [hx.1, Real.pi_pos]
        · simp only [map_add, map_smul, smul_eq_mul, hLx₀]
          nlinarith [hx.2, Real.pi_pos]
      · have hinv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h := h0.comp (Filter.tendsto_add_atTop_nat 1)
          refine h.congr fun m => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        have hcont : Continuous (fun t : ℝ => (1 - t) • x + t • x₀) := by fun_prop
        simpa [Function.comp_def] using (hcont.tendsto 0).comp hinv
  have hΩ_frontier : frontier Ω = {x | linFun v x = 0 ∨ linFun v x = Real.pi} := by
    ext x
    rw [frontier, hΩ_closure, hΩ_open.interior_eq]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Ω]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      by_cases h0 : linFun v x = 0
      · exact Or.inl h0
      · right
        have hgt : 0 < linFun v x := lt_of_le_of_ne h1 (Ne.symm h0)
        by_contra hne
        exact hnot ⟨hgt, lt_of_le_of_ne h2 hne⟩
    · rintro (h0 | hpi)
      · refine ⟨⟨by linarith, by linarith [Real.pi_pos]⟩, fun h => by linarith [h.1]⟩
      · refine ⟨⟨by linarith [Real.pi_pos], by linarith⟩, fun h => by linarith [h.2]⟩
  have hΩ_smooth : HasSmoothBoundary Ω := by
    refine ⟨fun x => linFun v x * (Real.pi - linFun v x), ?_, ?_, ?_, ?_⟩
    · exact (linFun v).contDiff.mul (contDiff_const.sub (linFun v).contDiff)
    · intro x
      simp only [Ω, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact mul_pos h1 (sub_pos.mpr h2)
      · intro hpos
        rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, sub_pos.mp h2⟩
        · linarith [Real.pi_pos]
    · intro x
      rw [hΩ_frontier]
      simp only [Set.mem_ofPred_eq, mul_eq_zero, sub_eq_zero]
      tauto
    · intro x hx
      have hfd : HasFDerivAt (fun y => linFun v y * (Real.pi - linFun v y))
          (linFun v x • (0 - linFun v) + (Real.pi - linFun v x) • linFun v) x :=
        (linFun v).hasFDerivAt.mul ((hasFDerivAt_const Real.pi x).sub (linFun v).hasFDerivAt)
      intro hzero
      have heval : fderiv ℝ (fun y => linFun v y * (Real.pi - linFun v y)) x v = 0 := by
        rw [hzero]
        simp
      rw [hfd.fderiv] at heval
      simp [hLv] at heval
      rw [hΩ_frontier] at hx
      rcases hx with h0 | hpi
      · rw [h0] at heval
        nlinarith [Real.pi_pos, hS_pos]
      · rw [hpi] at heval
        nlinarith [Real.pi_pos, hS_pos]
  refine ⟨Ω, u₀, u₁, hΩ_open, ⟨x₀, hx₀⟩, hΩ_convex, hΩ_smooth, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (linFun v).contDiff.sin
  · exact contDiff_const.mul (linFun v).contDiff.sin
  · refine ⟨x₀, hx₀, ?_⟩
    simp [u₀, hLx₀]
  · refine ⟨x₀, hx₀, ?_⟩
    simp only [u₁, hLx₀, Real.sin_pi_div_two, mul_one, neg_ne_zero]
    exact div_ne_zero (ne_of_gt hS_pos) hC₀
  · intro x hx
    rw [hΩ_frontier] at hx
    rcases hx with h0 | hpi
    · simp [u₀, u₁, h0]
    · simp [u₀, u₁, hpi]
  · intro x _
    have hu₀_eq : u₀ = fun y => 1 * Real.sin (linFun v y) := by
      ext y; simp [u₀]
    rw [laplacian_const_mul_sin, hu₀_eq, partialDeriv_partialDeriv_const_mul_sin]
    rw [← hS_def]
    have hcoeff : -(-(S / C₀) * S) = C₁ * -(1 * v j * v i) := by
      field_simp [hC₀]
      linarith [hS_eq]
    rw [hcoeff]
    ring
  · intro x _
    have hu₀_eq : u₀ = fun y => 1 * Real.sin (linFun v y) := by
      ext y; simp [u₀]
    rw [hu₀_eq, laplacian_const_mul_sin, ← hS_def]
    simp only [u₁]
    have hcoeff : -(1 * S) = C₀ * -(S / C₀) := by
      field_simp [hC₀]
    rw [hcoeff]
    ring
