import OMAStatements.S_mo_483076
import Mathlib

open Finset OMA.S_mo_483076

private lemma norm_sub_single_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ‖x - EuclideanSpace.single i 1‖ ^ 2 = (∑ j, (x j) ^ 2) - 2 * x i + 1 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, PiLp.single_apply]
  simp_rw [sub_sq]
  rw [sum_add_distrib, sum_sub_distrib]
  simp [mul_ite, apply_ite (fun a : ℝ => a ^ 2), eq_comm]

private lemma sharp_example (d : ℕ) (hd : 0 < d) :
    ∃ c : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ s : Finset (Fin (d + 1)), s.card ≤ d → ∃ x, ∀ i ∈ s, dist x (c i) ≤ 1) ∧
      ¬ ∃ x, ∀ i, dist x (c i) ≤ 1 := by
  classical
  let J := Fin (d + 1)
  let M := EuclideanSpace ℝ J
  let L : M →ₗ[ℝ] ℝ := ∑ i : J, EuclideanSpace.projₗ i
  let H := L.ker
  let a : ℝ := d
  let b : ℝ := a + 1
  have ha : 0 < a := by
    change 0 < (d : ℝ)
    exact_mod_cast hd
  have hb : 0 < b := by dsimp [b]; linarith
  have hab : a < b := by dsimp [b]; linarith
  have hL (x : M) : L x = ∑ i : J, x i := by
    simp only [L, LinearMap.sum_apply]
    rfl
  let v (i : J) : M := EuclideanSpace.single i 1
  have hv (i : J) : L (v i) = 1 := by
    rw [hL]
    simp only [v, PiLp.single_apply]
    rw [sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  let μ : M := WithLp.toLp 2 (fun _ : J => b⁻¹)
  have hμ_coord (j : J) : μ j = b⁻¹ := rfl
  have hμ : L μ = 1 := by
    rw [hL]
    simp [hμ_coord, J, show ((d + 1 : ℕ) : ℝ) = b by simp [a, b], hb.ne']
  have hH : Module.finrank ℝ H = d := by
    have hsur : Function.Surjective L := by
      intro t
      exact ⟨t • v (0 : J), by simp [hv]⟩
    have hf := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at hf
    change 1 + Module.finrank ℝ H = d + 1 at hf
    omega
  let e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ H).reindex (finCongr hH)).repr
  let s : ℝ := ((1 - a⁻¹) + (1 - b⁻¹)) / 2
  have hgap : b⁻¹ < a⁻¹ := (inv_lt_inv₀ hb ha).2 hab
  have hslo : 1 - a⁻¹ < s := by dsimp [s]; linarith
  have hshi : s < 1 - b⁻¹ := by dsimp [s]; linarith
  have hnon : 0 ≤ 1 - a⁻¹ := by
    have h : 1 ≤ a := by
      change 1 ≤ (d : ℝ)
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd.ne')
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  let r := Real.sqrt s
  have hr : 0 < r := Real.sqrt_pos.2 (hnon.trans_lt hslo)
  have hrsq : r ^ 2 = s := Real.sq_sqrt (hnon.trans hslo.le)
  let center (i : J) : H := ⟨v i - μ, LinearMap.mem_ker.mpr (by simp [hv, hμ])⟩
  let place (y : H) : EuclideanSpace ℝ (Fin d) := e (r⁻¹ • y)
  have hdist (x y : H) : dist (place x) (place y) = r⁻¹ * ‖(x : M) - (y : M)‖ := by
    rw [show dist (place x) (place y) = dist (r⁻¹ • x) (r⁻¹ • y) from e.isometry.dist_eq _ _,
      dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    rfl
  refine ⟨fun i => place (center i), ?_, ?_⟩
  · intro I hI
    have hproper : I ≠ univ := by
      intro he
      simp [he] at hI
    have hex : ∃ j : J, j ∉ I := by
      by_contra! h
      exact hproper (eq_univ_of_forall h)
    obtain ⟨j, hj⟩ := hex
    let u : M := WithLp.toLp 2 (fun i : J => if i = j then 0 else a⁻¹)
    have hu (i : J) : u i = if i = j then 0 else a⁻¹ := rfl
    have sumU (m : ℕ) (hm : 0 < m) :
        ∑ i : J, (u i) ^ m = a * (a⁻¹) ^ m := by
      rw [← sum_erase_add _ _ (mem_univ j)]
      have hsum : ∑ i ∈ (univ : Finset J).erase j, (u i) ^ m =
          ∑ _i ∈ (univ : Finset J).erase j, (a⁻¹) ^ m := by
        apply sum_congr rfl
        intro i hi
        simp [hu, (mem_erase.mp hi).1]
      rw [hsum]
      simp [hu, hm.ne', J, a]
    have huSum : L u = 1 := by
      rw [hL]
      simpa [ha.ne'] using sumU 1 (by decide)
    let y : H := ⟨u - μ, LinearMap.mem_ker.mpr (by simp [huSum, hμ])⟩
    refine ⟨place y, fun i hi => ?_⟩
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hnorm : ‖u - v i‖ ^ 2 = 1 - a⁻¹ := by
      change ‖u - EuclideanSpace.single i 1‖ ^ 2 = 1 - a⁻¹
      rw [norm_sub_single_sq, sumU 2 (by decide), hu i, if_neg hij]
      field_simp
      ring
    have hle : ‖u - v i‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr.le).mp (by rw [hnorm, hrsq]; exact hslo.le)
    rw [hdist]
    have heq : (y : M) - (center i : M) = u - v i := by
      change (u - μ) - (v i - μ) = u - v i
      abel
    rw [heq]
    exact (inv_mul_le_iff₀ hr).2 (by simpa using hle)
  · rintro ⟨x, hx⟩
    let y : H := r • e.symm x
    have hplace : place y = x := by simp [place, y, smul_smul, hr.ne']
    let u : M := (y : M) + μ
    have hu : ∑ i : J, u i = 1 := by
      rw [← hL]
      have hy : L (y : M) = 0 := y.property
      simp [u, hy, hμ]
    have hi : ∃ i : J, u i ≤ b⁻¹ := by
      by_contra! h
      have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := J)) (fun i _ => h i)
      have hconst : ∑ _i : J, b⁻¹ = 1 := by
        simp [J, show ((d + 1 : ℕ) : ℝ) = b by simp [a, b], hb.ne']
      linarith
    obtain ⟨i, hi⟩ := hi
    have hsum_nonneg : 0 ≤ ∑ j : J, (u j - b⁻¹) ^ 2 := by positivity
    have hbcard : ((Fintype.card J : ℕ) : ℝ) = b := by simp [J, a, b]
    have hsquare : b⁻¹ ≤ ∑ j : J, (u j) ^ 2 := by
      simp_rw [sub_sq] at hsum_nonneg
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hu,
        sum_const, nsmul_eq_mul, card_univ, hbcard] at hsum_nonneg
      have hk : b * b⁻¹ ^ 2 = b⁻¹ := by field_simp
      linarith
    have hnorm : 1 - b⁻¹ ≤ ‖u - v i‖ ^ 2 := by
      change 1 - b⁻¹ ≤ ‖u - EuclideanSpace.single i 1‖ ^ 2
      rw [norm_sub_single_sq]
      linarith
    have hle := hx i
    rw [← hplace, hdist] at hle
    have heq : (y : M) - (center i : M) = u - v i := by
      change (y : M) - (v i - μ) = ((y : M) + μ) - v i
      abel
    rw [heq] at hle
    have hle' : ‖u - v i‖ ≤ r := by simpa using (inv_mul_le_iff₀ hr).1 hle
    have hsq := (sq_le_sq₀ (norm_nonneg _) hr.le).2 hle'
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_483076.main := by
  intro d k hk
  constructor
  · intro h
    by_contra! hkd
    have hd : 0 < d := by omega
    obtain ⟨c, hsmall, hnone⟩ := sharp_example d hd
    exact hnone (h _ c fun s hs => hsmall s (by omega))
  · intro hdk ι c h
    let F := fun i => Metric.closedBall (c i) 1
    have H : (⋂ i, F i).Nonempty :=
      Convex.helly_theorem_compact' (𝕜 := ℝ) (fun i => convex_closedBall _ _)
        (fun _ => isCompact_closedBall _ _) (fun I hI => by
          rw [finrank_euclideanSpace_fin] at hI
          obtain ⟨x, hx⟩ := h I (hI.trans hdk)
          exact ⟨x, by simpa [F, Metric.mem_closedBall] using hx⟩)
    simpa [F, Metric.mem_closedBall, Set.nonempty_def] using H
