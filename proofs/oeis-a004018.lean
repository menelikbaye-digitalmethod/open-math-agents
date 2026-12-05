import OMAStatements.S_oeis_a004018

open MeasureTheory Real Set Filter Topology

namespace OMA.S_oeis_a004018.Proof

/-! ### 1. Theta functions and basic summability -/

private noncomputable def θ3 (t : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-t * (n : ℝ) ^ 2)

private noncomputable def θ4 (t : ℝ) : ℝ :=
  ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-t * (n : ℝ) ^ 2)

private noncomputable def θ2 (t : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2)

private lemma summable_exp_neg_mul_sq {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-t * (n : ℝ) ^ 2)) := by
  have hr : ‖Real.exp (-t)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hgeom : Summable (fun n : ℕ => Real.exp (-t) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hr)
  have hnat : Summable (fun n : ℕ => Real.exp (-t * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n ≤ n ^ 2 := by
        cases n with
        | zero => simp
        | succ k => nlinarith
      exact_mod_cast this
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  refine hnat.congr (fun n => ?_)
  push_cast
  ring_nf

private lemma summable_norm_θ3 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => ‖Real.exp (-t * (n : ℝ) ^ 2)‖) := by
  simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using summable_exp_neg_mul_sq ht

private lemma summable_norm_θ4 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => ‖(-1 : ℝ) ^ n * Real.exp (-t * (n : ℝ) ^ 2)‖) := by
  have h1 : ∀ n : ℤ, ‖(-1 : ℝ) ^ n * Real.exp (-t * (n : ℝ) ^ 2)‖ = Real.exp (-t * (n : ℝ) ^ 2) := by
    intro n
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  simpa [h1] using summable_exp_neg_mul_sq ht

private lemma summable_norm_θ2 {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => ‖Real.exp (-t * ((n : ℝ) + 1 / 2) ^ 2)‖) := by
  have hbase : Summable (fun n : ℤ => Real.exp (t / 2) * Real.exp (-(t / 2) * (n : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sq (half_pos ht)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hbase
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ ((n : ℝ) + 1) ^ 2 + 1 / 2 := by positivity
  nlinarith

/-! ### 2. Rewriting the target sum as θ3(π)^2 -/

private lemma fiber_mem_iff (k : ℕ) (p : ℤ × ℤ) :
    p ∈ (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun q : ℤ × ℤ => q.1 ^ 2 + q.2 ^ 2 = (k : ℤ)) ↔
      p.1.natAbs ^ 2 + p.2.natAbs ^ 2 = k := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hsq⟩
    have h1 : ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℤ) = (k : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact hsq
    exact_mod_cast h1
  · intro h
    have hsq : p.1 ^ 2 + p.2 ^ 2 = (k : ℤ) := by
      have h1 : ((p.1.natAbs ^ 2 + p.2.natAbs ^ 2 : ℕ) : ℤ) = (k : ℤ) := by
        exact_mod_cast h
      push_cast at h1
      rwa [sq_abs, sq_abs] at h1
    have h1 : p.1.natAbs ≤ k := by
      have : p.1.natAbs ≤ p.1.natAbs ^ 2 := by
        cases hna : p.1.natAbs with
        | zero => simp
        | succ m => nlinarith
      omega
    have h2 : p.2.natAbs ≤ k := by
      have : p.2.natAbs ≤ p.2.natAbs ^ 2 := by
        cases hna : p.2.natAbs with
        | zero => simp
        | succ m => nlinarith
      omega
    have h1' : -(k : ℤ) ≤ p.1 ∧ p.1 ≤ (k : ℤ) := by
      have habs : |p.1| ≤ (k : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast h1
      exact abs_le.mp habs
    have h2' : -(k : ℤ) ≤ p.2 ∧ p.2 ≤ (k : ℤ) := by
      have habs : |p.2| ≤ (k : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast h2
      exact abs_le.mp habs
    exact ⟨⟨h1', h2'⟩, hsq⟩

private lemma target_sum_eq_θ3_sq :
    ∑' k : ℕ, (a k : ℝ) / Real.exp (k * Real.pi) = θ3 Real.pi ^ 2 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsum1 : Summable (fun n : ℤ => ‖Real.exp (-Real.pi * (n : ℝ) ^ 2)‖) :=
    summable_norm_θ3 hpi
  have hprod : θ3 Real.pi ^ 2 =
      ∑' p : ℤ × ℤ, Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
    rw [sq, θ3, tsum_mul_tsum_of_summable_norm hsum1 hsum1]
    congr 1
    ext p
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hprod]
  let f : ℤ × ℤ → ℝ := fun p => Real.exp (-Real.pi * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
  let g : ℤ × ℤ → ℕ := fun p => p.1.natAbs ^ 2 + p.2.natAbs ^ 2
  have hf_sum : Summable f := by
    have hmul := summable_mul_of_summable_norm hsum1 hsum1
    refine hmul.congr (fun p => ?_)
    dsimp [f]
    rw [← Real.exp_add]
    congr 1
    ring
  let e := Equiv.sigmaFiberEquiv g
  have hfe_sum : Summable (f ∘ e) := (e.summable_iff).mpr hf_sum
  have hfib_fin : ∀ k : ℕ, Finite {p : ℤ × ℤ // g p = k} := by
    intro k
    let S : Finset (ℤ × ℤ) :=
      (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
        (fun q : ℤ × ℤ => q.1 ^ 2 + q.2 ^ 2 = (k : ℤ))
    have hsub : Equiv {p : ℤ × ℤ // g p = k} {p : ℤ × ℤ // p ∈ S} :=
      Equiv.subtypeEquivRight (fun p => (fiber_mem_iff k p).symm)
    exact Finite.of_equiv {p : ℤ × ℤ // p ∈ S} hsub.symm
  rw [← e.tsum_eq f]
  have hsigma := Summable.tsum_sigma' (fun k =>
    letI := hfib_fin k
    Summable.of_finite) hfe_sum
  change ∑' k : ℕ, (a k : ℝ) / Real.exp (k * Real.pi) =
    ∑' x : Σ k : ℕ, {p : ℤ × ℤ // g p = k}, (f ∘ e) x
  rw [hsigma]
  symm
  congr 1
  ext k
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(k : ℤ)) k ×ˢ Finset.Icc (-(k : ℤ)) k).filter
      (fun q : ℤ × ℤ => q.1 ^ 2 + q.2 ^ 2 = (k : ℤ))
  have hsub : {p : ℤ × ℤ // g p = k} ≃ {p : ℤ × ℤ // p ∈ S} :=
    Equiv.subtypeEquivRight (fun p => (fiber_mem_iff k p).symm)
  have hval : ∀ p : {p : ℤ × ℤ // g p = k}, (f ∘ e) ⟨k, p⟩ = 1 / Real.exp (k * Real.pi) := by
    intro p
    change Real.exp (-Real.pi * ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2)) = 1 / Real.exp (k * Real.pi)
    have hgk : ((p.1.1 : ℝ) ^ 2 + (p.1.2 : ℝ) ^ 2) = (k : ℝ) := by
      have h1 : ((p.1.1.natAbs ^ 2 + p.1.2.natAbs ^ 2 : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast p.2
      push_cast at h1
      rw [sq_abs, sq_abs] at h1
      exact_mod_cast h1
    rw [hgk, one_div, ← Real.exp_neg]
    congr 1
    ring
  simp_rw [hval]
  rw [← hsub.symm.tsum_eq (fun _ => 1 / Real.exp (k * Real.pi))]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  change (S.card : ℝ) * (1 / Real.exp (k * Real.pi)) = (a k : ℝ) / Real.exp (k * Real.pi)
  rw [mul_one_div]
  rfl

/-! ### 3. Lattice splitting and Jacobi theta identities -/

private def latticeSplitEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (u, v) => (u + v, u - v)
    | Sum.inr (u, v) => (u + v + 1, u - v)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv := by
    rintro (⟨u, v⟩ | ⟨u, v⟩)
    · have h : (u + v + (u - v)) % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
      omega
    · have h : ¬ (u + v + 1 + (u - v)) % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
      omega
  right_inv := by
    rintro ⟨m, n⟩
    by_cases h : (m + n) % 2 = 0
    · simp only [h, ↓reduceIte, Prod.mk.injEq]
      omega
    · simp only [h, ↓reduceIte, Prod.mk.injEq]
      omega

private lemma tsum_lattice_split {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' q : ℤ × ℤ, F (q.1 + q.2, q.1 - q.2)) +
      (∑' q : ℤ × ℤ, F (q.1 + q.2 + 1, q.1 - q.2)) := by
  have hsum : Summable (F ∘ latticeSplitEquiv) :=
    (latticeSplitEquiv.summable_iff).mpr hF
  have hinl : Summable ((F ∘ latticeSplitEquiv) ∘ Sum.inl) :=
    hsum.comp_injective Sum.inl_injective
  have hinr : Summable ((F ∘ latticeSplitEquiv) ∘ Sum.inr) :=
    hsum.comp_injective Sum.inr_injective
  rw [← latticeSplitEquiv.tsum_eq F]
  exact hinl.tsum_sum hinr

private lemma neg_one_zpow_even (k : ℤ) : (-1 : ℝ) ^ (2 * k) = 1 := by
  rw [zpow_mul]
  norm_num

private lemma neg_one_zpow_odd (k : ℤ) : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), neg_one_zpow_even, zpow_one, one_mul]

private lemma neg_one_zpow_sub (u v : ℤ) : (-1 : ℝ) ^ (u - v) = (-1 : ℝ) ^ u * (-1 : ℝ) ^ v := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg]
  have : ((-1 : ℝ) ^ v)⁻¹ = (-1 : ℝ) ^ v := by
    rw [← inv_zpow, inv_neg, inv_one]
  rw [this]

private lemma θ3_sq_eq_add {t : ℝ} (ht : 0 < t) :
    θ3 t ^ 2 = θ3 (2 * t) ^ 2 + θ2 (2 * t) ^ 2 := by
  have h1 := summable_norm_θ3 ht
  have h2 := summable_norm_θ3 (by linarith : 0 < 2 * t)
  have h3 := summable_norm_θ2 (by linarith : 0 < 2 * t)
  let F : ℤ × ℤ → ℝ := fun p => Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
  have hF_eq : θ3 t ^ 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, θ3, tsum_mul_tsum_of_summable_norm h1 h1]
    congr 1; ext p; dsimp [F]; rw [← Real.exp_add]; congr 1; ring
  have hF_sum : Summable F :=
    (summable_mul_of_summable_norm h1 h1).congr (fun p => by
      dsimp [F]; rw [← Real.exp_add]; congr 1; ring)
  rw [hF_eq, tsum_lattice_split hF_sum]
  congr 1
  · rw [sq, θ3, tsum_mul_tsum_of_summable_norm h2 h2]
    congr 1; ext q; dsimp [F]; rw [← Real.exp_add]; congr 1; push_cast; ring
  · rw [sq, θ2, tsum_mul_tsum_of_summable_norm h3 h3]
    congr 1; ext q; dsimp [F]; rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma θ4_sq_eq_sub {t : ℝ} (ht : 0 < t) :
    θ4 t ^ 2 = θ3 (2 * t) ^ 2 - θ2 (2 * t) ^ 2 := by
  have h1 := summable_norm_θ4 ht
  have h2 := summable_norm_θ3 (by linarith : 0 < 2 * t)
  have h3 := summable_norm_θ2 (by linarith : 0 < 2 * t)
  let F : ℤ × ℤ → ℝ := fun p =>
    (-1 : ℝ) ^ (p.1 + p.2) * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
  have hterm : ∀ p : ℤ × ℤ,
      ((-1 : ℝ) ^ p.1 * Real.exp (-t * (p.1 : ℝ) ^ 2)) *
        ((-1 : ℝ) ^ p.2 * Real.exp (-t * (p.2 : ℝ) ^ 2)) = F p := by
    intro p; dsimp [F]
    have hexp : Real.exp (-t * (p.1 : ℝ) ^ 2) * Real.exp (-t * (p.2 : ℝ) ^ 2) =
        Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← hexp]; ring
  have hF_eq : θ4 t ^ 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, θ4, tsum_mul_tsum_of_summable_norm h1 h1]
    congr 1; ext p; exact hterm p
  have hF_sum : Summable F :=
    (summable_mul_of_summable_norm h1 h1).congr hterm
  rw [hF_eq, tsum_lattice_split hF_sum, sub_eq_add_neg]
  congr 1
  · rw [sq, θ3, tsum_mul_tsum_of_summable_norm h2 h2]
    congr 1; ext q; dsimp [F]
    have hpar : q.1 + q.2 + (q.1 - q.2) = 2 * q.1 := by ring
    rw [hpar, neg_one_zpow_even, one_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  · rw [sq, θ2, tsum_mul_tsum_of_summable_norm h3 h3, ← tsum_neg]
    congr 1; ext q; dsimp [F]
    have hpar : q.1 + q.2 + 1 + (q.1 - q.2) = 2 * q.1 + 1 := by ring
    rw [hpar, neg_one_zpow_odd, neg_one_mul, ← Real.exp_add]
    congr 2; push_cast; ring

private lemma θ3_sq_add_θ4_sq {t : ℝ} (ht : 0 < t) :
    θ3 t ^ 2 + θ4 t ^ 2 = 2 * θ3 (2 * t) ^ 2 := by
  linarith [θ3_sq_eq_add ht, θ4_sq_eq_sub ht]

private lemma θ3_sq_sub_θ4_sq {t : ℝ} (ht : 0 < t) :
    θ3 t ^ 2 - θ4 t ^ 2 = 2 * θ2 (2 * t) ^ 2 := by
  linarith [θ3_sq_eq_add ht, θ4_sq_eq_sub ht]

private lemma tsum_alt_θ2_eq_zero {t : ℝ} :
    ∑' u : ℤ, (-1 : ℝ) ^ u * Real.exp (-t * ((u : ℝ) + 1 / 2) ^ 2) = 0 := by
  let S := ∑' u : ℤ, (-1 : ℝ) ^ u * Real.exp (-t * ((u : ℝ) + 1 / 2) ^ 2)
  let σ : ℤ ≃ ℤ :=
    { toFun := fun u => -1 - u
      invFun := fun u => -1 - u
      left_inv := fun u => by dsimp; omega
      right_inv := fun u => by dsimp; omega }
  have hS : S = -S := by
    calc S = ∑' u : ℤ, (-1 : ℝ) ^ (σ u) * Real.exp (-t * ((σ u : ℝ) + 1 / 2) ^ 2) :=
          (σ.tsum_eq (fun u : ℤ => (-1 : ℝ) ^ u * Real.exp (-t * ((u : ℝ) + 1 / 2) ^ 2))).symm
      _ = ∑' u : ℤ, -((-1 : ℝ) ^ u * Real.exp (-t * ((u : ℝ) + 1 / 2) ^ 2)) := by
          congr 1; ext u
          change (-1 : ℝ) ^ (-1 - u) * Real.exp (-t * (((-1 - u : ℤ) : ℝ) + 1 / 2) ^ 2) = _
          rw [neg_one_zpow_sub, zpow_neg_one, inv_neg, inv_one, neg_one_mul, neg_mul]
          congr 2
          congr 1
          push_cast
          ring
      _ = -S := tsum_neg
  linarith

private lemma θ3_mul_θ4 {t : ℝ} (ht : 0 < t) :
    θ3 t * θ4 t = θ4 (2 * t) ^ 2 := by
  have h1 := summable_norm_θ3 ht
  have h2 := summable_norm_θ4 ht
  have h4 := summable_norm_θ4 (by linarith : 0 < 2 * t)
  have h2t := summable_norm_θ2 (by linarith : 0 < 2 * t)
  let F : ℤ × ℤ → ℝ := fun p =>
    (-1 : ℝ) ^ p.2 * Real.exp (-t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))
  have hF_eq : θ3 t * θ4 t = ∑' p : ℤ × ℤ, F p := by
    rw [θ3, θ4, tsum_mul_tsum_of_summable_norm h1 h2]
    congr 1; ext p; dsimp [F]
    rw [← mul_assoc, mul_comm (Real.exp _) ((-1 : ℝ) ^ p.2), mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hF_sum : Summable F :=
    (summable_mul_of_summable_norm h1 h2).congr (fun p => by
      dsimp [F]
      rw [← mul_assoc, mul_comm (Real.exp _) ((-1 : ℝ) ^ p.2), mul_assoc, ← Real.exp_add]
      congr 2; ring)
  rw [hF_eq, tsum_lattice_split hF_sum]
  have hodd : ∑' q : ℤ × ℤ, F (q.1 + q.2 + 1, q.1 - q.2) = 0 := by
    have halt : Summable (fun u : ℤ => ‖(-1 : ℝ) ^ u * Real.exp (-(2 * t) * ((u : ℝ) + 1 / 2) ^ 2)‖) := by
      refine h2t.congr (fun u => ?_)
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have hfac : ∑' q : ℤ × ℤ, F (q.1 + q.2 + 1, q.1 - q.2) =
        (∑' u : ℤ, (-1 : ℝ) ^ u * Real.exp (-(2 * t) * ((u : ℝ) + 1 / 2) ^ 2)) *
        (∑' v : ℤ, (-1 : ℝ) ^ v * Real.exp (-(2 * t) * ((v : ℝ) + 1 / 2) ^ 2)) := by
      rw [tsum_mul_tsum_of_summable_norm halt halt]
      congr 1; ext q; dsimp [F]
      rw [neg_one_zpow_sub]
      have hexp : Real.exp (-t * (((q.1 + q.2 + 1 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2)) =
          Real.exp (-(2 * t) * ((q.1 : ℝ) + 1 / 2) ^ 2) *
          Real.exp (-(2 * t) * ((q.2 : ℝ) + 1 / 2) ^ 2) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hfac, tsum_alt_θ2_eq_zero, mul_zero]
  rw [hodd, add_zero, sq, θ4, tsum_mul_tsum_of_summable_norm h4 h4]
  congr 1; ext q; dsimp [F]
  rw [neg_one_zpow_sub]
  have hexp : Real.exp (-t * (((q.1 + q.2 : ℤ) : ℝ) ^ 2 + ((q.1 - q.2 : ℤ) : ℝ) ^ 2)) =
      Real.exp (-(2 * t) * (q.1 : ℝ) ^ 2) * Real.exp (-(2 * t) * (q.2 : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

private lemma θ2_sq_eq {t : ℝ} (ht : 0 < t) :
    θ2 t ^ 2 = 2 * θ3 (2 * t) * θ2 (2 * t) := by
  have h1 := summable_norm_θ2 ht
  have h3 := summable_norm_θ3 (by linarith : 0 < 2 * t)
  have h2 := summable_norm_θ2 (by linarith : 0 < 2 * t)
  let F : ℤ × ℤ → ℝ := fun p =>
    Real.exp (-t * (((p.1 : ℝ) + 1 / 2) ^ 2 + ((p.2 : ℝ) + 1 / 2) ^ 2))
  have hF_eq : θ2 t ^ 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, θ2, tsum_mul_tsum_of_summable_norm h1 h1]
    congr 1; ext p; dsimp [F]; rw [← Real.exp_add]; congr 1; ring
  have hF_sum : Summable F :=
    (summable_mul_of_summable_norm h1 h1).congr (fun p => by
      dsimp [F]; rw [← Real.exp_add]; congr 1; ring)
  rw [hF_eq, tsum_lattice_split hF_sum]
  have heven : ∑' q : ℤ × ℤ, F (q.1 + q.2, q.1 - q.2) = θ2 (2 * t) * θ3 (2 * t) := by
    rw [θ2, θ3, tsum_mul_tsum_of_summable_norm h2 h3]
    congr 1; ext q; dsimp [F]; rw [← Real.exp_add]; congr 1; push_cast; ring
  have hodd : ∑' q : ℤ × ℤ, F (q.1 + q.2 + 1, q.1 - q.2) = θ3 (2 * t) * θ2 (2 * t) := by
    have hshift : θ3 (2 * t) = ∑' u : ℤ, Real.exp (-(2 * t) * ((u : ℝ) + 1) ^ 2) := by
      rw [θ3, ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun u : ℤ => Real.exp (-(2 * t) * (u : ℝ) ^ 2))]
      congr 1; ext u
      simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
    have h3s : Summable (fun u : ℤ => ‖Real.exp (-(2 * t) * ((u : ℝ) + 1) ^ 2)‖) := by
      have := (Equiv.addRight (1 : ℤ)).summable_iff.mpr h3
      refine this.congr (fun u => ?_)
      simp [Function.comp]
    rw [hshift, θ2, tsum_mul_tsum_of_summable_norm h3s h2]
    congr 1; ext q; dsimp [F]; rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [heven, hodd]
  ring

private lemma jacobi_quartic {t : ℝ} (ht : 0 < t) :
    θ3 t ^ 4 - θ4 t ^ 4 = θ2 t ^ 4 := by
  have h1 := θ3_sq_add_θ4_sq ht
  have h2 := θ3_sq_sub_θ4_sq ht
  have h3 := θ2_sq_eq ht
  have h4 : θ3 t ^ 4 - θ4 t ^ 4 = (θ3 t ^ 2 + θ4 t ^ 2) * (θ3 t ^ 2 - θ4 t ^ 2) := by ring
  rw [h4, h1, h2]
  have h5 : θ2 t ^ 4 = (θ2 t ^ 2) ^ 2 := by ring
  rw [h5, h3]
  ring

/-! ### 4. Poisson summation at t = π and tail bounds -/

private lemma θ4_pi_eq_θ2_pi : θ4 Real.pi = θ2 Real.pi := by
  have h := Complex.tsum_exp_neg_quadratic (a := (1 : ℂ)) (by norm_num) (-Complex.I / 2)
  have hlhs : (∑' n : ℤ, Complex.exp (-↑Real.pi * 1 * (n : ℂ) ^ 2 + 2 * ↑Real.pi * (-Complex.I / 2) * (n : ℂ))) =
      ((θ4 Real.pi : ℝ) : ℂ) := by
    rw [θ4, Complex.ofReal_tsum]
    congr 1
    ext n
    have hexp : -↑Real.pi * 1 * (n : ℂ) ^ 2 + 2 * ↑Real.pi * (-Complex.I / 2) * (n : ℂ) =
        (n : ℂ) * (-(↑Real.pi * Complex.I)) + ↑(-Real.pi * (n : ℝ) ^ 2) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    push_cast
    rw [inv_neg, inv_one]
  have hrhs : (1 / (1 : ℂ) ^ (1 / 2 : ℂ) *
      ∑' n : ℤ, Complex.exp (-↑Real.pi / 1 * ((n : ℂ) + Complex.I * (-Complex.I / 2)) ^ 2)) =
      ((θ2 Real.pi : ℝ) : ℂ) := by
    rw [Complex.one_cpow, div_one, one_mul, θ2, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [Complex.ofReal_exp]
    congr 1
    have hI : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
      have : Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      rw [this, Complex.I_mul_I]
      norm_num
    rw [hI]
    push_cast
    ring
  rw [hlhs, hrhs] at h
  exact Complex.ofReal_inj.mp h

private lemma θ3_pos {t : ℝ} (ht : 0 < t) : 0 < θ3 t := by
  have hsum := summable_exp_neg_mul_sq ht
  have h0 : (0 : ℝ) < Real.exp (-t * ((0 : ℤ) : ℝ) ^ 2) := Real.exp_pos _
  have hle : Real.exp (-t * ((0 : ℤ) : ℝ) ^ 2) ≤ θ3 t := by
    rw [θ3]
    exact Summable.le_tsum hsum 0 (fun n _ => (Real.exp_pos _).le)
  linarith

private lemma θ4_pi_sq_eq : θ4 Real.pi ^ 2 = θ3 Real.pi ^ 2 / Real.sqrt 2 := by
  have hjac := jacobi_quartic Real.pi_pos
  rw [← θ4_pi_eq_θ2_pi] at hjac
  have hsq : (θ3 Real.pi ^ 2) ^ 2 = (Real.sqrt 2 * θ4 Real.pi ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have h1 : 0 ≤ θ3 Real.pi ^ 2 := sq_nonneg _
  have h2 : 0 ≤ Real.sqrt 2 * θ4 Real.pi ^ 2 := by positivity
  have heq : θ3 Real.pi ^ 2 = Real.sqrt 2 * θ4 Real.pi ^ 2 := by nlinarith
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [eq_div_iff hs2, mul_comm]
  exact heq.symm

private lemma tsum_int_split_zero {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
  let e : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ :=
    { toFun := fun
        | Sum.inl (Sum.inl ()) => 0
        | Sum.inl (Sum.inr k) => (k + 1 : ℕ)
        | Sum.inr k => -((k + 1 : ℕ) : ℤ)
      invFun := fun n =>
        if n = 0 then Sum.inl (Sum.inl ())
        else if 0 < n then Sum.inl (Sum.inr (n.natAbs - 1))
        else Sum.inr (n.natAbs - 1)
      left_inv := by
        rintro ((⟨⟩ | k) | k)
        · simp
        · have h1 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have h2 : (0 : ℤ) < (k + 1 : ℕ) := by omega
          simp only [h1, ↓reduceIte, h2, Int.natAbs_natCast, Nat.add_sub_cancel]
        · have h1 : -((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have h2 : ¬ (0 : ℤ) < -((k + 1 : ℕ) : ℤ) := by omega
          simp only [h1, ↓reduceIte, h2, Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel]
      right_inv := by
        intro n
        by_cases h0 : n = 0
        · simp [h0]
        · by_cases hp : 0 < n
          · simp only [h0, ↓reduceIte, hp]
            omega
          · simp only [h0, ↓reduceIte, hp]
            omega }
  have hfe : Summable (f ∘ e) := e.summable_iff.mpr hf
  have h1 := hfe.comp_injective Sum.inl_injective
  have h2 := hfe.comp_injective Sum.inr_injective
  have h11 := h1.comp_injective Sum.inl_injective
  have h12 := h1.comp_injective Sum.inr_injective
  rw [← e.tsum_eq f]
  change ∑' c : (Unit ⊕ ℕ) ⊕ ℕ, (f ∘ e) c = _
  rw [h1.tsum_sum h2]
  change (∑' i : Unit ⊕ ℕ, ((f ∘ e) ∘ Sum.inl) i) + _ = _
  rw [h11.tsum_sum h12]
  simp [e, tsum_fintype]

private lemma tail_bound {t : ℝ} (ht : 0 < t) :
    ∑' k : ℕ, Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) ≤
      Real.exp (-t) / (1 - Real.exp (-t)) := by
  have hr_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => Real.exp (-t) * Real.exp (-t) ^ k) :=
    (summable_geometric_of_lt_one hr_pos hr_lt).mul_left _
  have hsum_k : Summable (fun k : ℕ => Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sq ht).comp_injective (fun a b h => by omega)
  have hle : ∑' k : ℕ, Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) ≤
      ∑' k : ℕ, Real.exp (-t) * Real.exp (-t) ^ k := by
    refine hsum_k.tsum_le_tsum (fun k => ?_) hgeom
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    push_cast
    nlinarith
  calc ∑' k : ℕ, Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)
      ≤ ∑' k : ℕ, Real.exp (-t) * Real.exp (-t) ^ k := hle
    _ = Real.exp (-t) * ∑' k : ℕ, Real.exp (-t) ^ k := tsum_mul_left
    _ = Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
        rw [tsum_geometric_of_lt_one hr_pos hr_lt]
    _ = Real.exp (-t) / (1 - Real.exp (-t)) := by rw [div_eq_mul_inv]

private lemma abs_θ3_sub_one_le {t : ℝ} (ht : 0 < t) :
    |θ3 t - 1| ≤ 2 * Real.exp (-t) / (1 - Real.exp (-t)) := by
  have hsplit := tsum_int_split_zero (summable_exp_neg_mul_sq ht)
  have h0 : Real.exp (-t * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  have hnn : 0 ≤ ∑' k : ℕ, Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) :=
    tsum_nonneg (fun _ => (Real.exp_pos _).le)
  have hsub : θ3 t - 1 = 2 * ∑' k : ℕ, Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) := by
    rw [θ3, hsplit, h0]
    simp only [Int.cast_neg, neg_sq]
    ring
  rw [hsub, abs_of_nonneg (by linarith)]
  have hb := tail_bound ht
  linarith [mul_div_assoc (2 : ℝ) (Real.exp (-t)) (1 - Real.exp (-t))]

private lemma abs_θ4_sub_one_le {t : ℝ} (ht : 0 < t) :
    |θ4 t - 1| ≤ 2 * Real.exp (-t) / (1 - Real.exp (-t)) := by
  have hsum := (summable_norm_θ4 ht).of_norm
  have hsplit := tsum_int_split_zero hsum
  have h0 : (-1 : ℝ) ^ (0 : ℤ) * Real.exp (-t * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  have hneg_pow : ∀ k : ℕ, (-1 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) := by
    intro k
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hsub : θ4 t - 1 =
      2 * (∑' k : ℕ, (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) := by
    rw [θ4, hsplit, h0]
    simp only [hneg_pow, Int.cast_neg, neg_sq]
    ring
  have hpos_sum : Summable (fun k : ℕ => Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)) :=
    (summable_exp_neg_mul_sq ht).comp_injective (fun a b h => by omega)
  have hb1 : |∑' k : ℕ, (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)| ≤
      ∑' k : ℕ, Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) := by
    calc |∑' k : ℕ, (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)|
        = ‖∑' k : ℕ, (-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(-1 : ℝ) ^ ((k + 1 : ℕ) : ℤ) * Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)‖ := by
            refine norm_tsum_le_tsum_norm ?_
            refine hpos_sum.congr (fun k => ?_)
            rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
              Real.norm_of_nonneg (Real.exp_pos _).le]
      _ = ∑' k : ℕ, Real.exp (-t * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2) := by
            congr 1; ext k
            rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
              Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb := tail_bound ht
  linarith [mul_div_assoc (2 : ℝ) (Real.exp (-t)) (1 - Real.exp (-t))]

private lemma θ4_pos_of_two_le {t : ℝ} (ht : 2 ≤ t) : 0 < θ4 t := by
  have ht0 : 0 < t := by linarith
  have hb := abs_θ4_sub_one_le ht0
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hexpt : Real.exp (-t) ≤ 1 / 4 := by
    have hle : Real.exp (-t) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    have hinv : (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp2
    linarith
  have hden : 3 / 4 ≤ 1 - Real.exp (-t) := by linarith
  have hfrac : 2 * Real.exp (-t) / (1 - Real.exp (-t)) ≤ 2 / 3 := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - Real.exp (-t))]
    linarith
  have habs := (abs_le.mp (hb.trans hfrac)).1
  linarith

private lemma tendsto_θ3_pow : Tendsto (fun n : ℕ => θ3 ((2 : ℝ) ^ n * Real.pi)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ => Real.exp (-((2 : ℝ) ^ n * Real.pi))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine Filter.tendsto_neg_atTop_atBot.comp ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const Real.pi_pos
  have hbound : Tendsto (fun n : ℕ => 2 * Real.exp (-((2 : ℝ) ^ n * Real.pi)) /
      (1 - Real.exp (-((2 : ℝ) ^ n * Real.pi)))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ => 2 * Real.exp (-((2 : ℝ) ^ n * Real.pi))) atTop (𝓝 0) := by
      simpa using hexp.const_mul 2
    have hden : Tendsto (fun n : ℕ => 1 - Real.exp (-((2 : ℝ) ^ n * Real.pi))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hexp
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    rw [zero_div] at hdiv
    exact hdiv
  rw [Metric.tendsto_atTop] at hbound ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hbound ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hN' := hN n hn
  rw [Real.dist_eq] at hN' ⊢
  have hpos : 0 < (2 : ℝ) ^ n * Real.pi := by positivity
  have habs := abs_θ3_sub_one_le hpos
  have hnn : 0 ≤ 2 * Real.exp (-((2 : ℝ) ^ n * Real.pi)) /
      (1 - Real.exp (-((2 : ℝ) ^ n * Real.pi))) := by
    have hlt : Real.exp (-((2 : ℝ) ^ n * Real.pi)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact div_nonneg (by positivity) (by linarith)
  rw [sub_zero, abs_of_nonneg hnn] at hN'
  linarith

private lemma tendsto_θ4_pow : Tendsto (fun n : ℕ => θ4 ((2 : ℝ) ^ n * Real.pi)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ => Real.exp (-((2 : ℝ) ^ n * Real.pi))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine Filter.tendsto_neg_atTop_atBot.comp ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const Real.pi_pos
  have hbound : Tendsto (fun n : ℕ => 2 * Real.exp (-((2 : ℝ) ^ n * Real.pi)) /
      (1 - Real.exp (-((2 : ℝ) ^ n * Real.pi)))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun n : ℕ => 2 * Real.exp (-((2 : ℝ) ^ n * Real.pi))) atTop (𝓝 0) := by
      simpa using hexp.const_mul 2
    have hden : Tendsto (fun n : ℕ => 1 - Real.exp (-((2 : ℝ) ^ n * Real.pi))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hexp
    have hdiv := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
    rw [zero_div] at hdiv
    exact hdiv
  rw [Metric.tendsto_atTop] at hbound ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hbound ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hN' := hN n hn
  rw [Real.dist_eq] at hN' ⊢
  have hpos : 0 < (2 : ℝ) ^ n * Real.pi := by positivity
  have habs := abs_θ4_sub_one_le hpos
  have hnn : 0 ≤ 2 * Real.exp (-((2 : ℝ) ^ n * Real.pi)) /
      (1 - Real.exp (-((2 : ℝ) ^ n * Real.pi))) := by
    have hlt : Real.exp (-((2 : ℝ) ^ n * Real.pi)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact div_nonneg (by positivity) (by linarith)
  rw [sub_zero, abs_of_nonneg hnn] at hN'
  linarith

/-! ### 5. Gauss AGM integral invariance -/

private noncomputable def agmInt (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) (Real.pi / 2),
    1 / Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2)

private lemma agmInt_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2))
      (Set.Ioo 0 (Real.pi / 2)) := by
  let m := min a b
  have hm : 0 < m := lt_min ha hb
  have hcont : Continuous (fun t : ℝ => 1 / Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2)) := by
    apply Continuous.div continuous_const
    · apply Continuous.sqrt
      fun_prop
    · intro t
      apply ne_of_gt
      apply Real.sqrt_pos.mpr
      have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
      have ha' : m ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [min_le_left a b]) (min_le_left a b)
      have hb' : m ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [min_le_right a b]) (min_le_right a b)
      have hc2 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
      have hs2 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
      have hge : m ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) ≤
          a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 := by nlinarith
      rw [hsc, mul_one] at hge
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
      linarith
  exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

private lemma agmInt_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.pi / (2 * max a b) ≤ agmInt a b ∧ agmInt a b ≤ Real.pi / (2 * min a b) := by
  let m := min a b
  let M := max a b
  have hm : 0 < m := lt_min ha hb
  have hM : 0 < M := lt_max_of_lt_left ha
  have hint := agmInt_integrable ha hb
  have hmeas : volume.real (Set.Ioo (0 : ℝ) (Real.pi / 2)) = Real.pi / 2 := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  have hlow : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      1 / M ≤ 1 / Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) := by
    intro t _
    have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have ha' : a ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [le_max_left a b]) (le_max_left a b)
    have hb' : b ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [le_max_right a b]) (le_max_right a b)
    have hc2 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
    have hle : a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 ≤ M ^ 2 := by
      have : a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 ≤
          M ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by nlinarith
      rwa [hsc, mul_one] at this
    have hpos : 0 < a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 := by
      have ha1 : m ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [min_le_left a b]) (min_le_left a b)
      have hb1 : m ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [min_le_right a b]) (min_le_right a b)
      have : m ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) ≤
          a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 := by nlinarith
      rw [hsc, mul_one] at this
      have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
      linarith
    have hsq : Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) ≤ M := by
      rw [← Real.sqrt_sq hM.le]
      exact Real.sqrt_le_sqrt hle
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos) hsq
  have hhigh : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      1 / Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) ≤ 1 / m := by
    intro t _
    have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have ha1 : m ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [min_le_left a b]) (min_le_left a b)
    have hb1 : m ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [min_le_right a b]) (min_le_right a b)
    have hc2 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
    have hs2 : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
    have hge : m ^ 2 ≤ a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 := by
      have : m ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) ≤
          a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 := by nlinarith
      rwa [hsc, mul_one] at this
    have hsq : m ≤ Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) := by
      rw [← Real.sqrt_sq hm.le]
      exact Real.sqrt_le_sqrt hge
    exact one_div_le_one_div_of_le hm hsq
  have hconst_int : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) (Set.Ioo 0 (Real.pi / 2)) := fun c =>
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  constructor
  · have := setIntegral_mono_on (hconst_int (1 / M)) hint measurableSet_Ioo hlow
    rw [setIntegral_const, smul_eq_mul, hmeas] at this
    calc Real.pi / (2 * M) = Real.pi / 2 * (1 / M) := by ring
      _ ≤ agmInt a b := this
  · have := setIntegral_mono_on hint (hconst_int (1 / m)) measurableSet_Ioo hhigh
    rw [setIntegral_const, smul_eq_mul, hmeas] at this
    calc agmInt a b ≤ Real.pi / 2 * (1 / m) := this
      _ = Real.pi / (2 * m) := by ring

private lemma agmInt_scale {c a b : ℝ} (hc : 0 < c) :
    agmInt (c * a) (c * b) = agmInt a b / c := by
  rw [agmInt, agmInt]
  conv_rhs => rw [div_eq_inv_mul, ← integral_const_mul]
  congr 1; ext t
  have hfac : (c * a) ^ 2 * Real.cos t ^ 2 + (c * b) ^ 2 * Real.sin t ^ 2 =
      c ^ 2 * (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  ring

private lemma agmInt_eq_Ioi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmInt a b = ∫ x in Set.Ioi (0 : ℝ), 1 / Real.sqrt ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
  let s := Set.Ioo (0 : ℝ) (Real.pi / 2)
  let φ : ℝ → ℝ := fun t => b * Real.tan t
  have himg : φ '' s = Set.Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, φ, s]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have htan : 0 < Real.tan t := Real.tan_pos_of_pos_of_lt_pi_div_two ht0 ht1
      positivity
    · intro hx
      refine ⟨Real.arctan (x / b), ?_, ?_⟩
      · constructor
        · exact Real.arctan_pos.mpr (div_pos hx hb)
        · exact Real.arctan_lt_pi_div_two _
      · rw [Real.tan_arctan]
        field_simp
  have hderiv : ∀ t ∈ s, HasDerivWithinAt φ (b / Real.cos t ^ 2) s t := by
    intro t ht
    have hcos : Real.cos t ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩).ne'
    have hd : HasDerivAt φ (b * (1 / Real.cos t ^ 2)) t :=
      (Real.hasDerivAt_tan hcos).const_mul b
    rw [show b / Real.cos t ^ 2 = b * (1 / Real.cos t ^ 2) by ring]
    exact hd.hasDerivWithinAt
  have hinj : Set.InjOn φ s := by
    have hmono : StrictMonoOn φ s := by
      intro x hx y hy hxy
      dsimp [φ]
      have hsub : s ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t ht =>
        ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      exact mul_lt_mul_of_pos_left (Real.strictMonoOn_tan (hsub hx) (hsub hy) hxy) hb
    exact hmono.injOn
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  rw [agmInt]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  simp only [smul_eq_mul, φ]
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hcos2 : 0 < Real.cos t ^ 2 := sq_pos_of_pos hcos
  have habs : |b / Real.cos t ^ 2| = b / Real.cos t ^ 2 := abs_of_pos (div_pos hb hcos2)
  rw [habs]
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have htan : Real.tan t = Real.sin t / Real.cos t := Real.tan_eq_sin_div_cos t
  have hprod : ((b * Real.tan t) ^ 2 + a ^ 2) * ((b * Real.tan t) ^ 2 + b ^ 2) =
      (b / Real.cos t ^ 2) ^ 2 * (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) := by
    rw [htan]
    have hcne : Real.cos t ≠ 0 := hcos.ne'
    field_simp
    rw [hsc]
    ring
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos hb hcos2).le]
  have hne : b / Real.cos t ^ 2 ≠ 0 := (div_pos hb hcos2).ne'
  field_simp

private lemma agmInt_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    agmInt ((a + b) / 2) (Real.sqrt (a * b)) = agmInt a b := by
  let a₁ := (a + b) / 2
  let b₁ := Real.sqrt (a * b)
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := Real.sqrt_pos.mpr (mul_pos ha hb)
  let g : ℝ → ℝ := fun u => 1 / Real.sqrt ((u ^ 2 + a₁ ^ 2) * (u ^ 2 + b₁ ^ 2))
  have h2g : 2 * agmInt a₁ b₁ = ∫ u : ℝ, g u := by
    rw [agmInt_eq_Ioi ha₁ hb₁]
    have hcomp := integral_comp_abs (f := g)
    have hga : (fun u : ℝ => g |u|) = g := by
      ext u; dsimp [g]; rw [sq_abs]
    rw [hga] at hcomp
    exact hcomp.symm
  let ψ : ℝ → ℝ := fun x => (x - a * b / x) / 2
  have himg : ψ '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true, ψ]
    let x := u + Real.sqrt (u ^ 2 + a * b)
    have hrad : u ^ 2 < u ^ 2 + a * b := by nlinarith
    have hxpos : 0 < x := by
      have hsq : |u| < Real.sqrt (u ^ 2 + a * b) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg u) hrad
      have := neg_le_abs u
      linarith
    refine ⟨x, hxpos, ?_⟩
    have hsqx : Real.sqrt (u ^ 2 + a * b) ^ 2 = u ^ 2 + a * b := Real.sq_sqrt (by positivity)
    have hxne : x ≠ 0 := hxpos.ne'
    have hquad : x ^ 2 - 2 * u * x - a * b = 0 := by
      dsimp [x]
      nlinarith
    field_simp
    linarith
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt ψ ((1 + a * b / x ^ 2) / 2) (Set.Ioi 0) x := by
    intro x hx
    have hxne : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have hd1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hd2 : HasDerivAt (fun y : ℝ => a * b / y) (-(a * b) / x ^ 2) x := by
      have hinv := (hasDerivAt_inv hxne).const_mul (a * b)
      have hfn : (fun y : ℝ => a * b * y⁻¹) = (fun y : ℝ => a * b / y) := by
        ext y; rw [div_eq_mul_inv]
      have hval : a * b * -(x ^ 2)⁻¹ = -(a * b) / x ^ 2 := by
        rw [div_eq_mul_inv]; ring
      rwa [hfn, hval] at hinv
    have hd3 := (hd1.sub hd2).div_const 2
    rw [show (1 + a * b / x ^ 2) / 2 = (1 - -(a * b) / x ^ 2) / 2 by ring]
    exact hd3.hasDerivWithinAt
  have hinj : Set.InjOn ψ (Set.Ioi (0 : ℝ)) := by
    have hmono : StrictMonoOn ψ (Set.Ioi (0 : ℝ)) := by
      intro x hx y hy hxy
      dsimp [ψ]
      have hx' : 0 < x := hx
      have hy' : 0 < y := hy
      have hinv : a * b / y < a * b / x :=
        div_lt_div_of_pos_left (mul_pos ha hb) hx' hxy
      linarith
    exact hmono.injOn
  have hint_univ : ∫ u : ℝ, g u = ∫ u in Set.univ, g u := (MeasureTheory.setIntegral_univ).symm
  rw [hint_univ, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj] at h2g
  have hsimp : ∫ x in Set.Ioi (0 : ℝ), |(1 + a * b / x ^ 2) / 2| • g (ψ x) =
      2 * ∫ x in Set.Ioi (0 : ℝ), 1 / Real.sqrt ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : 0 < x := hx
    have hxne : x ≠ 0 := hx'.ne'
    simp only [smul_eq_mul, g, ψ]
    have habs : |(1 + a * b / x ^ 2) / 2| = (x ^ 2 + a * b) / (2 * x ^ 2) := by
      rw [abs_of_pos (by positivity)]
      field_simp
    rw [habs]
    have hb1sq : b₁ ^ 2 = a * b := Real.sq_sqrt (by positivity)
    have hprod : (((x - a * b / x) / 2) ^ 2 + a₁ ^ 2) * (((x - a * b / x) / 2) ^ 2 + b₁ ^ 2) =
        ((x ^ 2 + a * b) / (4 * x ^ 2)) ^ 2 * ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
      rw [hb1sq]
      dsimp [a₁]
      field_simp
      ring
    rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hne1 : x ^ 2 + a * b ≠ 0 := by positivity
    field_simp
    ring
  rw [hsimp, ← agmInt_eq_Ioi ha hb] at h2g
  linarith

private lemma agmInt_θ_const :
    ∀ n : ℕ, agmInt (θ3 ((2 : ℝ) ^ n * Real.pi) ^ 2) (θ4 ((2 : ℝ) ^ n * Real.pi) ^ 2) =
      agmInt (θ3 Real.pi ^ 2) (θ4 Real.pi ^ 2) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    have ht : 0 < (2 : ℝ) ^ k * Real.pi := by positivity
    have ht2 : 2 ≤ (2 : ℝ) ^ k * Real.pi := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hθ3 : 0 < θ3 ((2 : ℝ) ^ k * Real.pi) := θ3_pos ht
    have hθ4 : 0 < θ4 ((2 : ℝ) ^ k * Real.pi) := θ4_pos_of_two_le ht2
    have hpow : (2 : ℝ) ^ (k + 1) * Real.pi = 2 * ((2 : ℝ) ^ k * Real.pi) := by
      rw [pow_succ]; ring
    rw [hpow]
    have ha : θ3 (2 * ((2 : ℝ) ^ k * Real.pi)) ^ 2 =
        (θ3 ((2 : ℝ) ^ k * Real.pi) ^ 2 + θ4 ((2 : ℝ) ^ k * Real.pi) ^ 2) / 2 := by
      linarith [θ3_sq_add_θ4_sq ht]
    have hb : θ4 (2 * ((2 : ℝ) ^ k * Real.pi)) ^ 2 =
        Real.sqrt (θ3 ((2 : ℝ) ^ k * Real.pi) ^ 2 * θ4 ((2 : ℝ) ^ k * Real.pi) ^ 2) := by
      rw [← mul_pow, Real.sqrt_sq (mul_pos hθ3 hθ4).le]
      exact (θ3_mul_θ4 ht).symm
    rw [ha, hb, agmInt_step (sq_pos_of_pos hθ3) (sq_pos_of_pos hθ4), ih]

private lemma agmInt_θ_pi_eq :
    agmInt (θ3 Real.pi ^ 2) (θ4 Real.pi ^ 2) = Real.pi / 2 := by
  have ha : Tendsto (fun n : ℕ => θ3 ((2 : ℝ) ^ n * Real.pi) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_θ3_pow.pow 2
  have hb : Tendsto (fun n : ℕ => θ4 ((2 : ℝ) ^ n * Real.pi) ^ 2) atTop (𝓝 1) := by
    simpa using tendsto_θ4_pow.pow 2
  have hmax : Tendsto (fun n : ℕ => Real.pi / (2 * max (θ3 ((2 : ℝ) ^ n * Real.pi) ^ 2)
      (θ4 ((2 : ℝ) ^ n * Real.pi) ^ 2))) atTop (𝓝 (Real.pi / 2)) := by
    have hm : Tendsto (fun n : ℕ => max (θ3 ((2 : ℝ) ^ n * Real.pi) ^ 2)
        (θ4 ((2 : ℝ) ^ n * Real.pi) ^ 2)) atTop (𝓝 1) := by
      simpa using ha.max hb
    have hdiv := (tendsto_const_nhds (x := Real.pi)).div (hm.const_mul 2) (by norm_num : (2 : ℝ) * 1 ≠ 0)
    rw [mul_one] at hdiv
    exact hdiv
  have hmin : Tendsto (fun n : ℕ => Real.pi / (2 * min (θ3 ((2 : ℝ) ^ n * Real.pi) ^ 2)
      (θ4 ((2 : ℝ) ^ n * Real.pi) ^ 2))) atTop (𝓝 (Real.pi / 2)) := by
    have hm : Tendsto (fun n : ℕ => min (θ3 ((2 : ℝ) ^ n * Real.pi) ^ 2)
        (θ4 ((2 : ℝ) ^ n * Real.pi) ^ 2)) atTop (𝓝 1) := by
      simpa using ha.min hb
    have hdiv := (tendsto_const_nhds (x := Real.pi)).div (hm.const_mul 2) (by norm_num : (2 : ℝ) * 1 ≠ 0)
    rw [mul_one] at hdiv
    exact hdiv
  have hle : ∀ n : ℕ, Real.pi / (2 * max (θ3 ((2 : ℝ) ^ n * Real.pi) ^ 2)
      (θ4 ((2 : ℝ) ^ n * Real.pi) ^ 2)) ≤ agmInt (θ3 Real.pi ^ 2) (θ4 Real.pi ^ 2) := by
    intro n
    rw [← agmInt_θ_const n]
    have ht : 0 < (2 : ℝ) ^ n * Real.pi := by positivity
    have ht2 : 2 ≤ (2 : ℝ) ^ n * Real.pi := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    exact (agmInt_bounds (sq_pos_of_pos (θ3_pos ht)) (sq_pos_of_pos (θ4_pos_of_two_le ht2))).1
  have hge : ∀ n : ℕ, agmInt (θ3 Real.pi ^ 2) (θ4 Real.pi ^ 2) ≤
      Real.pi / (2 * min (θ3 ((2 : ℝ) ^ n * Real.pi) ^ 2)
        (θ4 ((2 : ℝ) ^ n * Real.pi) ^ 2)) := by
    intro n
    rw [← agmInt_θ_const n]
    have ht : 0 < (2 : ℝ) ^ n * Real.pi := by positivity
    have ht2 : 2 ≤ (2 : ℝ) ^ n * Real.pi := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    exact (agmInt_bounds (sq_pos_of_pos (θ3_pos ht)) (sq_pos_of_pos (θ4_pos_of_two_le ht2))).2
  have h1 : Real.pi / 2 ≤ agmInt (θ3 Real.pi ^ 2) (θ4 Real.pi ^ 2) :=
    le_of_tendsto hmax (Eventually.of_forall hle)
  have h2 : agmInt (θ3 Real.pi ^ 2) (θ4 Real.pi ^ 2) ≤ Real.pi / 2 :=
    ge_of_tendsto hmin (Eventually.of_forall hge)
  linarith

private lemma θ3_pi_sq_eq_agmInt :
    θ3 Real.pi ^ 2 = (2 * Real.sqrt 2 / Real.pi) * agmInt (Real.sqrt 2) 1 := by
  have hpos : 0 < θ3 Real.pi ^ 2 := sq_pos_of_pos (θ3_pos Real.pi_pos)
  have hscale1 : agmInt (θ3 Real.pi ^ 2) (θ4 Real.pi ^ 2) =
      agmInt 1 (1 / Real.sqrt 2) / θ3 Real.pi ^ 2 := by
    have h4 : θ4 Real.pi ^ 2 = θ3 Real.pi ^ 2 * (1 / Real.sqrt 2) := by
      rw [θ4_pi_sq_eq]; ring
    rw [h4]
    simpa only [mul_one] using agmInt_scale (a := 1) (b := 1 / Real.sqrt 2) hpos
  have hscale2 : agmInt 1 (1 / Real.sqrt 2) = Real.sqrt 2 * agmInt (Real.sqrt 2) 1 := by
    have hs2 : 0 < 1 / Real.sqrt 2 := by positivity
    have hsc := agmInt_scale (c := 1 / Real.sqrt 2) (a := Real.sqrt 2) (b := 1) hs2
    rw [one_div_mul_cancel (by positivity : Real.sqrt 2 ≠ 0), mul_one] at hsc
    rw [hsc]
    field_simp
  rw [agmInt_θ_pi_eq, hscale2] at hscale1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hne : θ3 Real.pi ^ 2 ≠ 0 := hpos.ne'
  have hmul : Real.pi / 2 * θ3 Real.pi ^ 2 = Real.sqrt 2 * agmInt (Real.sqrt 2) 1 := by
    rwa [eq_div_iff hne] at hscale1
  field_simp
  linarith

/-! ### 6. Evaluating agmInt(√2, 1) via Beta and Gamma functions -/

private lemma agmInt_sqrt2_one_eq_lemniscate :
    agmInt (Real.sqrt 2) 1 = ∫ u in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - u ^ 4) := by
  let s := Set.Ioo (0 : ℝ) (Real.pi / 2)
  have himg : Real.cos '' s = Set.Ioo (0 : ℝ) 1 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, s]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      constructor
      · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht1⟩
      · have h0 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_refl _, Real.pi_pos.le⟩
        have ht : t ∈ Set.Icc 0 Real.pi := ⟨ht0.le, by linarith [Real.pi_pos]⟩
        simpa [Real.cos_zero] using Real.strictAntiOn_cos h0 ht ht0
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.arccos u, ⟨Real.arccos_pos.mpr hu1, Real.arccos_lt_pi_div_two.mpr hu0⟩, ?_⟩
      exact Real.cos_arccos (by linarith) hu1.le
  have hderiv : ∀ t ∈ s, HasDerivWithinAt Real.cos (-Real.sin t) s t :=
    fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt
  have hinj : Set.InjOn Real.cos s :=
    (Real.strictAntiOn_cos.mono (fun t ht => ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩)).injOn
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  rw [agmInt]
  refine setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
  simp only [smul_eq_mul]
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
  rw [abs_neg, abs_of_pos hsin]
  have hsc : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hfac1 : 1 - Real.cos t ^ 4 = Real.sin t ^ 2 * (1 + Real.cos t ^ 2) := by
    have : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by linarith
    calc 1 - Real.cos t ^ 4 = (1 - Real.cos t ^ 2) * (1 + Real.cos t ^ 2) := by ring
      _ = Real.sin t ^ 2 * (1 + Real.cos t ^ 2) := by rw [this]
  have hfac2 : Real.sqrt 2 ^ 2 * Real.cos t ^ 2 + 1 ^ 2 * Real.sin t ^ 2 = 1 + Real.cos t ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [hfac1, hfac2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsin.le]
  have hsne : Real.sin t ≠ 0 := hsin.ne'
  field_simp

private lemma lemniscate_eq_quarter_beta :
    ∫ u in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - u ^ 4) =
      (1 / 4 : ℝ) * ∫ v in Set.Ioo (0 : ℝ) 1, v ^ ((1 / 4 : ℝ) - 1) * (1 - v) ^ ((1 / 2 : ℝ) - 1) := by
  let s := Set.Ioo (0 : ℝ) 1
  let φ : ℝ → ℝ := fun u => u ^ 4
  have himg : φ '' s = s := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioo, φ, s]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact ⟨by positivity, pow_lt_one₀ hu0.le hu1 (by norm_num)⟩
    · rintro ⟨hv0, hv1⟩
      refine ⟨v ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hv0 _, ?_⟩, ?_⟩
      · exact Real.rpow_lt_one hv0.le hv1 (by norm_num)
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]
        norm_num
  have hderiv : ∀ u ∈ s, HasDerivWithinAt φ (4 * u ^ 3) s u := by
    intro u _
    have := hasDerivAt_pow 4 u
    simpa using this.hasDerivWithinAt
  have hinj : Set.InjOn φ s := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx.1.le
    have hy0 : 0 ≤ y := hy.1.le
    have h4 : x ^ 4 = y ^ 4 := hxy
    have h2 : x ^ 2 = y ^ 2 := by
      have : (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · nlinarith [sq_nonneg x, sq_nonneg y]
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun v : ℝ => v ^ ((1 / 4 : ℝ) - 1) * (1 - v) ^ ((1 / 2 : ℝ) - 1))
  rw [himg] at hsub
  have h4 : ∫ u in s, |4 * u ^ 3| • ((φ u) ^ ((1 / 4 : ℝ) - 1) * (1 - φ u) ^ ((1 / 2 : ℝ) - 1)) =
      4 * ∫ u in s, 1 / Real.sqrt (1 - u ^ 4) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    simp only [smul_eq_mul, φ]
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have h4lt : u ^ 4 < 1 := pow_lt_one₀ hu0.le hu1 (by norm_num)
    have habs : |4 * u ^ 3| = 4 * u ^ 3 := abs_of_pos (by positivity)
    rw [habs]
    have hp1 : (u ^ 4) ^ ((1 / 4 : ℝ) - 1) = (u ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast u 4, ← Real.rpow_mul hu0.le]
      have hexp : ((4 : ℕ) : ℝ) * ((1 / 4 : ℝ) - 1) = (-3 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hu0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hp2 : (1 - u ^ 4) ^ ((1 / 2 : ℝ) - 1) = 1 / Real.sqrt (1 - u ^ 4) := by
      have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
    rw [hp1, hp2]
    have hu3 : u ^ 3 ≠ 0 := by positivity
    field_simp
  rw [h4] at hsub
  linarith

private lemma beta_quarter_half_eq :
    ∫ v in Set.Ioo (0 : ℝ) 1, v ^ ((1 / 4 : ℝ) - 1) * (1 - v) ^ ((1 / 2 : ℝ) - 1) =
      Real.Gamma (1 / 4) * Real.Gamma (1 / 2) / Real.Gamma (3 / 4) := by
  have hcg := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (1 / 4 : ℂ)) (t := (1 / 2 : ℂ))
    (by norm_num) (by norm_num)
  have hbeta : Complex.betaIntegral (1 / 4 : ℂ) (1 / 2 : ℂ) =
      ((∫ v in Set.Ioo (0 : ℝ) 1, v ^ ((1 / 4 : ℝ) - 1) * (1 - v) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    symm
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo (fun v hv => ?_)
    have hv0 : 0 ≤ v := hv.1.le
    have hv1 : 0 ≤ 1 - v := by linarith [hv.2]
    push_cast
    rw [Complex.ofReal_cpow hv0, Complex.ofReal_cpow hv1]
    push_cast
    rfl
  rw [hbeta] at hcg
  have h14 : Complex.Gamma (1 / 4 : ℂ) = ((Real.Gamma (1 / 4) : ℝ) : ℂ) := by
    simpa using Complex.Gamma_ofReal (1 / 4 : ℝ)
  have h12 : Complex.Gamma (1 / 2 : ℂ) = ((Real.Gamma (1 / 2) : ℝ) : ℂ) := by
    simpa using Complex.Gamma_ofReal (1 / 2 : ℝ)
  have h34 : Complex.Gamma ((1 / 4 : ℂ) + (1 / 2 : ℂ)) = ((Real.Gamma (3 / 4) : ℝ) : ℂ) := by
    have : (1 / 4 : ℂ) + (1 / 2 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.Gamma_ofReal]
  rw [h14, h12, h34] at hcg
  have hreal : Real.Gamma (1 / 4) * Real.Gamma (1 / 2) =
      Real.Gamma (3 / 4) * ∫ v in Set.Ioo (0 : ℝ) 1, v ^ ((1 / 4 : ℝ) - 1) * (1 - v) ^ ((1 / 2 : ℝ) - 1) := by
    exact_mod_cast hcg
  have hg34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [eq_div_iff hg34, mul_comm]
  exact hreal.symm

private lemma main_proof :
    ∑' k : ℕ, (a k : ℝ) / Real.exp (k * Real.pi) = Real.sqrt Real.pi / Real.Gamma (3 / 4) ^ 2 := by
  rw [target_sum_eq_θ3_sq, θ3_pi_sq_eq_agmInt, agmInt_sqrt2_one_eq_lemniscate,
    lemniscate_eq_quarter_beta, beta_quarter_half_eq, Real.Gamma_one_half_eq]
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  have hsub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  have hsin : Real.sin (Real.pi * (1 / 4)) = Real.sqrt 2 / 2 := by
    rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four]
  rw [hsub, hsin] at href
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hg34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hg14 : Real.Gamma (1 / 4) = Real.sqrt 2 * Real.pi / Real.Gamma (3 / 4) := by
    rw [eq_div_iff hg34]
    rw [href]
    field_simp
    nlinarith [hsq2]
  rw [hg14]
  field_simp
  nlinarith [hsq2]

end OMA.S_oeis_a004018.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a004018.main :=
  OMA.S_oeis_a004018.Proof.main_proof
