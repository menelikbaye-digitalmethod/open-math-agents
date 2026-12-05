import OMAStatements.S_arxiv_2610_30146

open Set OMA.S_arxiv_2610_30146
open scoped BigOperators

private theorem coordinate_mem {u B v : ℝ} (hu : u ∈ Icc 0 B) (hv : v ∈ Icc 0 u) :
    v ∈ Icc 0 B ∧ u - v ∈ Icc 0 B := by
  exact ⟨⟨hv.1, hv.2.trans hu.2⟩, ⟨sub_nonneg.mpr hv.2, by linarith [hv.1, hu.2]⟩⟩

private theorem minmax_mem {B x y : ℝ} (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B) :
    min x y ∈ Icc 0 B ∧ max x y ∈ Icc 0 B :=
  ⟨⟨le_min hx.1 hy.1, (min_le_left ..).trans hx.2⟩,
    ⟨hx.1.trans (le_max_left ..), max_le hx.2 hy.2⟩⟩

private theorem ordered_equilibrium {g : ℝ → ℝ} {x y r : ℝ}
    (hg : StrictMono g) (hx : 0 ≤ g x) (hr : 0 < r) (h : r * g x = g y) :
    max r r⁻¹ * g (min x y) = g (max x y) := by
  by_cases hc : r ≤ 1
  · have hyx : y ≤ x := hg.le_iff_le.mp (by rw [← h]; nlinarith)
    have hi : 1 ≤ r⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hr, one_mul]
      exact hc
    have hri : r ≤ r⁻¹ := hc.trans hi
    rw [max_eq_right hri, min_eq_right hyx, max_eq_left hyx, ← h]
    field_simp
  · have hc' : 1 ≤ r := (lt_of_not_ge hc).le
    have hxy : x ≤ y := hg.le_iff_le.mp (by rw [← h]; nlinarith)
    have hri : r⁻¹ ≤ r := by
      have hh : r⁻¹ ≤ 1 := by
        rw [inv_eq_one_div, div_le_iff₀ hr]
        simpa using hc'
      exact hh.trans hc'
    rw [max_eq_left hri, min_eq_left hxy, max_eq_right hxy]
    exact h

private theorem iterateError {g T : ℝ → ℝ} {s S ρ C : ℝ}
    (hs : s ∈ Icc 0 S) (hρ : 0 ≤ ρ) (hT : MapsTo T (Icc 0 S) (Icc 0 S))
    (hstep : ∀ x ∈ Icc 0 S, |ρ * g (T x) - g x| ≤ C) :
    ∀ n : ℕ, |ρ ^ n * g ((T^[n]) s) - g s| ≤ C * ∑ i ∈ Finset.range n, ρ ^ i := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (T^[n]) s ∈ Icc 0 S := hT.iterate n hs
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ]
    calc
      |ρ ^ n * ρ * g (T ((T^[n]) s)) - g s|
          ≤ |ρ ^ n * ρ * g (T ((T^[n]) s)) - ρ ^ n * g ((T^[n]) s)| +
              |ρ ^ n * g ((T^[n]) s) - g s| := abs_sub_le _ _ _
      _ = ρ ^ n * |ρ * g (T ((T^[n]) s)) - g ((T^[n]) s)| +
              |ρ ^ n * g ((T^[n]) s) - g s| := by
        rw [mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hρ _)]
      _ ≤ ρ ^ n * C + C * ∑ i ∈ Finset.range n, ρ ^ i :=
        add_le_add (mul_le_mul_of_nonneg_left (hstep _ hmem) (pow_nonneg hρ _)) ih
      _ = C * ((∑ i ∈ Finset.range n, ρ ^ i) + ρ ^ n) := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30146.main := by
  intro g hgen B hB
  obtain ⟨M, hM⟩ := hgen.1.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc ..) (isCompact_Icc : IsCompact (Icc (0 : ℝ) B))
  obtain ⟨z, _, hz⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) B)).exists_isMinOn
    ⟨0, ⟨le_rfl, hB⟩⟩ hgen.1.continuous_deriv_one.continuousOn
  set m := deriv g z
  have hm : 0 < m := hgen.2.2 z
  have hzero : g 0 = 0 := hgen.2.1.map_zero
  have hlow (t : ℝ) (ht : t ∈ Icc 0 B) : m * t ≤ g t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, mul_zero, hzero]
    obtain ⟨v, hv, he⟩ := exists_deriv_eq_slope g h hgen.1.continuous.continuousOn
      (hgen.1.differentiable one_ne_zero).differentiableOn
    have hv' : v ∈ Icc 0 B := ⟨hv.1.le, hv.2.le.trans ht.2⟩
    rw [hzero, sub_zero, sub_zero] at he
    exact (le_div_iff₀ h).1 (he ▸ hz hv')
  refine ⟨M, m, hm, hM, hlow, ?_⟩
  intro V perturbed T r S δ hr _ _ hSB _ hV hp hδ s hs n R η hη
  dsimp only
  set ρ : ℝ := max r r⁻¹
  set a : ℝ := deriv g 0
  set C : ℝ := (ρ + 1) * (M : ℝ) * δ
  set E : ℝ := C * ∑ i ∈ Finset.range n, ρ ^ i
  intro hlinear hR
  have ha : 0 < a := hgen.2.2 0
  have hρ : 0 < ρ := hr.trans_le (le_max_left _ _)
  have hmn : 0 < m * ρ ^ n := mul_pos hm (pow_pos hρ _)
  have hmono : StrictMono g := strictMono_of_deriv_pos hgen.2.2
  have hT : MapsTo T (Icc 0 S) (Icc 0 S) := by
    intro x hx
    obtain ⟨u, hu, hl, ht⟩ := hp.2 x hx
    have hc := coordinate_mem hu (hp.1 u hu)
    rw [ht]
    exact ⟨(minmax_mem hc.1 hc.2).1.1, (min_le_max.trans_eq hl.symm).trans hx.2⟩
  have hstep (x : ℝ) (hx : x ∈ Icc 0 S) : |ρ * g (T x) - g x| ≤ C := by
    obtain ⟨u, hu, hx', ht⟩ := hp.2 x hx
    obtain ⟨hv, heq⟩ := hV u hu
    have hpr := coordinate_mem hu (hp.1 u hu)
    have hvr := coordinate_mem hu hv
    have hgr := minmax_mem hvr.1 hvr.2
    have hgp := minmax_mem hpr.1 hpr.2
    let v₀ := min (V u) (u - V u)
    let x₀ := max (V u) (u - V u)
    have he : ρ * g v₀ = g x₀ :=
      ordered_equilibrium hmono (hgen.2.1.map_zero ▸ hmono.monotone hv.1) hr heq
    have hδ' : |(u - perturbed u) - (u - V u)| ≤ δ := by
      have heq' : (u - perturbed u) - (u - V u) = V u - perturbed u := by ring
      rw [heq', abs_sub_comm]
      exact hδ u hu
    have hvnear : |T x - v₀| ≤ δ := by
      rw [ht]
      exact (abs_min_sub_min_le_max ..).trans (max_le (hδ u hu) hδ')
    have hxnear : |x - x₀| ≤ δ := by
      rw [hx']
      exact (abs_max_sub_max_le_max ..).trans (max_le (hδ u hu) hδ')
    have hvbounds : T x ∈ Icc 0 B := ht ▸ hgp.1
    have hxbounds : x ∈ Icc 0 B := hx' ▸ hgp.2
    have hgv : |g (T x) - g v₀| ≤ (M : ℝ) * δ := by
      have h := hM.dist_le_mul _ hvbounds _ hgr.1
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hvnear M.coe_nonneg)
    have hgx : |g x₀ - g x| ≤ (M : ℝ) * δ := by
      rw [abs_sub_comm]
      have h := hM.dist_le_mul _ hxbounds _ hgr.2
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hxnear M.coe_nonneg)
    calc
      |ρ * g (T x) - g x| ≤ |ρ * g (T x) - g x₀| + |g x₀ - g x| := abs_sub_le ..
      _ = ρ * |g (T x) - g v₀| + |g x₀ - g x| := by
        rw [← he, ← mul_sub, abs_mul, abs_of_pos hρ, he]
      _ ≤ ρ * ((M : ℝ) * δ) + (M : ℝ) * δ :=
        add_le_add (mul_le_mul_of_nonneg_left hgv hρ.le) hgx
      _ = C := by dsimp [C]; ring
  let t := (T^[n]) s
  have ht : t ∈ Icc 0 B := by
    have h := hT.iterate n hs
    exact ⟨h.1, h.2.trans hSB⟩
  have err : |ρ ^ n * g t - g s| ≤ E := iterateError hs hρ.le hT hstep n
  have hbound : (m * ρ ^ n) * t ≤ g s + E := by
    have h := mul_le_mul_of_nonneg_left (hlow t ht) (pow_nonneg hρ.le n)
    have h' := (abs_sub_le_iff.mp err).1
    nlinarith
  have htR : t ∈ Icc 0 R := ⟨ht.1, ((le_div_iff₀ hmn).2 (by
    simpa only [mul_comm (m * ρ ^ n)] using hbound)).trans hR⟩
  have hterm : ρ ^ n * |g t - a * t| ≤ η * (g s + E) / m := by
    apply (le_div_iff₀ hm).2
    calc
      (ρ ^ n * |g t - a * t|) * m ≤ (ρ ^ n * (η * t)) * m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlinear t htR) (pow_nonneg hρ.le n)) hm.le
      _ = η * ((m * ρ ^ n) * t) := by ring
      _ ≤ η * (g s + E) := mul_le_mul_of_nonneg_left hbound hη
  change |ρ ^ n * t - g s / a| ≤ E / a + η * (g s + E) / (a * m)
  calc
    |ρ ^ n * t - g s / a| =
        |(ρ ^ n * (a * t) - g s) / a| := by congr 1; field_simp
    _ = |ρ ^ n * (a * t) - g s| / a := by rw [abs_div, abs_of_pos ha]
    _ ≤ (|ρ ^ n * (a * t) - ρ ^ n * g t| + |ρ ^ n * g t - g s|) / a :=
      div_le_div_of_nonneg_right (abs_sub_le ..) ha.le
    _ = (ρ ^ n * |g t - a * t| + |ρ ^ n * g t - g s|) / a := by
      rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hρ _), abs_sub_comm (a * t)]
    _ ≤ (η * (g s + E) / m + E) / a :=
      div_le_div_of_nonneg_right (add_le_add hterm err) ha.le
    _ = E / a + η * (g s + E) / (a * m) := by ring
