import OMAStatements.S_mo_196024
import Mathlib

open scoped BigOperators ComplexConjugate
open OMA.S_mo_196024

namespace OMA.P_mo_196024

open MvPolynomial

private noncomputable def circleEquation (c : ℂ) (r : ℝ) : MvPolynomial (Fin 2) ℂ :=
  (X 0 - C c) * (X 1 - C (conj c)) - C ((r : ℂ) ^ 2)

private def coordinates (z : ℂ) (i : Fin 2) : ℂ :=
  if i = 0 then z else conj z

private theorem circleEquation_eval (c z : ℂ) (r : ℝ) :
    eval (coordinates z) (circleEquation c r) = ((Complex.normSq (z - c) - r ^ 2 : ℝ) : ℂ) := by
  simp only [circleEquation, map_sub, map_mul, eval_X, eval_C]
  change (z - c) * (conj z - conj c) - (r : ℂ) ^ 2 = _
  rw [← map_sub (starRingEnd ℂ), Complex.mul_conj, Complex.ofReal_sub, Complex.ofReal_pow]

private theorem circleEquation_degree (c : ℂ) (r : ℝ) (i : Fin 2) :
    (circleEquation c r).degreeOf i ≤ 1 := by
  have hfactor (j : Fin 2) (a : ℂ) :
      (X j - C a).degreeOf i ≤ if i = j then 1 else 0 := by
    simpa [degreeOf_X] using degreeOf_sub_le i (X j : MvPolynomial (Fin 2) ℂ) (C a)
  unfold circleEquation
  refine (degreeOf_sub_le _ _ _).trans ?_
  rw [degreeOf_C, max_eq_left (Nat.zero_le _)]
  refine (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add (hfactor 0 c) (hfactor 1 (conj c))).trans ?_)
  fin_cases i <;> decide

private abbrev Features (k : ℕ) := (Fin (k + 1) × Fin (k + 1)) → ℂ

private def features (k : ℕ) (z : ℂ) : Features k :=
  fun ij => z ^ ij.1.val * conj z ^ ij.2.val

private noncomputable def evaluationFunctional {k : ℕ} (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ i, p.degreeOf i ≤ k) : Features k →ₗ[ℂ] ℂ :=
  ∑ m : p.support, p.coeff m.val • LinearMap.proj
    (⟨m.val 0, Nat.lt_succ_of_le ((monomial_le_degreeOf 0 m.property).trans (hp 0))⟩,
     ⟨m.val 1, Nat.lt_succ_of_le ((monomial_le_degreeOf 1 m.property).trans (hp 1))⟩)

private theorem evaluationFunctional_apply {k : ℕ} (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ i, p.degreeOf i ≤ k) (z : ℂ) :
    evaluationFunctional p hp (features k z) = eval (coordinates z) p := by
  symm
  calc
    eval (coordinates z) p =
        ∑ m ∈ p.support, p.coeff m * (z ^ m 0 * conj z ^ m 1) := by
      conv_lhs => rw [p.as_sum]
      rw [eval_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp [coordinates]
    _ = evaluationFunctional p hp (features k z) := by
      rw [← Finset.sum_attach p.support]
      simp [evaluationFunctional, features, Finset.univ_eq_attach]

/-- Choose points whose evaluation vectors span all the evaluation vectors of the set. -/
private theorem spanning_points (k : ℕ) (s : Finset ℂ) :
    ∃ t ⊆ s, t.card ≤ (k + 1) ^ 2 ∧
      ∀ z ∈ s, features k z ∈ Submodule.span ℂ (t.image (features k) : Set (Features k)) := by
  classical
  let v := s.image (features k)
  obtain ⟨basis, hb, hcard, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℂ (v : Set (Features k))
  have preimage (b : basis) : ∃ z ∈ s, features k z = b.val :=
    Finset.mem_image.mp (hb b.property)
  let point (b : basis) : ℂ := (preimage b).choose
  let t := basis.attach.image point
  have ht : t ⊆ s := by
    intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    exact (preimage b).choose_spec.1
  have hdim : Module.finrank ℂ (Features k) = (k + 1) ^ 2 := by
    simp [Features, pow_two]
  refine ⟨t, ht, ?_, ?_⟩
  · calc
      t.card ≤ basis.attach.card := Finset.card_image_le
      _ = basis.card := Finset.card_attach
      _ = Module.finrank ℂ (Submodule.span ℂ (v : Set (Features k))) := hcard
      _ ≤ Module.finrank ℂ (Features k) := Submodule.finrank_le _
      _ = _ := hdim
  · intro z hz
    have hz' : features k z ∈ Submodule.span ℂ (v : Set (Features k)) :=
      Submodule.subset_span (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    rw [← hspan] at hz'
    refine Submodule.span_mono ?_ hz'
    intro b hb'
    let b' : basis := ⟨b, hb'⟩
    exact Finset.mem_image.mpr ⟨point b', Finset.mem_image.mpr
      ⟨b', Finset.mem_attach _ _, rfl⟩, (preimage b').choose_spec.2⟩

private theorem upper_bound (k : ℕ) : Threshold k ((k + 1) ^ 2) := by
  classical
  intro s hs hcover
  obtain ⟨t, hts, htcard, hspan⟩ := spanning_points k s
  obtain ⟨u, htu, hus, hucard⟩ := Finset.exists_subsuperset_card_eq hts htcard hs
  obtain ⟨center, radius, hpos, hucover⟩ := hcover u hus hucard
  let p : MvPolynomial (Fin 2) ℂ :=
    ∏ i : Fin k, circleEquation (center i) (radius i)
  have hp (j : Fin 2) : p.degreeOf j ≤ k := by
    refine (degreeOf_prod_le _ _ _).trans ?_
    calc
      ∑ i : Fin k, (circleEquation (center i) (radius i)).degreeOf j ≤
          ∑ _i : Fin k, 1 := Finset.sum_le_sum (fun i _ => circleEquation_degree _ _ _)
      _ = k := by simp
  have hzero (z : ℂ) :
      eval (coordinates z) p = 0 ↔ ∃ i, Complex.normSq (z - center i) = radius i ^ 2 := by
    simp only [p, map_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      circleEquation_eval, Complex.ofReal_eq_zero, sub_eq_zero]
  have hker : Submodule.span ℂ (t.image (features k) : Set (Features k)) ≤
      LinearMap.ker (evaluationFunctional p hp) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
    exact LinearMap.mem_ker.mpr
      ((evaluationFunctional_apply p hp z).trans ((hzero z).mpr (hucover z (htu hz))))
  refine ⟨center, radius, hpos, fun z hz => (hzero z).mp ?_⟩
  exact (evaluationFunctional_apply p hp z).symm.trans (LinearMap.mem_ker.mp (hker (hspan z hz)))

private theorem two_points_circle {x y : ℂ} (hxy : x ≠ y) :
    ∃ c : ℂ, ∃ r : ℝ, 0 < r ∧ Complex.normSq (x - c) = r ^ 2 ∧
      Complex.normSq (y - c) = r ^ 2 := by
  let c := (x + y) / 2
  let r := Real.sqrt (Complex.normSq (x - y)) / 2
  have hpos : 0 < Complex.normSq (x - y) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hxy)
  have hx : x - c = (x - y) * ((1 / 2 : ℝ) : ℂ) := by
    dsimp [c]
    push_cast
    ring
  have hy : y - c = -(x - c) := by
    dsimp [c]
    ring
  have hr : Complex.normSq (x - c) = r ^ 2 := by
    rw [hx, Complex.normSq_mul, Complex.normSq_ofReal]
    dsimp [r]
    rw [div_pow, Real.sq_sqrt hpos.le]
    ring
  exact ⟨c, r, div_pos (Real.sqrt_pos.2 hpos) (by norm_num), hr,
    by rwa [hy, Complex.normSq_neg]⟩

private theorem small_cover (k : ℕ) (s : Finset ℂ) (hs : s.card ≤ 2 * k) : Covered k s := by
  classical
  induction k generalizing s with
  | zero =>
    have hempty : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | succ k ih =>
    by_cases ht : s.card ≤ 1
    · obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp ht
      refine ⟨fun _ => x - 1, fun _ => 1, fun _ => by norm_num, ?_⟩
      intro z hz
      have hzx := Finset.mem_singleton.mp (hx hz)
      subst z
      exact ⟨0, by simp⟩
    · obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (show 2 ≤ s.card by omega)
      obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp htcard
      have hrest : (s \ t).card ≤ 2 * k := by
        rw [Finset.card_sdiff_of_subset hts, htcard]
        omega
      obtain ⟨center, radius, hpos, hcover⟩ := ih _ hrest
      obtain ⟨c, r, hr, hxc, hyc⟩ := two_points_circle hxy
      refine ⟨Fin.cons c center, Fin.cons r radius, ?_, ?_⟩
      · exact Fin.cases (by simpa using hr) (fun i => by simpa using hpos i)
      · intro z hz
        by_cases hzt : z ∈ t
        · rw [hpair] at hzt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzt
          refine ⟨0, ?_⟩
          rcases hzt with rfl | rfl
          · simpa using hxc
          · simpa using hyc
        · obtain ⟨i, hi⟩ := hcover z (Finset.mem_sdiff.mpr ⟨hz, hzt⟩)
          exact ⟨i.succ, by simpa using hi⟩

private theorem circle_real_card (s : Finset ℂ) (hs : ∀ z ∈ s, z.im = 0) (c : ℂ) (r : ℝ) :
    (s.filter fun z => Complex.normSq (z - c) = r ^ 2).card ≤ 2 := by
  classical
  let t := s.filter fun z => Complex.normSq (z - c) = r ^ 2
  change t.card ≤ 2
  by_cases ht : t.Nonempty
  · obtain ⟨z, hz⟩ := ht
    let reflected : ℂ := ((2 * c.re - z.re : ℝ) : ℂ)
    have hsub : t ⊆ {z, reflected} := by
      intro w hw
      obtain ⟨hzs, hzc⟩ := Finset.mem_filter.mp hz
      obtain ⟨hws, hwc⟩ := Finset.mem_filter.mp hw
      have hzi := hs z hzs
      have hwi := hs w hws
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hzi, hwi] at hzc hwc
      have hfactor : (w.re - z.re) * (w.re + z.re - 2 * c.re) = 0 := by
        calc
          _ = (w.re - c.re) * (w.re - c.re) - (z.re - c.re) * (z.re - c.re) := by ring
          _ = 0 := by linarith only [hzc, hwc]
      rcases mul_eq_zero.mp hfactor with hre | hre
      · have hwz : w = z := Complex.ext (sub_eq_zero.mp hre) (hwi.trans hzi.symm)
        simp [hwz]
      · have hwr : w = reflected := Complex.ext (by
          change w.re = 2 * c.re - z.re
          linarith only [hre]) (by simpa [reflected] using hwi)
        simp [hwr]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

private theorem real_cover_card (k : ℕ) (s : Finset ℂ) (hs : ∀ z ∈ s, z.im = 0)
    (hcovered : Covered k s) : s.card ≤ 2 * k := by
  classical
  obtain ⟨center, radius, _, hcover⟩ := hcovered
  let onCircle (i : Fin k) := s.filter fun z => Complex.normSq (z - center i) = radius i ^ 2
  have hsubset : s ⊆ Finset.univ.biUnion onCircle := by
    intro z hz
    obtain ⟨i, hi⟩ := hcover z hz
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hz, hi⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion onCircle).card := Finset.card_le_card hsubset
    _ ≤ ∑ i : Fin k, (onCircle i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin k, 2 := Finset.sum_le_sum (fun i _ => circle_real_card s hs _ _)
    _ = 2 * k := by simp [mul_comm]

private theorem lower_bound (k n : ℕ) (h : Threshold k n) : 2 * k + 1 ≤ n := by
  classical
  by_contra! hn
  let s := (Finset.range (2 * k + 1)).image (fun m : ℕ => (m : ℂ))
  have hcard : s.card = 2 * k + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hreal : ∀ z ∈ s, z.im = 0 := by
    intro z hz
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
    simp
  have hcovered := h s (by omega) fun t _ ht => small_cover k t (by omega)
  have hbound := real_cover_card k s hreal hcovered
  omega

end OMA.P_mo_196024

open OMA.P_mo_196024 in
theorem OMA.solution : type_of% @OMA.S_mo_196024.main := by
  intro k _
  exact ⟨upper_bound k, lower_bound k⟩
