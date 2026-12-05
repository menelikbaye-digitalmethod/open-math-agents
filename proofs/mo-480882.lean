import OMAStatements.S_mo_480882

/-!
# Uniqueness of the normalized Newton expansions

At the common center $z=1$, the Taylor coefficients satisfy a triangular
system. A strict difference in one node bounds the normalized diagonal away
from zero beyond that index, and Gaussian decay gives a tail contraction.
-/

namespace OMA.Mo480882

open Finset Filter
open scoped BigOperators Topology
open OMA.S_mo_480882 (expansion)

private noncomputable def elementary {R : Type*} [CommSemiring R]
    (w : ℕ → R) (k n : ℕ) : R :=
  ∑ s ∈ (range k).powersetCard n, ∏ i ∈ s, w i

private theorem elementary_nonneg {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (k n : ℕ) :
    0 ≤ elementary w k n :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hw i

private theorem elementary_le {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (k n : ℕ) :
    elementary u k n ≤ elementary v k n :=
  sum_le_sum fun _ _ => prod_le_prod (fun i _ => hu i) (fun i _ => huv i)

private theorem elementary_eq_zero {R : Type*} [CommSemiring R] (w : ℕ → R)
    {k n : ℕ} (h : k < n) : elementary w k n = 0 := by
  have he : (range k).powersetCard n = ∅ := powersetCard_eq_empty.mpr (by simpa using h)
  simp [elementary, he]

private theorem elementary_diag {R : Type*} [CommSemiring R] (w : ℕ → R) (n : ℕ) :
    elementary w n n = ∏ i ∈ range n, w i := by
  simpa only [elementary, card_range, sum_singleton] using
    congrArg (fun s : Finset (Finset ℕ) => ∑ t ∈ s, ∏ i ∈ t, w i)
      (powersetCard_self (range n))

private theorem prod_one_add_eq_sum {R : Type*} [CommSemiring R]
    (w : ℕ → R) (k : ℕ) (t : R) :
    ∏ j ∈ range k, (1 + w j * t) = ∑ n ∈ range (k + 1), elementary w k n * t ^ n := by
  calc
    _ = ∑ s ∈ (range k).powerset, (∏ j ∈ s, w j) * t ^ s.card := by
      simp_rw [add_comm (1 : R), Finset.prod_add, prod_const_one, mul_one, prod_mul_distrib,
        prod_const]
    _ = _ := by
      rw [powerset_card_biUnion, sum_biUnion]
      · simp only [card_range, elementary, sum_mul]
        refine sum_congr rfl fun n _ => sum_congr rfl fun s hs => ?_
        rw [(mem_powersetCard.mp hs).2]
      · exact fun _ _ _ _ h => (range k).pairwise_disjoint_powersetCard h

private theorem fin_val_le_of_strictMono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    (i : Fin n) : (i : ℕ) ≤ f i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (hf Fin.castSucc_lt_succ))

private theorem elementary_le_choose {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hwmono : Antitone w) (k n : ℕ) :
    elementary w k n ≤ (k.choose n : ℝ) * ∏ j ∈ range n, w j := by
  unfold elementary
  calc
    _ ≤ ∑ _s ∈ (range k).powersetCard n, ∏ j ∈ range n, w j := by
      refine sum_le_sum fun s hs => ?_
      let e := s.orderEmbOfFin (mem_powersetCard.mp hs).2
      rw [← map_orderEmbOfFin_univ s (mem_powersetCard.mp hs).2, prod_map,
        ← Fin.prod_univ_eq_prod_range w n]
      exact prod_le_prod (fun i _ => hw (e i))
        (fun i _ => hwmono (fin_val_le_of_strictMono e.strictMono i))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard, card_range]

private theorem diagonal_gap {u v : ℕ → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 < v i)
    (huv : ∀ i, u i ≤ v i) {j n : ℕ} (hj : j < n) :
    (1 - u j / v j) * (∏ i ∈ range n, v i) ≤ elementary v n n - elementary u n n := by
  have hj' := mem_range.mpr hj
  have hle : (∏ i ∈ range n, u i) ≤ u j / v j * ∏ i ∈ range n, v i := by
    calc
      _ = u j * ∏ i ∈ (range n).erase j, u i := (mul_prod_erase _ _ hj').symm
      _ ≤ u j * ∏ i ∈ (range n).erase j, v i :=
        mul_le_mul_of_nonneg_left (prod_le_prod (fun i _ => hu i) (fun i _ => huv i)) (hu j)
      _ = _ := by
        rw [← mul_prod_erase (range n) v hj', ← mul_assoc, div_mul_cancel₀ _ (hv j).ne']
  rw [elementary_diag, elementary_diag, sub_mul, one_mul]
  exact sub_le_sub_left hle _

private theorem summable_gaussian {r C : ℝ} {c : ℕ → ℂ}
    (hr : 0 < r) (hr' : r < 1) (hc : ∀ n : ℕ, ‖c n‖ ≤ C * r ^ (n * n)) :
    Summable (fun n : ℕ => ‖c n‖ * (2 : ℝ) ^ n) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, r ^ K < 1 / 2 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hgeom : Summable (fun n : ℕ => (2 * r ^ K) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hC : 0 ≤ C := by simpa using (norm_nonneg (c 0)).trans (hc 0)
  refine (hgeom.mul_left C).of_norm_bounded_eventually_nat ((eventually_ge_atTop K).mono ?_)
  intro n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, ← pow_mul]
  calc
    _ ≤ (C * r ^ (n * n)) * 2 ^ n := mul_le_mul_of_nonneg_right (hc n) (by positivity)
    _ ≤ (C * r ^ (K * n)) * 2 ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le
          (Nat.mul_le_mul_right n hn)) hC) (by positivity)
    _ = _ := by ring

private noncomputable def nodeWeight (a : ℕ → ℝ) (j : ℕ) : ℝ := (1 + a j)⁻¹

private theorem nodeWeight_pos {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (j : ℕ) :
    0 < nodeWeight a j :=
  inv_pos.mpr (by linarith [ha j])

private theorem nodeWeight_le_one {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (j : ℕ) :
    nodeWeight a j ≤ 1 :=
  (inv_le_one₀ (by linarith [ha j])).2 (by linarith [ha j])

private theorem summable_elements {c : ℕ → ℂ} {w : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => ‖c k‖ * (2 : ℝ) ^ k))
    (hw : ∀ j, 0 ≤ w j) (hw₁ : ∀ j, w j ≤ 1) :
    Summable (fun p : ℕ × ℕ => ‖c p.1 * (elementary (R := ℝ) w p.1 p.2 : ℂ)‖) := by
  have habs (k n : ℕ) : |elementary w k n| = elementary w k n :=
    abs_of_nonneg (elementary_nonneg hw k n)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, habs]
  have hrow (k : ℕ) : HasSum (fun n => ‖c k‖ * elementary w k n)
      (‖c k‖ * ∏ j ∈ range k, (1 + w j)) := by
    have hprod : ∏ j ∈ range k, (1 + w j) = ∑ n ∈ range (k + 1), elementary w k n := by
      simpa only [one_pow, mul_one] using prod_one_add_eq_sum w k 1
    rw [hprod, mul_sum]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have hkn : k < n := by simp only [mem_range] at hn; omega
    simp [elementary_eq_zero w hkn]
  refine (summable_prod_of_nonneg (fun p =>
    mul_nonneg (norm_nonneg _) (elementary_nonneg hw p.1 p.2))).2
    ⟨fun k => (hrow k).summable, ?_⟩
  refine hc.of_nonneg_of_le (fun k => tsum_nonneg fun n =>
    mul_nonneg (norm_nonneg _) (elementary_nonneg hw k n)) fun k => ?_
  rw [(hrow k).tsum_eq]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ _j ∈ range k, (2 : ℝ) :=
      prod_le_prod (fun j _ => by linarith [hw j]) (fun j _ => by linarith [hw₁ j])
    _ = _ := by simp

private noncomputable def taylorCoeff (c : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑' k, c k * (elementary (R := ℝ) w k n : ℂ)

private theorem elementary_ofReal (w : ℕ → ℝ) (k n : ℕ) :
    (elementary (R := ℝ) w k n : ℂ) = elementary (fun i => (w i : ℂ)) k n := by
  simp [elementary]

private theorem shifted_factor {a : ℝ} (ha : 0 ≤ a) (z : ℂ) :
    ((1 + z) + (a : ℂ)) / (1 + (a : ℂ)) = 1 + (((1 + a)⁻¹ : ℝ) : ℂ) * z := by
  have hne : (1 + (a : ℂ)) ≠ 0 := by
    exact_mod_cast (show 0 < 1 + a by linarith).ne'
  push_cast
  field_simp [hne]
  ring

private theorem expansion_hasFPowerSeries {c : ℕ → ℂ} {a : ℕ → ℝ}
    (hc : Summable (fun k : ℕ => ‖c k‖ * (2 : ℝ) ^ k)) (ha : ∀ j, 0 ≤ a j) :
    HasFPowerSeriesAt (expansion c a)
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff c (nodeWeight a))) 1 := by
  have hgrid := summable_elements hc (fun j => (nodeWeight_pos ha j).le) (nodeWeight_le_one ha)
  refine HasFPowerSeriesOnBall.hasFPowerSeriesAt (r := 1) ⟨?_, zero_lt_one, ?_⟩
  · have hs : Summable (fun n => ‖taylorCoeff c (nodeWeight a) n‖) :=
      hgrid.prod_symm.prod.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => norm_tsum_le_tsum_norm (hgrid.prod_symm.prod_factor n))
    have hr := FormalMultilinearSeries.le_radius_of_summable_norm (r := 1)
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeff c (nodeWeight a)))
    simpa [FormalMultilinearSeries.ofScalars_norm] using hr (by simpa using hs)
  · intro z hz
    have hz' : ‖z‖ ≤ 1 := by
      have h : (‖z‖₊ : ENNReal) < ((1 : NNReal) : ENNReal) := by
        simpa [enorm_eq_nnnorm] using mem_eball_zero_iff.mp hz
      exact_mod_cast (ENNReal.coe_lt_coe.mp h).le
    let f (k n : ℕ) : ℂ := c k * (elementary (R := ℝ) (nodeWeight a) k n : ℂ) * z ^ n
    have hf : Summable (Function.uncurry f) := by
      apply Summable.of_norm
      refine hgrid.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      rintro ⟨k, n⟩
      change ‖c k * (elementary (R := ℝ) (nodeWeight a) k n : ℂ) * z ^ n‖ ≤
        ‖c k * (elementary (R := ℝ) (nodeWeight a) k n : ℂ)‖
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz')
    have hcol (n : ℕ) : taylorCoeff c (nodeWeight a) n * z ^ n = ∑' k, f k n :=
      tsum_mul_right.symm
    have hrow (k : ℕ) : ∑' n, f k n =
        c k * ∏ j ∈ range k, ((1 + z) + (a j : ℂ)) / (1 + (a j : ℂ)) := by
      rw [tsum_eq_sum (s := range (k + 1)) (fun n hn => ?_)]
      · simp only [f, elementary_ofReal, mul_assoc]
        rw [← mul_sum, ← prod_one_add_eq_sum]
        congr 1
        exact prod_congr rfl fun j _ => (shifted_factor (ha j) z).symm
      · have hkn : k < n := by simp only [mem_range] at hn; omega
        simp [f, elementary_eq_zero _ hkn]
    have hsum : (∑' n, ∑' k, f k n) = expansion c a (1 + z) := by
      rw [hf.tsum_comm]
      simp only [hrow, expansion]
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, hcol]
    exact hsum ▸ hf.prod_symm.prod.hasSum

private theorem gaussian_choose_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n d : ℕ) :
    r ^ ((n + d) * (n + d)) * ((n + d).choose n : ℝ) ≤
      r ^ (n * n) * (((n : ℝ) + 1) * r ^ n) ^ d := by
  have hchoose : ((n + d).choose n : ℝ) ≤ ((n : ℝ) + 1) ^ d := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.choose_add_le_add_one_pow n d
  have hexp : n * n + n * d ≤ (n + d) * (n + d) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right n d)
  calc
    _ ≤ r ^ (n * n + n * d) * ((n : ℝ) + 1) ^ d :=
      mul_le_mul (pow_le_pow_of_le_one hr hr' hexp) hchoose (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [pow_add, pow_mul, mul_pow]; ring

private theorem triangular_row_bound {c : ℕ → ℂ} {D : ℕ → ℝ} {n : ℕ} {M r δ : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hsmall : ((n : ℝ) + 1) * r ^ n ≤ δ / 4) (hhalf : ((n : ℝ) + 1) * r ^ n ≤ 1 / 2)
    (hc : ∀ k, n < k → ‖c k‖ ≤ M * r ^ (k * k))
    (hD : ∀ k, 0 ≤ D k) (hDdiag : δ ≤ D n) (hDchoose : ∀ k, D k ≤ (k.choose n : ℝ))
    (hrow : HasSum (fun k => c k * (D k : ℂ)) 0) :
    ‖c n‖ ≤ (M / 2) * r ^ (n * n) := by
  have hbefore : ∑ k ∈ range n, c k * (D k : ℂ) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hle := hDchoose k
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk), Nat.cast_zero] at hle
    rw [le_antisymm hle (hD k), Complex.ofReal_zero, mul_zero]
  have hsplit := hrow.summable.sum_add_tsum_nat_add (n + 1)
  rw [hrow.tsum_eq, sum_range_succ, hbefore, zero_add] at hsplit
  have hdiag : c n * (D n : ℂ) = -(∑' d : ℕ, c (d + (n + 1)) * (D (d + (n + 1)) : ℂ)) :=
    eq_neg_iff_add_eq_zero.mpr hsplit
  let ρ := ((n : ℝ) + 1) * r ^ n
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hterm (d : ℕ) : ‖c (d + (n + 1)) * (D (d + (n + 1)) : ℂ)‖ ≤
      M * r ^ (n * n) * (δ / 4) * ((1 : ℝ) / 2) ^ d := by
    let k := n + (d + 1)
    have hk : d + (n + 1) = k := by dsimp [k]; omega
    rw [hk, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD k)]
    calc
      _ ≤ (M * r ^ (k * k)) * (k.choose n : ℝ) :=
        mul_le_mul (hc k (by dsimp [k]; omega)) (hDchoose k) (hD k) (by positivity)
      _ = M * (r ^ (k * k) * (k.choose n : ℝ)) := mul_assoc _ _ _
      _ ≤ M * (r ^ (n * n) * ρ ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left (gaussian_choose_bound hr.le hr'.le n (d + 1)) hM
      _ = (M * r ^ (n * n)) * (ρ * ρ ^ d) := by simp only [pow_succ', mul_assoc]
      _ ≤ (M * r ^ (n * n)) * ((δ / 4) * ((1 : ℝ) / 2) ^ d) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsmall (pow_le_pow_left₀ hρ hhalf _) (pow_nonneg hρ _) (by positivity))
          (by positivity)
      _ = _ := by simp only [mul_assoc]
  have hgeom : HasSum (fun d : ℕ => M * r ^ (n * n) * (δ / 4) * ((1 : ℝ) / 2) ^ d)
      (M * r ^ (n * n) * (δ / 2)) := by
    have h := hasSum_geometric_two.mul_left (M * r ^ (n * n) * (δ / 4))
    rw [show M * r ^ (n * n) * (δ / 4) * 2 = M * r ^ (n * n) * (δ / 2) by ring] at h
    exact h
  apply (mul_le_mul_iff_of_pos_right hδ).mp
  calc
    ‖c n‖ * δ ≤ ‖c n * (D n : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD n)]
      exact mul_le_mul_of_nonneg_left hDdiag (norm_nonneg _)
    _ ≤ M * r ^ (n * n) * (δ / 2) := by
      rw [hdiag, norm_neg]
      exact tsum_of_norm_bounded hgeom hterm
    _ = _ := by ring

/-- In the Gaussian-weighted supremum norm, sufficiently late rows bound the
tail supremum by half of itself. -/
private theorem eventually_zero_of_triangular {c : ℕ → ℂ} {D : ℕ → ℕ → ℝ}
    {N₀ : ℕ} {r C δ : ℝ} (hr : 0 < r) (hr' : r < 1) (hδ : 0 < δ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ C * r ^ (n * n)) (hD : ∀ n k, 0 ≤ D n k)
    (hDdiag : ∀ n ≥ N₀, δ ≤ D n n) (hDchoose : ∀ n k, D n k ≤ (k.choose n : ℝ))
    (hrow : ∀ n, HasSum (fun k => c k * (D n k : ℂ)) 0) :
    ∃ N : ℕ, ∀ n ≥ N, c n = 0 := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) atTop (𝓝 0) := by
    simpa [add_mul] using (tendsto_self_mul_const_pow_of_lt_one hr.le hr').add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr')
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity))).and
      (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  let N := max N₀ N₁
  let S := (fun n : ℕ => ‖c n‖ / r ^ (n * n)) '' Set.Ici N
  let M := sSup S
  have hmem {n : ℕ} (hn : N ≤ n) : ‖c n‖ / r ^ (n * n) ∈ S := ⟨n, hn, rfl⟩
  have hS : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro x ⟨n, _, rfl⟩
    exact (div_le_iff₀ (pow_pos hr _)).2 (hc n)
  have hM : 0 ≤ M :=
    (div_nonneg (norm_nonneg _) (pow_nonneg hr.le _)).trans (le_csSup hS (hmem (n := N) le_rfl))
  have hcM {n : ℕ} (hn : N ≤ n) : ‖c n‖ ≤ M * r ^ (n * n) :=
    (div_le_iff₀ (pow_pos hr _)).1 (le_csSup hS (hmem hn))
  have hMhalf : M ≤ M / 2 := by
    apply csSup_le ⟨_, hmem (n := N) le_rfl⟩
    rintro x ⟨n, hn, rfl⟩
    change N ≤ n at hn
    obtain ⟨hsmall, hhalf⟩ := hN₁ n ((le_max_right N₀ N₁).trans hn)
    apply (div_le_iff₀ (pow_pos hr _)).2
    exact triangular_row_bound hr hr' hM hδ hsmall.le hhalf.le
      (fun k hk => hcM (hn.trans hk.le)) (hD n) (hDdiag n ((le_max_left N₀ N₁).trans hn))
      (hDchoose n) (hrow n)
  have hMzero : M = 0 := by linarith
  refine ⟨N, fun n hn => norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))⟩
  simpa [hMzero] using hcM hn

private theorem polynomial_of_eventually_zero {c : ℕ → ℂ} (a : ℕ → ℝ) {N : ℕ}
    (hc : ∀ n ≥ N, c n = 0) : ∃ p : Polynomial ℂ, ∀ z, expansion c a z = p.eval z := by
  refine ⟨∑ k ∈ range N, Polynomial.C (c k) *
    ∏ j ∈ range k, (Polynomial.X + Polynomial.C (a j : ℂ)) *
      Polynomial.C ((1 + (a j : ℂ))⁻¹), ?_⟩
  intro z
  rw [expansion, tsum_eq_sum (s := range N) (fun k hk => ?_)]
  · simp [Polynomial.eval_finsetSum, Polynomial.eval_prod, div_eq_mul_inv]
  · rw [hc k (Nat.le_of_not_gt (fun h => hk (mem_range.mpr h))), zero_mul]

end OMA.Mo480882

open Finset Filter OMA.Mo480882
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_480882.main := by
  intro q C hq c hc a b ha hb _haMono hbMono _haLimit _hbLimit hba heq
  by_cases hab : ∀ k, a k = b k
  · exact Or.inr hab
  left
  obtain ⟨j, hj⟩ := not_forall.mp hab
  let r : ℝ := q ^ (1 / 3 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hq.1 _
  have hr' : r < 1 := Real.rpow_lt_one hq.1.le hq.2 (by norm_num)
  have hc' (n : ℕ) : ‖c n‖ ≤ C * r ^ (n * n) := by
    have he : q ^ ((n : ℝ) ^ 2 / 3) = r ^ (n * n) := by
      calc
        _ = q ^ ((1 / 3 : ℝ) * ((n * n : ℕ) : ℝ)) := by
          congr 1
          push_cast
          ring
        _ = _ := by rw [Real.rpow_mul hq.1.le, Real.rpow_natCast]
    exact he ▸ hc n
  have hs := summable_gaussian hr hr' hc'
  let u := nodeWeight a
  let v := nodeWeight b
  have hu (k : ℕ) : 0 ≤ u k := (nodeWeight_pos ha k).le
  have hv (k : ℕ) : 0 < v k := nodeWeight_pos hb k
  have haPos (k : ℕ) : 0 < 1 + a k := by linarith [ha k]
  have hbPos (k : ℕ) : 0 < 1 + b k := by linarith [hb k]
  have huv (k : ℕ) : u k ≤ v k :=
    (inv_le_inv₀ (haPos k) (hbPos k)).2 (add_le_add_right (hba k) 1)
  have hvMono : Antitone v := fun i k hik =>
    (inv_le_inv₀ (hbPos k) (hbPos i)).2 (add_le_add_right (hbMono hik) 1)
  have huvStrict : u j < v j :=
    (inv_lt_inv₀ (haPos j) (hbPos j)).2
      (add_lt_add_right ((hba j).lt_of_ne (fun h => hj h.symm)) 1)
  let δ := 1 - u j / v j
  have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀ (hv j)).2 (by simpa using huvStrict))
  let P (n : ℕ) : ℝ := ∏ i ∈ range n, v i
  let D (n k : ℕ) : ℝ := (elementary v k n - elementary u k n) / P n
  have hP (n : ℕ) : 0 < P n := prod_pos fun i _ => hv i
  have hD (n k : ℕ) : 0 ≤ D n k :=
    div_nonneg (sub_nonneg.mpr (elementary_le hu huv k n)) (hP n).le
  have hDdiag (n : ℕ) (hn : j + 1 ≤ n) : δ ≤ D n n :=
    (le_div_iff₀ (hP n)).2 (diagonal_gap hu hv huv (by omega))
  have hDchoose (n k : ℕ) : D n k ≤ (k.choose n : ℝ) :=
    (div_le_iff₀ (hP n)).2 ((sub_le_self _ (elementary_nonneg hu k n)).trans
      (elementary_le_choose (fun i => (hv i).le) hvMono k n))
  have hTaylor : taylorCoeff c u = taylorCoeff c v :=
    (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ)
      ((expansion_hasFPowerSeries hs ha).eq_formalMultilinearSeries_of_eventually
        (expansion_hasFPowerSeries hs hb) (Eventually.of_forall heq))
  have hrow (n : ℕ) : HasSum (fun k => c k * (D n k : ℂ)) 0 := by
    have hsu : HasSum (fun k => c k * (elementary (R := ℝ) u k n : ℂ)) (taylorCoeff c u n) :=
      ((summable_elements hs hu (nodeWeight_le_one ha)).of_norm.prod_symm.prod_factor n).hasSum
    have hsv : HasSum (fun k => c k * (elementary (R := ℝ) v k n : ℂ)) (taylorCoeff c v n) :=
      ((summable_elements hs (fun i => (hv i).le)
        (nodeWeight_le_one hb)).of_norm.prod_symm.prod_factor n).hasSum
    have hsub := hsv.sub hsu
    rw [← congrFun hTaylor n, sub_self] at hsub
    have hterm (k : ℕ) : c k * (D n k : ℂ) =
        (c k * (elementary (R := ℝ) v k n : ℂ) -
          c k * (elementary (R := ℝ) u k n : ℂ)) / (P n : ℂ) := by
      dsimp [D]
      rw [Complex.ofReal_div, Complex.ofReal_sub, ← mul_div_assoc, mul_sub]
    simp only [hterm]
    have h := hsub.div_const (P n : ℂ)
    rw [zero_div] at h
    exact h
  obtain ⟨N, hN⟩ := eventually_zero_of_triangular hr hr' hδ hc' hD hDdiag hDchoose hrow
  exact polynomial_of_eventually_zero a hN
