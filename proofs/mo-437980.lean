import OMAStatements.S_mo_437980
namespace BilRack
private lemma fin2_ne : (1 : Fin 2) ≠ 0 := by decide
private lemma mem_u {α : Type*} [Fintype α] {x : α} (h : x ∉ Finset.univ) {P : Prop} : P := absurd (Finset.mem_univ x) h
open OMA.S_mo_437980
abbrev HasRigid (n : ℕ) : Prop :=
  ∃ (L : ℝ) (p : Centers n), 2 <= L /\ Packing L p /\ Rigid L p
private lemma iso_rigid {n : ℕ} {L : ℝ} {p : Centers n}
    (hiso : ∃ δ > 0, ∀ q, Packing L q -> dist q p < δ -> q = p) : Rigid L p := by
  intro path h0 hpack; obtain ⟨δ, hδ, hδp⟩ := hiso
  let S : Set unitInterval := {t | path t = p}
  have hcl : IsClosed S := isClosed_eq path.continuous continuous_const
  have hop : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro t ht
    have hcont : ContinuousAt path t := path.continuous.continuousAt
    have hball : Metric.ball p δ ∈ nhds (path t) := by
      rw [show path t = p from ht]; exact Metric.ball_mem_nhds p hδ
    filter_upwards [hcont hball] with s hs
    exact hδp (path s) (hpack s) (Metric.mem_ball.mp hs)
  have huniv : S = Set.univ := (isClopen_iff.mp ⟨hcl, hop⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩)
  intro t; have : t ∈ S := huniv ▸ Set.mem_univ t; exact this
structure SFOC {n : ℕ} (L : ℝ) (p : Centers n) where
  wL : Fin n -> ℝ
  wR : Fin n -> ℝ
  wB : Fin n -> ℝ
  wT : Fin n -> ℝ
  wP : Fin n -> Fin n -> ℝ
  wL_nn : ∀ i, 0 <= wL i
  wR_nn : ∀ i, 0 <= wR i
  wB_nn : ∀ i, 0 <= wB i
  wT_nn : ∀ i, 0 <= wT i
  wP_nn : ∀ i j, 0 <= wP i j
  wPs : ∀ i j, wP i j = wP j i
  wPd : ∀ i, wP i i = 0
  actL : ∀ i, 0 < wL i -> p i 0 = 1
  actR : ∀ i, 0 < wR i -> p i 0 = L - 1
  actB : ∀ i, 0 < wB i -> p i 1 = 1
  actT : ∀ i, 0 < wT i -> p i 1 = L - 1
  actP : ∀ i j, 0 < wP i j -> (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 = 4
  eqX : ∀ i, wL i - wR i + ∑ j, wP i j * (p i 0 - p j 0) = 0
  eqY : ∀ i, wB i - wT i + ∑ j, wP i j * (p i 1 - p j 1) = 0
  ker : ∀ v : Centers n,
    (∀ i, 0 < wL i -> v i 0 = 0) -> (∀ i, 0 < wR i -> v i 0 = 0) ->
    (∀ i, 0 < wB i -> v i 1 = 0) -> (∀ i, 0 < wT i -> v i 1 = 0) ->
    (∀ i j, 0 < wP i j -> (p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1) = 0) ->
    v = 0
private lemma abs_le_add_two {x B : ℝ} (hB : 0 <= B) (h : 0 <= x + B) : |x| <= x + 2 * B := by
  rcases le_total 0 x with hx | hx <;> [rw [abs_of_nonneg hx]; rw [abs_of_nonpos hx]] <;> linarith
theorem sfo_rigid {n : ℕ} {L : ℝ} {p : Centers n} (hpack : Packing L p) (c : SFOC L p) : Rigid L p := by
  let Φ : Centers n -> ℝ := fun v =>
    2 * ∑ i, (c.wL i * |v i 0| + c.wR i * |v i 0| + c.wB i * |v i 1| + c.wT i * |v i 1|) +
    ∑ i, ∑ j, c.wP i j * |(p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)|
  have hΦc : Continuous Φ := by unfold Φ; fun_prop
  have hΦh : ∀ (a : ℝ) (v : Centers n), 0 <= a -> Φ (a • v) = a * Φ v := by
    intro a v ha; dsimp [Φ]; rw [mul_add, ← mul_assoc, mul_comm a 2, mul_assoc]; congr 1
    . rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; simp only [abs_mul, abs_of_nonneg ha]; ring
    . rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      have hf : (p i 0 - p j 0) * (a * v i 0 - a * v j 0) + (p i 1 - p j 1) * (a * v i 1 - a * v j 1) =
          a * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)) := by ring
      change c.wP i j * |(p i 0 - p j 0) * (a * v i 0 - a * v j 0) + (p i 1 - p j 1) * (a * v i 1 - a * v j 1)| = _
      rw [hf, abs_mul, abs_of_nonneg ha]; ring
  have hΦp : ∀ v : Centers n, v ≠ 0 -> 0 < Φ v := by
    intro v hv
    have hnn1 : 0 <= ∑ i, (c.wL i * |v i 0| + c.wR i * |v i 0| + c.wB i * |v i 1| + c.wT i * |v i 1|) :=
      Finset.sum_nonneg fun i _ => by have := c.wL_nn i; have := c.wR_nn i; have := c.wB_nn i; have := c.wT_nn i; positivity
    have hnn2 : 0 <= ∑ i, ∑ j, c.wP i j * |(p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (c.wP_nn i j) (abs_nonneg _)
    rcases lt_or_eq_of_le (show 0 <= Φ v by dsimp [Φ]; linarith) with hlt | heq
    . exact hlt
    . exfalso
      have hs1 : ∑ i, (c.wL i * |v i 0| + c.wR i * |v i 0| + c.wB i * |v i 1| + c.wT i * |v i 1|) = 0 := by dsimp [Φ] at heq; linarith
      have hs2 : ∑ i, ∑ j, c.wP i j * |(p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)| = 0 := by dsimp [Φ] at heq; linarith
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by
        have := c.wL_nn i; have := c.wR_nn i; have := c.wB_nn i; have := c.wT_nn i; positivity)).mp hs1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (c.wP_nn i j) (abs_nonneg _))).mp hs2
      apply hv; apply c.ker v
      . intro i hw; have := h1 i (Finset.mem_univ i); have := c.wL_nn i; have := c.wR_nn i; have := c.wB_nn i; have := c.wT_nn i
        have h0 : c.wL i * |v i 0| = 0 := by nlinarith [abs_nonneg (v i 0), abs_nonneg (v i 1)]
        exact abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hw.ne')
      . intro i hw; have := h1 i (Finset.mem_univ i); have := c.wL_nn i; have := c.wR_nn i; have := c.wB_nn i; have := c.wT_nn i
        have h0 : c.wR i * |v i 0| = 0 := by nlinarith [abs_nonneg (v i 0), abs_nonneg (v i 1)]
        exact abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hw.ne')
      . intro i hw; have := h1 i (Finset.mem_univ i); have := c.wL_nn i; have := c.wR_nn i; have := c.wB_nn i; have := c.wT_nn i
        have h0 : c.wB i * |v i 1| = 0 := by nlinarith [abs_nonneg (v i 0), abs_nonneg (v i 1)]
        exact abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hw.ne')
      . intro i hw; have := h1 i (Finset.mem_univ i); have := c.wL_nn i; have := c.wR_nn i; have := c.wB_nn i; have := c.wT_nn i
        have h0 : c.wT i * |v i 1| = 0 := by nlinarith [abs_nonneg (v i 0), abs_nonneg (v i 1)]
        exact abs_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hw.ne')
      . intro i j hw
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (c.wP_nn i k) (abs_nonneg _))).mp (h2 i (Finset.mem_univ i)) j (Finset.mem_univ j)
        exact abs_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hw.ne')
  by_cases hn0 : n = 0
  . subst hn0; exact iso_rigid ⟨1, one_pos, fun q _ _ => by ext i; exact Fin.elim0 i⟩
  have hS_ne : (Metric.sphere (0 : Centers n) 1).Nonempty := by
    let e : Centers n := fun _ _ => 1
    have hne : e ≠ 0 := by
      intro h; have := congr_fun (congr_fun h ⟨0, Nat.pos_of_ne_zero hn0⟩) 0; simp [e] at this
    exact ⟨(‖e‖⁻¹) • e, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
  obtain ⟨v0, hv0s, hv0m⟩ := (isCompact_sphere (0 : Centers n) 1).exists_isMinOn hS_ne hΦc.continuousOn
  have hm_pos : 0 < Φ v0 := hΦp v0 (by intro h; simp [h] at hv0s)
  let M : ℝ := 8 * ∑ i, ∑ j, c.wP i j + 1
  have hM_pos : 0 < M := by
    have : 0 <= ∑ i, ∑ j, c.wP i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => c.wP_nn i j
    linarith
  apply iso_rigid; refine ⟨Φ v0 / M, div_pos hm_pos hM_pos, fun q hq hdist => ?_⟩
  by_contra hne
  let v : Centers n := q - p
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_lt : ‖v‖ < Φ v0 / M := by simpa [v, dist_eq_norm] using hdist
  have hΦ_lb : Φ v0 * ‖v‖ <= Φ v := by
    have hu : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : Centers n) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have h1 : Φ v0 <= Φ (‖v‖⁻¹ • v) := hv0m hu
    rw [hΦh ‖v‖⁻¹ v (inv_nonneg.mpr hv_pos.le)] at h1
    have := mul_le_mul_of_nonneg_right h1 hv_pos.le
    rw [mul_right_comm, inv_mul_cancel₀ hv_pos.ne', one_mul] at this
    exact this
  have hcoord : ∀ i k, |v i k| <= ‖v‖ := fun i k =>
    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v i) k) (norm_le_pi_norm v i)
  have hlin0 : 2 * ∑ i, (c.wL i * v i 0 - c.wR i * v i 0 + c.wB i * v i 1 - c.wT i * v i 1) +
      ∑ i, ∑ j, c.wP i j * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)) = 0 := by
    have hsym : ∑ i, ∑ j, c.wP i j * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)) =
        2 * ∑ i, (v i 0 * (∑ j, c.wP i j * (p i 0 - p j 0)) + v i 1 * (∑ j, c.wP i j * (p i 1 - p j 1))) := by
      have h1 : ∀ f : Fin n -> Fin n -> ℝ, (∀ i j, f i j = -f j i) ->
          ∑ i, ∑ j, f i j * (v i 0 - v j 0) = 2 * ∑ i, v i 0 * ∑ j, f i j := by
        intro f hf
        have hsplit : ∑ i, ∑ j, f i j * (v i 0 - v j 0) =
            (∑ i, ∑ j, f i j * v i 0) - (∑ i, ∑ j, f i j * v j 0) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hsplit, Finset.sum_comm (f := fun i j => f i j * v j 0)]
        have hneg : ∑ j, ∑ i, f i j * v j 0 = -(∑ i, ∑ j, f i j * v i 0) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
          rw [hf j i]; ring
        rw [hneg, sub_neg_eq_add, ← two_mul]; congr 1
        apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have h2 : ∀ f : Fin n -> Fin n -> ℝ, (∀ i j, f i j = -f j i) ->
          ∑ i, ∑ j, f i j * (v i 1 - v j 1) = 2 * ∑ i, v i 1 * ∑ j, f i j := by
        intro f hf
        have hsplit : ∑ i, ∑ j, f i j * (v i 1 - v j 1) =
            (∑ i, ∑ j, f i j * v i 1) - (∑ i, ∑ j, f i j * v j 1) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hsplit, Finset.sum_comm (f := fun i j => f i j * v j 1)]
        have hneg : ∑ j, ∑ i, f i j * v j 1 = -(∑ i, ∑ j, f i j * v i 1) := by
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
          rw [hf j i]; ring
        rw [hneg, sub_neg_eq_add, ← two_mul]; congr 1
        apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have ha : ∑ i, ∑ j, c.wP i j * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)) =
          (∑ i, ∑ j, (c.wP i j * (p i 0 - p j 0)) * (v i 0 - v j 0)) +
          (∑ i, ∑ j, (c.wP i j * (p i 1 - p j 1)) * (v i 1 - v j 1)) := by
        simp_rw [mul_add, ← mul_assoc, Finset.sum_add_distrib]
      rw [ha, h1 _ (fun i j => by rw [c.wPs i j]; ring), h2 _ (fun i j => by rw [c.wPs i j]; ring),
          ← mul_add, ← Finset.sum_add_distrib]
    rw [hsym, ← mul_add, ← Finset.sum_add_distrib]
    have hz : ∀ i, c.wL i * v i 0 - c.wR i * v i 0 + c.wB i * v i 1 - c.wT i * v i 1 +
        (v i 0 * (∑ j, c.wP i j * (p i 0 - p j 0)) + v i 1 * (∑ j, c.wP i j * (p i 1 - p j 1))) = 0 := by
      intro i; have hx := c.eqX i; have hy := c.eqY i
      linear_combination v i 0 * hx + v i 1 * hy
    simp [hz]
  have hwall_eq : ∑ i, (c.wL i * |v i 0| + c.wR i * |v i 0| + c.wB i * |v i 1| + c.wT i * |v i 1|) =
      ∑ i, (c.wL i * v i 0 - c.wR i * v i 0 + c.wB i * v i 1 - c.wT i * v i 1) := by
    apply Finset.sum_congr rfl; intro i _
    have hL : c.wL i * |v i 0| = c.wL i * v i 0 := by
      rcases eq_or_lt_of_le (c.wL_nn i) with h0 | hpos
      . simp [← h0]
      . rw [abs_of_nonneg (show 0 <= v i 0 by dsimp [v]; rw [c.actL i hpos]; linarith [(hq.1 i 0).1])]
    have hR : c.wR i * |v i 0| = -(c.wR i * v i 0) := by
      rcases eq_or_lt_of_le (c.wR_nn i) with h0 | hpos
      . simp [← h0]
      . rw [abs_of_nonpos (show v i 0 <= 0 by dsimp [v]; rw [c.actR i hpos]; linarith [(hq.1 i 0).2])]; ring
    have hB : c.wB i * |v i 1| = c.wB i * v i 1 := by
      rcases eq_or_lt_of_le (c.wB_nn i) with h0 | hpos
      . simp [← h0]
      . rw [abs_of_nonneg (show 0 <= v i 1 by dsimp [v]; rw [c.actB i hpos]; linarith [(hq.1 i 1).1])]
    have hT : c.wT i * |v i 1| = -(c.wT i * v i 1) := by
      rcases eq_or_lt_of_le (c.wT_nn i) with h0 | hpos
      . simp [← h0]
      . rw [abs_of_nonpos (show v i 1 <= 0 by dsimp [v]; rw [c.actT i hpos]; linarith [(hq.1 i 1).2])]; ring
    linarith
  have hpair_ub : ∑ i, ∑ j, c.wP i j * |(p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)| <=
      (∑ i, ∑ j, c.wP i j * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1))) +
      8 * (∑ i, ∑ j, c.wP i j) * ‖v‖ ^ 2 := by
    have hterm : ∀ i j, c.wP i j * |(p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)| <=
        c.wP i j * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)) + 8 * c.wP i j * ‖v‖ ^ 2 := by
      intro i j
      rcases eq_or_lt_of_le (c.wP_nn i j) with h0 | hpos
      . simp [← h0]
      . have hij : i ≠ j := by intro heq; subst heq; linarith [c.wPd i]
        have hact := c.actP i j hpos
        have hq4 : 4 <= (q i 0 - q j 0) ^ 2 + (q i 1 - q j 1) ^ 2 := by
          have := hq.2 i j hij; rwa [Fin.sum_univ_two] at this
        have hqi0 : q i 0 - q j 0 = (p i 0 - p j 0) + (v i 0 - v j 0) := by dsimp [v]; ring
        have hqi1 : q i 1 - q j 1 = (p i 1 - p j 1) + (v i 1 - v j 1) := by dsimp [v]; ring
        have hineq : 0 <= 2 * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)) +
            ((v i 0 - v j 0) ^ 2 + (v i 1 - v j 1) ^ 2) := by
          rw [hqi0, hqi1] at hq4; nlinarith only [hact, hq4]
        have hdv : (v i 0 - v j 0) ^ 2 + (v i 1 - v j 1) ^ 2 <= 8 * ‖v‖ ^ 2 := by
          have h00 := hcoord i 0; have h01 := hcoord j 0; have h10 := hcoord i 1; have h11 := hcoord j 1
          have ha0 : |v i 0 - v j 0| <= 2 * ‖v‖ := by
            calc |v i 0 - v j 0| <= |v i 0| + |v j 0| := abs_sub _ _
              _ <= 2 * ‖v‖ := by linarith
          have ha1 : |v i 1 - v j 1| <= 2 * ‖v‖ := by
            calc |v i 1 - v j 1| <= |v i 1| + |v j 1| := abs_sub _ _
              _ <= 2 * ‖v‖ := by linarith
          have hs0 : (v i 0 - v j 0) ^ 2 <= (2 * ‖v‖) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (v i 0 - v j 0)]) ha0
          have hs1 : (v i 1 - v j 1) ^ 2 <= (2 * ‖v‖) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (v i 1 - v j 1)]) ha1
          nlinarith only [hs0, hs1]
        have habs := abs_le_add_two (x := (p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)) (B := 4 * ‖v‖ ^ 2) (by positivity) (by linarith)
        have hmul := mul_le_mul_of_nonneg_left habs hpos.le
        linarith
    calc ∑ i, ∑ j, c.wP i j * |(p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)|
        <= ∑ i, ∑ j, (c.wP i j * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1)) + 8 * c.wP i j * ‖v‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (∑ i, ∑ j, c.wP i j * ((p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1))) +
          8 * (∑ i, ∑ j, c.wP i j) * ‖v‖ ^ 2 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hΦ_ub : Φ v <= 8 * (∑ i, ∑ j, c.wP i j) * ‖v‖ ^ 2 := by
    dsimp [Φ]; linarith [hwall_eq, hpair_ub, hlin0]
  have hbad : Φ v0 * ‖v‖ < M * ‖v‖ ^ 2 := by
    have : 8 * (∑ i, ∑ j, c.wP i j) * ‖v‖ ^ 2 < M * ‖v‖ ^ 2 := by
      dsimp [M]; nlinarith [sq_pos_of_pos hv_pos]
    linarith
  have hbad2 : Φ v0 < M * ‖v‖ := by nlinarith only [hbad, hv_pos]
  have hlt2 : M * ‖v‖ < Φ v0 := by rwa [lt_div_iff₀' hM_pos] at hv_lt
  linarith
structure SFOCOn {V : Type*} [Fintype V] [DecidableEq V] (L : ℝ) (p : V -> Fin 2 -> ℝ) where
  wL : V -> ℝ
  wR : V -> ℝ
  wB : V -> ℝ
  wT : V -> ℝ
  wP : V -> V -> ℝ
  wL_nn : ∀ i, 0 <= wL i
  wR_nn : ∀ i, 0 <= wR i
  wB_nn : ∀ i, 0 <= wB i
  wT_nn : ∀ i, 0 <= wT i
  wP_nn : ∀ i j, 0 <= wP i j
  wPs : ∀ i j, wP i j = wP j i
  wPd : ∀ i, wP i i = 0
  actL : ∀ i, 0 < wL i -> p i 0 = 1
  actR : ∀ i, 0 < wR i -> p i 0 = L - 1
  actB : ∀ i, 0 < wB i -> p i 1 = 1
  actT : ∀ i, 0 < wT i -> p i 1 = L - 1
  actP : ∀ i j, 0 < wP i j -> (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2 = 4
  eqX : ∀ i, wL i - wR i + ∑ j, wP i j * (p i 0 - p j 0) = 0
  eqY : ∀ i, wB i - wT i + ∑ j, wP i j * (p i 1 - p j 1) = 0
  ker : ∀ v : V -> Fin 2 -> ℝ,
    (∀ i, 0 < wL i -> v i 0 = 0) -> (∀ i, 0 < wR i -> v i 0 = 0) ->
    (∀ i, 0 < wB i -> v i 1 = 0) -> (∀ i, 0 < wT i -> v i 1 = 0) ->
    (∀ i j, 0 < wP i j -> (p i 0 - p j 0) * (v i 0 - v j 0) + (p i 1 - p j 1) * (v i 1 - v j 1) = 0) ->
    ∀ i k, v i k = 0
lemma rigid_of_sfocOn {V : Type*} [Fintype V] [DecidableEq V] {L : ℝ} {p : V -> Fin 2 -> ℝ}
    (hL : 2 <= L)
    (hpack : (∀ i k, p i k ∈ Set.Icc 1 (L - 1)) /\
      ∀ i j, i ≠ j -> 4 <= (p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2)
    (c : SFOCOn L p) : HasRigid (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let q : Centers (Fintype.card V) := fun i => p (e.symm i)
  have hqp : Packing L q :=
    ⟨fun i k => hpack.1 (e.symm i) k, fun i j hij => by
      rw [Fin.sum_univ_two]; exact hpack.2 _ _ (fun h => hij (e.symm.injective h))⟩
  refine ⟨L, q, hL, hqp, sfo_rigid hqp {
    wL := fun i => c.wL (e.symm i), wR := fun i => c.wR (e.symm i)
    wB := fun i => c.wB (e.symm i), wT := fun i => c.wT (e.symm i)
    wP := fun i j => c.wP (e.symm i) (e.symm j)
    wL_nn := fun i => c.wL_nn _, wR_nn := fun i => c.wR_nn _
    wB_nn := fun i => c.wB_nn _, wT_nn := fun i => c.wT_nn _
    wP_nn := fun i j => c.wP_nn _ _, wPs := fun i j => c.wPs _ _, wPd := fun i => c.wPd _
    actL := fun i h => c.actL _ h, actR := fun i h => c.actR _ h
    actB := fun i h => c.actB _ h, actT := fun i h => c.actT _ h
    actP := fun i j h => c.actP _ _ h
    eqX := fun i => by
      have h := c.eqX (e.symm i)
      rwa [← Equiv.sum_comp e.symm (fun j => c.wP (e.symm i) j * (p (e.symm i) 0 - p j 0))] at h
    eqY := fun i => by
      have h := c.eqY (e.symm i)
      rwa [← Equiv.sum_comp e.symm (fun j => c.wP (e.symm i) j * (p (e.symm i) 1 - p j 1))] at h
    ker := fun v hL hR hB hT hP => by
      have hv := c.ker (fun x => v (e x))
        (fun x hx => by simpa using hL (e x) (by simpa using hx))
        (fun x hx => by simpa using hR (e x) (by simpa using hx))
        (fun x hx => by simpa using hB (e x) (by simpa using hx))
        (fun x hx => by simpa using hT (e x) (by simpa using hx))
        (fun x y hxy => by simpa [q] using hP (e x) (e y) (by simpa using hxy))
      ext i k; simpa using hv (e.symm i) k
  }⟩
lemma rigid_of_card_eq {m n : ℕ} (h : m = n) (H : HasRigid m) : HasRigid n := h ▸ H
lemma eqY_of_equiv {V V' : Type*} [Fintype V] [Fintype V'] {p : V -> Fin 2 -> ℝ} {p' : V' -> Fin 2 -> ℝ}
    {wB wT : V -> ℝ} {wL' wR' : V' -> ℝ} {wP : V -> V -> ℝ} {wP' : V' -> V' -> ℝ}
    (σ : V ≃ V') (hp : ∀ u, p' (σ u) 0 = p u 1)
    (hL : ∀ u, wL' (σ u) = wB u) (hR : ∀ u, wR' (σ u) = wT u)
    (hP : ∀ u v, wP' (σ u) (σ v) = wP u v)
    (heqX : ∀ u, wL' u - wR' u + ∑ v, wP' u v * (p' u 0 - p' v 0) = 0)
    (u : V) : wB u - wT u + ∑ v, wP u v * (p u 1 - p v 1) = 0 := by
  have h := heqX (σ u)
  rw [← Equiv.sum_comp σ (fun v => wP' (σ u) v * (p' (σ u) 0 - p' v 0))] at h
  simpa only [hL, hR, hP, hp] using h
private lemma odd_int_sq_ge_one (i k : ℕ) : (1 : ℝ) <= (2 * (i : ℝ) - (2 * (k : ℝ) + 1)) ^ 2 := by
  have h1 : (1 : ℤ) <= (2 * (i : ℤ) - (2 * (k : ℤ) + 1)) ^ 2 := by
    have h : 2 * (i : ℤ) - (2 * (k : ℤ) + 1) <= -1 \/ 1 <= 2 * (i : ℤ) - (2 * (k : ℤ) + 1) := by omega
    rcases h with h | h <;> nlinarith
  exact_mod_cast h1
private lemma nat_ne_sq_ge_one {x y : ℕ} (h : x ≠ y) : (1 : ℝ) <= ((x : ℝ) - (y : ℝ)) ^ 2 := by
  have h1 : (1 : ℤ) <= ((x : ℤ) - (y : ℤ)) ^ 2 := by
    have ho : (x : ℤ) - (y : ℤ) <= -1 \/ 1 <= (x : ℤ) - (y : ℤ) := by omega
    rcases ho with ho | ho <;> nlinarith
  exact_mod_cast h1
theorem rigid_sq (k : ℕ) (hk : 1 <= k) : HasRigid (k * k) := by
  have hcard : Fintype.card (Fin k × Fin k) = k * k := by simp
  apply rigid_of_card_eq hcard
  let L : ℝ := 2 * (k : ℝ)
  let pos : Fin k × Fin k -> Fin 2 -> ℝ := fun (i, j) c => if c = 0 then 1 + 2 * (i.1 : ℝ) else 1 + 2 * (j.1 : ℝ)
  let wL : Fin k × Fin k -> ℝ := fun (i, _) => if i.1 = 0 then 2 else 0
  let wR : Fin k × Fin k -> ℝ := fun (i, _) => if i.1 + 1 = k then 2 else 0
  let wB : Fin k × Fin k -> ℝ := fun (_, j) => if j.1 = 0 then 2 else 0
  let wT : Fin k × Fin k -> ℝ := fun (_, j) => if j.1 + 1 = k then 2 else 0
  let wP : Fin k × Fin k -> Fin k × Fin k -> ℝ := fun (i1, j1) (i2, j2) =>
    (if j1 = j2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1) then 1 else 0) +
    (if i1 = i2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1) then 1 else 0)
  have hL : 2 <= L := by dsimp [L]; have : (1 : ℝ) <= k := (by exact_mod_cast hk); linarith
  have hpack : (∀ u c, pos u c ∈ Set.Icc 1 (L - 1)) /\
      ∀ u v, u ≠ v -> 4 <= (pos u 0 - pos v 0) ^ 2 + (pos u 1 - pos v 1) ^ 2 := by
    constructor
    . intro ⟨i, j⟩ c
      have hi1 : (i.1 : ℝ) + 1 <= k := by exact_mod_cast i.2
      have hj1 : (j.1 : ℝ) + 1 <= k := by exact_mod_cast j.2
      have hi0 : (0 : ℝ) <= i.1 := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) <= j.1 := Nat.cast_nonneg _
      fin_cases c <;> simp only [pos, L, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
    . intro ⟨i1, j1⟩ ⟨i2, j2⟩ huv
      simp only [pos, Fin.isValue, ↓reduceIte, fin2_ne]
      have hne : i1.1 ≠ i2.1 \/ j1.1 ≠ j2.1 := by
        by_contra h; push Not at h; exact huv (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      rcases hne with hi | hj
      . nlinarith [nat_ne_sq_ge_one hi, sq_nonneg ((j1.1 : ℝ) - (j2.1 : ℝ))]
      . nlinarith [nat_ne_sq_ge_one hj, sq_nonneg ((i1.1 : ℝ) - (i2.1 : ℝ))]
  have heqX : ∀ u : Fin k × Fin k, wL u - wR u + ∑ v, wP u v * (pos u 0 - pos v 0) = 0 := by
    intro ⟨i, j⟩
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i2 : Fin k, ∑ j2 : Fin k, wP (i, j) (i2, j2) * (pos (i, j) 0 - pos (i2, j2) 0) =
        (if i2.1 + 1 = i.1 then (2 : ℝ) else 0) - (if i.1 + 1 = i2.1 then (2 : ℝ) else 0) := by
      intro i2; rw [Finset.sum_eq_single j]
      . dsimp only [wP, pos]; simp only [Fin.isValue, ↓reduceIte]
        by_cases h1 : i.1 + 1 = i2.1
        . have hr : (i2.1 : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast h1.symm
          rw [if_pos ⟨trivial, Or.inl h1⟩, if_neg (by intro h; have := congrArg Fin.val h.1; omega), if_neg (by omega), if_pos h1, hr]; ring
        . by_cases h2 : i2.1 + 1 = i.1
          . have hr : (i.1 : ℝ) = (i2.1 : ℝ) + 1 := by exact_mod_cast h2.symm
            rw [if_pos ⟨trivial, Or.inr h2⟩, if_neg (by intro h; have := congrArg Fin.val h.1; omega), if_pos h2, if_neg h1, hr]; ring
          . rw [if_neg (by tauto), if_neg h2, if_neg h1]
            by_cases hi : i = i2; subst hi; ring; rw [if_neg (by tauto)]; ring
      . intro j2 _ hj2; simp only [wP, pos, Fin.isValue, ↓reduceIte, show j ≠ j2 from Ne.symm hj2, false_and, ↓reduceIte, zero_add]
        by_cases hi : i = i2; subst hi; ring; simp [hi]
      . intro ha; exact mem_u ha
    simp_rw [hinner, Finset.sum_sub_distrib]
    have hs1 : (∑ i2 : Fin k, if i2.1 + 1 = i.1 then (2 : ℝ) else 0) = if i.1 = 0 then 0 else 2 := by
      by_cases h0 : i.1 = 0
      . rw [if_pos h0]; apply Finset.sum_eq_zero; intro i2 _; rw [if_neg (by omega)]
      . rw [if_neg h0, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        . rw [if_pos (by dsimp; omega)]
        . intro i2 _ hi2; rw [if_neg (fun h => hi2 (Fin.ext (by dsimp; omega)))]
        . intro ha; exact mem_u ha
    have hs2 : (∑ i2 : Fin k, if i.1 + 1 = i2.1 then (2 : ℝ) else 0) = if i.1 + 1 = k then 0 else 2 := by
      by_cases hk1 : i.1 + 1 = k
      . rw [if_pos hk1]; apply Finset.sum_eq_zero; intro i2 _; rw [if_neg (by omega)]
      . rw [if_neg hk1, Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
        . rw [if_pos rfl]
        . intro i2 _ hi2; rw [if_neg (fun h => hi2 (Fin.ext (by dsimp; omega)))]
        . intro ha; exact mem_u ha
    rw [hs1, hs2]; dsimp [wL, wR]; split_ifs <;> ring
  refine rigid_of_sfocOn hL hpack {
    wL := wL, wR := wR, wB := wB, wT := wT, wP := wP
    wL_nn := fun _ => by dsimp [wL]; split_ifs <;> norm_num
    wR_nn := fun _ => by dsimp [wR]; split_ifs <;> norm_num
    wB_nn := fun _ => by dsimp [wB]; split_ifs <;> norm_num
    wT_nn := fun _ => by dsimp [wT]; split_ifs <;> norm_num
    wP_nn := fun _ _ => by dsimp [wP]; split_ifs <;> norm_num
    wPs := fun ⟨i1, j1⟩ ⟨i2, j2⟩ => by
      dsimp [wP]
      have h1 : (j1 = j2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1)) <-> (j2 = j1 /\ (i2.1 + 1 = i1.1 \/ i1.1 + 1 = i2.1)) := by tauto
      have h2 : (i1 = i2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1)) <-> (i2 = i1 /\ (j2.1 + 1 = j1.1 \/ j1.1 + 1 = j2.1)) := by tauto
      simp only [h1, h2]
    wPd := fun _ => by dsimp [wP]; rw [if_neg (by omega), if_neg (by omega)]; ring
    actL := fun ⟨i, j⟩ h => by dsimp [wL] at h; by_cases h0 : i.1 = 0; simp [pos, h0]; rw [if_neg h0] at h; linarith
    actR := fun ⟨i, j⟩ h => by
      dsimp [wR] at h; by_cases h0 : i.1 + 1 = k
      . have hr : (i.1 : ℝ) + 1 = k := by exact_mod_cast h0
        simp only [pos, L, Fin.isValue, ↓reduceIte]; linarith
      . rw [if_neg h0] at h; linarith
    actB := fun ⟨i, j⟩ h => by dsimp [wB] at h; by_cases h0 : j.1 = 0; simp [pos, h0]; rw [if_neg h0] at h; linarith
    actT := fun ⟨i, j⟩ h => by
      dsimp [wT] at h; by_cases h0 : j.1 + 1 = k
      . have hr : (j.1 : ℝ) + 1 = k := by exact_mod_cast h0
        simp only [pos, L, Fin.isValue, fin2_ne, ↓reduceIte]; linarith
      . rw [if_neg h0] at h; linarith
    actP := fun ⟨i1, j1⟩ ⟨i2, j2⟩ h => by
      dsimp [wP] at h; simp only [pos, Fin.isValue, ↓reduceIte, fin2_ne]
      by_cases h1 : j1 = j2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1)
      . rcases h1.2 with ha | ha
        . have hr : (i2.1 : ℝ) = (i1.1 : ℝ) + 1 := (by exact_mod_cast ha.symm); rw [h1.1, hr]; ring
        . have hr : (i1.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast ha.symm); rw [h1.1, hr]; ring
      . by_cases h2 : i1 = i2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1)
        . rcases h2.2 with ha | ha
          . have hr : (j2.1 : ℝ) = (j1.1 : ℝ) + 1 := (by exact_mod_cast ha.symm); rw [h2.1, hr]; ring
          . have hr : (j1.1 : ℝ) = (j2.1 : ℝ) + 1 := (by exact_mod_cast ha.symm); rw [h2.1, hr]; ring
        . rw [if_neg h1, if_neg h2] at h; linarith
    eqX := heqX
    eqY := eqY_of_equiv (Equiv.prodComm (Fin k) (Fin k))
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun ⟨i1, j1⟩ ⟨i2, j2⟩ => by dsimp [wP]; ring) heqX
    ker := fun v hvL _ hvB _ hvP => by
      have hx : ∀ (i : ℕ) (hi : i < k) (j : Fin k), v (⟨i, hi⟩, j) 0 = 0 := by
        intro i; induction i with
        | zero => intro hi j; exact hvL (⟨0, hi⟩, j) (by dsimp [wL]; norm_num)
        | succ i ih =>
          intro hi j
          have hp := hvP (⟨i, by omega⟩, j) (⟨i + 1, hi⟩, j) (by dsimp [wP]; rw [if_pos ⟨rfl, Or.inl rfl⟩]; split_ifs <;> norm_num)
          simp only [pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
          have h0 := ih (by omega) j; push_cast at hp; linarith
      have hy : ∀ (j : ℕ) (hj : j < k) (i : Fin k), v (i, ⟨j, hj⟩) 1 = 0 := by
        intro j; induction j with
        | zero => intro hj i; exact hvB (i, ⟨0, hj⟩) (by dsimp [wB]; norm_num)
        | succ j ih =>
          intro hj i
          have hp := hvP (i, ⟨j, by omega⟩) (i, ⟨j + 1, hj⟩) (by dsimp [wP]; rw [if_neg (by intro h; have := congrArg Fin.val h.1; dsimp at this; omega), if_pos ⟨rfl, Or.inl rfl⟩]; norm_num)
          simp only [pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
          have h0 := ih (by omega) i; push_cast at hp; linarith
      intro ⟨i, j⟩ c; fin_cases c
      . exact hx i.1 i.2 j
      . exact hy j.1 j.2 i
  }
def ValidDel {a : ℕ} (D : Finset (Fin a)) : Prop :=
  ∀ k ∈ D, 1 <= k.1 /\ k.1 + 2 <= a /\ ∀ k' ∈ D, k'.1 ≠ k.1 + 1
private def oddDel (a k : ℕ) (hk : 2 * k + 1 <= a) : Finset (Fin a) :=
  (Finset.univ : Finset (Fin k)).image (fun m => ⟨2 * m.1 + 1, by omega⟩)
private lemma oddDel_card (a k : ℕ) (hk : 2 * k + 1 <= a) : (oddDel a k hk).card = k := by
  unfold oddDel; rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]; simp
private lemma oddDel_valid (a k : ℕ) (hk : 2 * k + 1 <= a) : ValidDel (oddDel a k hk) := by
  intro x hx; simp only [oddDel, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨m, rfl⟩
  refine ⟨by dsimp; omega, by dsimp; omega, fun y hy => ?_⟩
  simp only [oddDel, Finset.mem_image, Finset.mem_univ, true_and] at hy
  rcases hy with ⟨m', rfl⟩; dsimp; omega
private def evenDel (a k : ℕ) (hk : 2 * k + 2 <= a) : Finset (Fin a) :=
  (Finset.univ : Finset (Fin k)).image (fun m => ⟨2 * m.1 + 2, by omega⟩)
private lemma evenDel_card (a k : ℕ) (hk : 2 * k + 2 <= a) : (evenDel a k hk).card = k := by
  unfold evenDel; rw [Finset.card_image_of_injective _ (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]; simp
private lemma evenDel_valid (a k : ℕ) (hk : 2 * k + 2 <= a) : ValidDel (evenDel a k hk) := by
  intro x hx; simp only [evenDel, Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨m, rfl⟩
  refine ⟨by dsimp; omega, by dsimp; omega, fun y hy => ?_⟩
  simp only [evenDel, Finset.mem_image, Finset.mem_univ, true_and] at hy
  rcases hy with ⟨m', rfl⟩; dsimp; omega
private lemma odd_even_disj (a k1 k2 : ℕ) (h1 : 2 * k1 + 1 <= a) (h2 : 2 * k2 + 2 <= a) :
    ∀ x : Fin a, x ∉ oddDel a k1 h1 \/ x ∉ evenDel a k2 h2 := by
  intro x; by_contra hc; push Not at hc
  simp only [oddDel, evenDel, Finset.mem_image, Finset.mem_univ, true_and] at hc
  rcases hc with ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩
  have := congrArg Fin.val (hm1.trans hm2.symm); dsimp at this; omega
private lemma zero_not_mem_evenDel (a k : ℕ) (ha : 2 <= a) (hk : 2 * k + 2 <= a) :
    (⟨0, by omega⟩ : Fin a) ∉ evenDel a k hk := by
  intro h; simp only [evenDel, Finset.mem_image, Finset.mem_univ, true_and] at h
  rcases h with ⟨m, hm⟩; have := congrArg Fin.val hm; dsimp at this; omega
private lemma one_not_mem_evenDel (a k : ℕ) (ha : 2 <= a) (hk : 2 * k + 2 <= a) :
    (⟨1, by omega⟩ : Fin a) ∉ evenDel a k hk := by
  intro h; simp only [evenDel, Finset.mem_image, Finset.mem_univ, true_and] at h
  rcases h with ⟨m, hm⟩; have := congrArg Fin.val hm; dsimp at this; omega
def legL {a : ℕ} (D : Finset (Fin a)) (k : Fin a) : ℝ :=
  if h : k.1 = 0 then 4 else if ⟨k.1 - 1, by omega⟩ ∈ D then 4 else 2
def legR {a : ℕ} (D : Finset (Fin a)) (k : Fin a) : ℝ :=
  if h : k.1 + 1 = a then 4 else if ⟨k.1 + 1, by omega⟩ ∈ D then 4 else 2
lemma legL_pos {a : ℕ} (D : Finset (Fin a)) (k : Fin a) : 0 < legL D k := by unfold legL; split_ifs <;> norm_num
lemma legR_pos {a : ℕ} (D : Finset (Fin a)) (k : Fin a) : 0 < legR D k := by unfold legR; split_ifs <;> norm_num
lemma strip_sum_left {a : ℕ} (D : Finset (Fin a)) (i : Fin (a + 1)) (f : Fin a -> ℝ) :
    ∑ k : {k : Fin a // k ∉ D}, (if k.1.1 = i.1 then f k.1 else 0) =
      if h : i.1 < a then if ⟨i.1, h⟩ ∈ D then 0 else f ⟨i.1, h⟩ else 0 := by
  split_ifs with h hD
  . apply Finset.sum_eq_zero; intro k _; split_ifs with hk
    . exact absurd ((Fin.ext hk : k.1 = ⟨i.1, h⟩) ▸ hD) k.2
    . rfl
  . rw [Finset.sum_eq_single ⟨⟨i.1, h⟩, hD⟩]
    . simp
    . intro k _ hne; split_ifs with hk
      . exfalso; exact hne (Subtype.ext (Fin.ext hk))
      . rfl
    . intro habs; exact mem_u habs
  . apply Finset.sum_eq_zero; intro k _; split_ifs with hk; omega; rfl
lemma strip_sum_right {a : ℕ} (D : Finset (Fin a)) (i : Fin (a + 1)) (f : Fin a -> ℝ) :
    ∑ k : {k : Fin a // k ∉ D}, (if k.1.1 + 1 = i.1 then f k.1 else 0) =
      if h : 0 < i.1 then if ⟨i.1 - 1, by omega⟩ ∈ D then 0 else f ⟨i.1 - 1, by omega⟩ else 0 := by
  split_ifs with h hD
  . apply Finset.sum_eq_zero; intro k _; split_ifs with hk
    . exact absurd ((Fin.ext (by dsimp only; omega) : k.1 = ⟨i.1 - 1, by omega⟩) ▸ hD) k.2
    . rfl
  . rw [Finset.sum_eq_single ⟨⟨i.1 - 1, by omega⟩, hD⟩]
    . simp [show i.1 - 1 + 1 = i.1 by omega]
    . intro k _ hne; split_ifs with hk
      . exfalso; exact hne (Subtype.ext (Fin.ext (by dsimp only; omega)))
      . rfl
    . intro habs; exact mem_u habs
  . apply Finset.sum_eq_zero; intro k _; split_ifs with hk; omega; rfl
lemma strip_sum_adjL {a : ℕ} (D : Finset (Fin a)) (k : {k : Fin a // k ∉ D}) :
    ∑ m : {m : Fin a // m ∉ D}, (if m.1.1 + 1 = k.1.1 then (1 : ℝ) else 0) =
      if h : k.1.1 = 0 then 0 else if ⟨k.1.1 - 1, by omega⟩ ∈ D then 0 else 1 := by
  have := strip_sum_right D ⟨k.1.1, by omega⟩ (fun _ => (1 : ℝ))
  rw [this]; dsimp only
  by_cases h0 : k.1.1 = 0
  . rw [dif_neg (by omega), dif_pos h0]
  . rw [dif_pos (by omega), dif_neg h0]
lemma strip_sum_adjR {a : ℕ} (D : Finset (Fin a)) (k : {k : Fin a // k ∉ D}) :
    ∑ m : {m : Fin a // m ∉ D}, (if k.1.1 + 1 = m.1.1 then (1 : ℝ) else 0) =
      if h : k.1.1 + 1 = a then 0 else if ⟨k.1.1 + 1, by omega⟩ ∈ D then 0 else 1 := by
  have := strip_sum_left D ⟨k.1.1 + 1, by omega⟩ (fun _ => (1 : ℝ))
  have h1 : (∑ m : {m : Fin a // m ∉ D}, if k.1.1 + 1 = m.1.1 then (1 : ℝ) else 0) =
      ∑ m : {m : Fin a // m ∉ D}, if m.1.1 = k.1.1 + 1 then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro m _; by_cases h : m.1.1 = k.1.1 + 1 <;> simp [h, eq_comm]
  rw [h1, this]; dsimp only
  by_cases ha : k.1.1 + 1 = a
  . rw [dif_neg (by omega), dif_pos ha]
  . rw [dif_pos (by omega), dif_neg ha]
lemma strip_col_sum {a : ℕ} (ha : 1 <= a) (D : Finset (Fin a)) (hD : ValidDel D) (i : Fin (a + 1)) :
    (∑ k : {k : Fin a // k ∉ D}, if k.1.1 = i.1 then legL D k.1 else 0) +
    (∑ k : {k : Fin a // k ∉ D}, if k.1.1 + 1 = i.1 then legR D k.1 else 0) = 4 := by
  rw [strip_sum_left, strip_sum_right]
  by_cases hi0 : i.1 = 0
  . rw [dif_pos (by omega), dif_neg (by omega)]
    have h0 : ⟨i.1, by omega⟩ ∉ D := fun h => by have := (hD _ h).1; dsimp only at this; omega
    rw [if_neg h0]; unfold legL; dsimp only; rw [dif_pos hi0]; ring
  . by_cases hia : i.1 = a
    . rw [dif_neg (by omega), dif_pos (by omega)]
      have hm : ⟨i.1 - 1, by omega⟩ ∉ D := fun h => by have := (hD _ h).2.1; dsimp only at this; omega
      rw [if_neg hm]; unfold legR; dsimp only; rw [dif_pos (by omega)]; ring
    . rw [dif_pos (by omega), dif_pos (by omega)]
      by_cases h1 : ⟨i.1, by omega⟩ ∈ D
      . have h2 : ⟨i.1 - 1, by omega⟩ ∉ D := fun h => by have := (hD _ h).2.2 _ h1; dsimp only at this; omega
        rw [if_pos h1, if_neg h2]; unfold legR; dsimp only
        have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin a) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [dif_neg (by omega), if_pos (heq ▸ h1)]; ring
      . by_cases h2 : ⟨i.1 - 1, by omega⟩ ∈ D
        . rw [if_neg h1, if_pos h2]; unfold legL; dsimp only; rw [dif_neg hi0, if_pos h2]; ring
        . rw [if_neg h1, if_neg h2]; unfold legL legR; dsimp only
          have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin a) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [dif_neg hi0, if_neg h2, dif_neg (by omega), if_neg (heq ▸ h1)]; ring
lemma strip_x_bal {a : ℕ} (ha : 1 <= a) (D : Finset (Fin a)) (hD : ValidDel D) (i : Fin (a + 1)) :
    (∑ k : {k : Fin a // k ∉ D}, if k.1.1 + 1 = i.1 then legR D k.1 else 0) -
    (∑ k : {k : Fin a // k ∉ D}, if k.1.1 = i.1 then legL D k.1 else 0) +
    (if h : 0 < i.1 then 4 * Real.sqrt 3 - (if ⟨i.1 - 1, by omega⟩ ∈ D then 0 else 4) else 4 * Real.sqrt 3) -
    (if h : i.1 < a then 4 * Real.sqrt 3 - (if ⟨i.1, by omega⟩ ∈ D then 0 else 4) else 4 * Real.sqrt 3) = 0 := by
  rw [strip_sum_left, strip_sum_right]
  by_cases hi0 : i.1 = 0
  . have h1 : ¬ (0 < i.1) := by omega
    have h2 : i.1 < a := by omega
    have h0 : ⟨i.1, h2⟩ ∉ D := fun h => by have := (hD _ h).1; dsimp only at this; omega
    simp only [dif_neg h1, dif_pos h2, if_neg h0]; unfold legL; dsimp only; rw [dif_pos hi0]; ring
  . by_cases hia : i.1 = a
    . have h1 : 0 < i.1 := by omega
      have h2 : ¬ (i.1 < a) := by omega
      have hm : ⟨i.1 - 1, by omega⟩ ∉ D := fun h => by have := (hD _ h).2.1; dsimp only at this; omega
      simp only [dif_pos h1, dif_neg h2, if_neg hm]; unfold legR; dsimp only; rw [dif_pos (by omega)]; ring
    . have h1 : 0 < i.1 := by omega
      have h2 : i.1 < a := by omega
      simp only [dif_pos h1, dif_pos h2]
      by_cases hd1 : ⟨i.1, h2⟩ ∈ D
      . have hd2 : ⟨i.1 - 1, by omega⟩ ∉ D := fun h => by have := (hD _ h).2.2 _ hd1; dsimp only at this; omega
        simp only [if_pos hd1, if_neg hd2]; unfold legR; dsimp only
        have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin a) = ⟨i.1, h2⟩ := Fin.ext (by dsimp only; omega)
        rw [dif_neg (by omega), if_pos (heq ▸ hd1)]; ring
      . by_cases hd2 : ⟨i.1 - 1, by omega⟩ ∈ D
        . simp only [if_neg hd1, if_pos hd2]; unfold legL; dsimp only; rw [dif_neg hi0, if_pos hd2]; ring
        . simp only [if_neg hd1, if_neg hd2]; unfold legL legR; dsimp only
          have heq : (⟨i.1 - 1 + 1, by omega⟩ : Fin a) = ⟨i.1, h2⟩ := Fin.ext (by dsimp only; omega)
          rw [dif_neg hi0, if_neg hd2, dif_neg (by omega), if_neg (heq ▸ hd1)]; ring
lemma strip_along_bal {a : ℕ} (D : Finset (Fin a)) (k : {k : Fin a // k ∉ D}) :
    legL D k.1 - legR D k.1 +
    2 * (∑ m : {m : Fin a // m ∉ D}, if m.1.1 + 1 = k.1.1 then (1 : ℝ) else 0) -
    2 * (∑ m : {m : Fin a // m ∉ D}, if k.1.1 + 1 = m.1.1 then (1 : ℝ) else 0) = 0 := by
  rw [strip_sum_adjL, strip_sum_adjR]; unfold legL legR
  by_cases h0 : k.1.1 = 0 <;> by_cases ha : k.1.1 + 1 = a
  . simp only [dif_pos h0, dif_pos ha]; ring
  . simp only [dif_pos h0, dif_neg ha]; split_ifs <;> ring
  . simp only [dif_neg h0, dif_pos ha]; split_ifs <;> ring
  . simp only [dif_neg h0, dif_neg ha]; split_ifs <;> ring
abbrev F2V (a : ℕ) (DT DR : Finset (Fin a)) :=
  (Fin (a + 1) × Fin (a + 1)) ⊕ {k : Fin a // k ∉ DT} ⊕ {k : Fin a // k ∉ DR}
private noncomputable def F2pos {a : ℕ} {DT DR : Finset (Fin a)} : F2V a DT DR -> Fin 2 -> ℝ
  | Sum.inl (i, j), k => if k = 0 then 1 + 2 * (i.1 : ℝ) else 1 + 2 * (j.1 : ℝ)
  | Sum.inr (Sum.inl t), k => if k = 0 then 1 + 2 * (t.1.1 : ℝ) + 1 else 1 + 2 * (a : ℝ) + Real.sqrt 3
  | Sum.inr (Sum.inr r), k => if k = 0 then 1 + 2 * (a : ℝ) + Real.sqrt 3 else 1 + 2 * (r.1.1 : ℝ) + 1
private noncomputable def F2wH (a : ℕ) (DT : Finset (Fin a)) (i : Fin a) (j : Fin (a + 1)) : ℝ :=
  2 * Real.sqrt 3 - (if j.1 = a /\ i ∉ DT then 2 else 0)
private noncomputable def F2wV (a : ℕ) (DR : Finset (Fin a)) (i : Fin (a + 1)) (j : Fin a) : ℝ :=
  2 * Real.sqrt 3 - (if i.1 = a /\ j ∉ DR then 2 else 0)
private noncomputable def F2wL {a : ℕ} {DT DR : Finset (Fin a)} : F2V a DT DR -> ℝ
  | Sum.inl (i, _) => if i.1 = 0 then 4 * Real.sqrt 3 else 0
  | _ => 0
private noncomputable def F2wR {a : ℕ} {DT DR : Finset (Fin a)} : F2V a DT DR -> ℝ
  | Sum.inr (Sum.inr r) => (legL DR r.1 + legR DR r.1) * Real.sqrt 3
  | _ => 0
private noncomputable def F2wB {a : ℕ} {DT DR : Finset (Fin a)} : F2V a DT DR -> ℝ
  | Sum.inl (_, j) => if j.1 = 0 then 4 * Real.sqrt 3 else 0
  | _ => 0
private noncomputable def F2wT {a : ℕ} {DT DR : Finset (Fin a)} : F2V a DT DR -> ℝ
  | Sum.inr (Sum.inl t) => (legL DT t.1 + legR DT t.1) * Real.sqrt 3
  | _ => 0
private noncomputable def F2wP {a : ℕ} {DT DR : Finset (Fin a)} : F2V a DT DR -> F2V a DT DR -> ℝ
  | Sum.inl (i1, j1), Sum.inl (i2, j2) =>
      (if h : i1.1 + 1 = i2.1 /\ j1 = j2 then F2wH a DT ⟨i1.1, by omega⟩ j1 else 0) +
      (if h : i2.1 + 1 = i1.1 /\ j1 = j2 then F2wH a DT ⟨i2.1, by omega⟩ j1 else 0) +
      (if h : i1 = i2 /\ j1.1 + 1 = j2.1 then F2wV a DR i1 ⟨j1.1, by omega⟩ else 0) +
      (if h : i1 = i2 /\ j2.1 + 1 = j1.1 then F2wV a DR i1 ⟨j2.1, by omega⟩ else 0)
  | Sum.inl (i, j), Sum.inr (Sum.inl t) =>
      if j.1 = a then (if t.1.1 = i.1 then legL DT t.1 else 0) + (if t.1.1 + 1 = i.1 then legR DT t.1 else 0) else 0
  | Sum.inr (Sum.inl t), Sum.inl (i, j) =>
      if j.1 = a then (if t.1.1 = i.1 then legL DT t.1 else 0) + (if t.1.1 + 1 = i.1 then legR DT t.1 else 0) else 0
  | Sum.inl (i, j), Sum.inr (Sum.inr r) =>
      if i.1 = a then (if r.1.1 = j.1 then legL DR r.1 else 0) + (if r.1.1 + 1 = j.1 then legR DR r.1 else 0) else 0
  | Sum.inr (Sum.inr r), Sum.inl (i, j) =>
      if i.1 = a then (if r.1.1 = j.1 then legL DR r.1 else 0) + (if r.1.1 + 1 = j.1 then legR DR r.1 else 0) else 0
  | Sum.inr (Sum.inl t1), Sum.inr (Sum.inl t2) => if t1.1.1 + 1 = t2.1.1 \/ t2.1.1 + 1 = t1.1.1 then 1 else 0
  | Sum.inr (Sum.inr r1), Sum.inr (Sum.inr r2) => if r1.1.1 + 1 = r2.1.1 \/ r2.1.1 + 1 = r1.1.1 then 1 else 0
  | _, _ => 0
private def F2swap {a : ℕ} (DT DR : Finset (Fin a)) : F2V a DT DR ≃ F2V a DR DT where
  toFun
    | Sum.inl (i, j) => Sum.inl (j, i)
    | Sum.inr (Sum.inl t) => Sum.inr (Sum.inr t)
    | Sum.inr (Sum.inr r) => Sum.inr (Sum.inl r)
  invFun
    | Sum.inl (j, i) => Sum.inl (i, j)
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inr r)
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inl t)
  left_inv u := by rcases u with ⟨i, j⟩ | (t | r) <;> rfl
  right_inv u := by rcases u with ⟨j, i⟩ | (r | t) <;> rfl
private lemma F2_eqX {a : ℕ} (ha : 1 <= a) (DT DR : Finset (Fin a))
    (hDT : ValidDel DT) (hDR : ValidDel DR) (u : F2V a DT DR) :
    F2wL u - F2wR u + ∑ v, F2wP u v * (F2pos u 0 - F2pos v 0) = 0 := by
  rcases u with ⟨i, j⟩ | (t | r)
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hgrid : ∑ i2 : Fin (a + 1), ∑ j2 : Fin (a + 1),
        F2wP (DT := DT) (DR := DR) (Sum.inl (i, j)) (Sum.inl (i2, j2)) *
        (F2pos (DT := DT) (DR := DR) (Sum.inl (i, j)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inl (i2, j2)) 0) =
        (if h : 0 < i.1 then 2 * F2wH a DT ⟨i.1 - 1, by omega⟩ j else 0) -
        (if h : i.1 < a then 2 * F2wH a DT ⟨i.1, by omega⟩ j else 0) := by
      have hinner : ∀ i2 : Fin (a + 1), ∑ j2 : Fin (a + 1),
          F2wP (DT := DT) (DR := DR) (Sum.inl (i, j)) (Sum.inl (i2, j2)) *
          (F2pos (DT := DT) (DR := DR) (Sum.inl (i, j)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inl (i2, j2)) 0) =
          (if h : i2.1 + 1 = i.1 then 2 * F2wH a DT ⟨i2.1, by omega⟩ j else 0) -
          (if h : i.1 + 1 = i2.1 then 2 * F2wH a DT ⟨i.1, by omega⟩ j else 0) := by
        intro i2; rw [Finset.sum_eq_single j]
        . dsimp only [F2wP, F2pos]
          by_cases h1 : i.1 + 1 = i2.1
          . have h1r : (i2.1 : ℝ) = (i.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
            rw [dif_pos ⟨h1, rfl⟩, dif_neg (by omega), dif_neg (by omega),
                dif_neg (by omega), dif_pos h1]; simp only [Fin.isValue, ↓reduceIte, h1r]; ring
          . by_cases h2 : i2.1 + 1 = i.1
            . have h2r : (i.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
              rw [dif_neg (by omega), dif_pos ⟨h2, rfl⟩, dif_neg (by omega),
                  dif_pos h2, dif_neg h1]; simp only [Fin.isValue, ↓reduceIte, h2r]; ring
            . rw [dif_neg (by tauto), dif_neg (by tauto), dif_neg h2, dif_neg h1]
              by_cases hi : i = i2; subst hi; simp only [Fin.isValue, ↓reduceIte]; ring
              rw [dif_neg (by tauto)]; ring
        . intro j2 _ hj2; dsimp only [F2wP, F2pos]
          have hne : j ≠ j2 := Ne.symm hj2
          rw [dif_neg (by tauto), dif_neg (by tauto)]
          by_cases hi : i = i2; subst hi; simp only [Fin.isValue, ↓reduceIte]; ring
          rw [dif_neg (by tauto), dif_neg (by tauto)]; ring
        . intro h; exact mem_u h
      simp_rw [hinner, Finset.sum_sub_distrib]; congr 1
      . split_ifs with h
        . rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
          . rw [dif_pos (by dsimp only; omega)]
          . intro i2 _ hi2; rw [dif_neg (fun h1 => hi2 (Fin.ext (by dsimp only; omega)))]
          . intro ha0; exact mem_u ha0
        . apply Finset.sum_eq_zero; intro i2 _; rw [dif_neg (by omega)]
      . split_ifs with h
        . rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
          . rw [dif_pos rfl]
          . intro i2 _ hi2; rw [dif_neg (fun h1 => hi2 (Fin.ext (by dsimp only; omega)))]
          . intro ha0; exact mem_u ha0
        . apply Finset.sum_eq_zero; intro i2 _; rw [dif_neg (by omega)]
    have htop : ∑ t : {k : Fin a // k ∉ DT},
        F2wP (DT := DT) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inl t)) *
        (F2pos (DT := DT) (DR := DR) (Sum.inl (i, j)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) 0) =
        if j.1 = a then (∑ k : {k : Fin a // k ∉ DT}, if k.1.1 + 1 = i.1 then legR DT k.1 else 0) -
          (∑ k : {k : Fin a // k ∉ DT}, if k.1.1 = i.1 then legL DT k.1 else 0) else 0 := by
      by_cases hja : j.1 = a
      . rw [if_pos hja, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro t _; simp only [F2wP, F2pos, Fin.isValue, ↓reduceIte, hja]
        by_cases h1 : t.1.1 = i.1
        . rw [if_pos h1, if_neg (by omega), h1]; ring
        . by_cases h2 : t.1.1 + 1 = i.1
          . have hi : (i.1 : ℝ) = (t.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
            rw [if_neg h1, if_pos h2, hi]; ring
          . rw [if_neg h1, if_neg h2]; ring
      . rw [if_neg hja]; apply Finset.sum_eq_zero; intro t _; simp [F2wP, hja]
    have hright : ∑ r : {k : Fin a // k ∉ DR},
        F2wP (DT := DT) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inr r)) *
        (F2pos (DT := DT) (DR := DR) (Sum.inl (i, j)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) 0) =
        if i.1 = a then -4 * Real.sqrt 3 else 0 := by
      by_cases hia : i.1 = a
      . rw [if_pos hia]
        have h1 : ∀ r : {k : Fin a // k ∉ DR},
            F2wP (DT := DT) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inr r)) *
            (F2pos (DT := DT) (DR := DR) (Sum.inl (i, j)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) 0) =
            -((if r.1.1 = j.1 then legL DR r.1 else 0) + (if r.1.1 + 1 = j.1 then legR DR r.1 else 0)) * Real.sqrt 3 := by
          intro r; simp only [F2wP, F2pos, Fin.isValue, ↓reduceIte, hia]; ring
        simp_rw [h1, ← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
        rw [strip_col_sum ha DR hDR j]
      . rw [if_neg hia]; apply Finset.sum_eq_zero; intro r _; simp [F2wP, hia]
    rw [hgrid, htop, hright]; dsimp only [F2wL, F2wR, F2wH]
    by_cases hja : j.1 = a
    . have hxb := strip_x_bal ha DT hDT i
      simp only [hja, true_and, ↓reduceIte] at *
      by_cases hi0 : i.1 = 0
      . have h1 : ¬ (0 < i.1) := by omega
        have h2 : i.1 < a := by omega
        have hia : i.1 ≠ a := by omega
        simp only [dif_neg h1, dif_pos h2] at *; rw [if_pos hi0, if_neg hia]; split_ifs at * <;> linarith
      . by_cases hia : i.1 = a
        . have h1 : 0 < i.1 := by omega
          have h2 : ¬ (i.1 < a) := by omega
          simp only [dif_pos h1, dif_neg h2] at *; rw [if_neg hi0, if_pos hia]; split_ifs at * <;> linarith
        . have h1 : 0 < i.1 := by omega
          have h2 : i.1 < a := by omega
          simp only [dif_pos h1, dif_pos h2] at *; rw [if_neg hi0, if_neg hia]; split_ifs at * <;> linarith
    . simp only [hja, false_and, ↓reduceIte]
      by_cases hi0 : i.1 = 0
      . have h1 : ¬ (0 < i.1) := by omega
        have h2 : i.1 < a := by omega
        have hia : i.1 ≠ a := by omega
        simp only [dif_neg h1, dif_pos h2]; rw [if_pos hi0, if_neg hia]; ring
      . by_cases hia : i.1 = a
        . have h1 : 0 < i.1 := by omega
          have h2 : ¬ (i.1 < a) := by omega
          simp only [dif_pos h1, dif_neg h2]; rw [if_neg hi0, if_pos hia]; ring
        . have h1 : 0 < i.1 := by omega
          have h2 : i.1 < a := by omega
          simp only [dif_pos h1, dif_pos h2]; rw [if_neg hi0, if_neg hia]; ring
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hg : ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
        F2wP (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inl (i, j)) *
        (F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inl (i, j)) 0) =
        legL DT t.1 - legR DT t.1 := by
      have hi : ∀ i : Fin (a + 1), ∑ j : Fin (a + 1),
          F2wP (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inl (i, j)) *
          (F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inl (i, j)) 0) =
          (if t.1.1 = i.1 then legL DT t.1 else 0) - (if t.1.1 + 1 = i.1 then legR DT t.1 else 0) := by
        intro i; rw [Finset.sum_eq_single ⟨a, by omega⟩]
        . simp only [F2wP, F2pos, Fin.isValue, ↓reduceIte]
          by_cases h1 : t.1.1 = i.1
          . rw [if_pos h1, if_neg (by omega), h1]; ring
          . by_cases h2 : t.1.1 + 1 = i.1
            . have hi : (i.1 : ℝ) = (t.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
              rw [if_neg h1, if_pos h2, hi]; ring
            . rw [if_neg h1, if_neg h2]; ring
        . intro j _ hj; have : j.1 ≠ a := fun h => hj (Fin.ext h); simp [F2wP, this]
        . intro ha0; exact mem_u ha0
      simp_rw [hi, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨t.1.1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single ⟨t.1.1 + 1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have ht : ∑ t2 : {k : Fin a // k ∉ DT},
        F2wP (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inl t2)) *
        (F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inl t2)) 0) =
        2 * (∑ m : {m : Fin a // m ∉ DT}, if m.1.1 + 1 = t.1.1 then (1 : ℝ) else 0) -
        2 * (∑ m : {m : Fin a // m ∉ DT}, if t.1.1 + 1 = m.1.1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t2 _; simp only [F2wP, F2pos, Fin.isValue, ↓reduceIte]
      by_cases h1 : t2.1.1 + 1 = t.1.1
      . have hx : (t.1.1 : ℝ) = (t2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
        rw [if_pos (Or.inr h1), if_pos h1, if_neg (by omega), hx]; ring
      . by_cases h2 : t.1.1 + 1 = t2.1.1
        . have hx : (t2.1.1 : ℝ) = (t.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
          rw [if_pos (Or.inl h2), if_neg h1, if_pos h2, hx]; ring
        . rw [if_neg (by tauto), if_neg h1, if_neg h2]; ring
    have hr0 : ∑ r : {k : Fin a // k ∉ DR}, F2wP (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inr r)) * (F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) 0) = 0 := by
      apply Finset.sum_eq_zero; intro r _; simp [F2wP]
    rw [hg, ht, hr0]; dsimp [F2wL, F2wR]; linarith [strip_along_bal DT t]
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hg : ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
        F2wP (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) (Sum.inl (i, j)) *
        (F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inl (i, j)) 0) =
        (legL DR r.1 + legR DR r.1) * Real.sqrt 3 := by
      rw [Finset.sum_eq_single ⟨a, by omega⟩]
      . have h1 : ∀ j : Fin (a + 1),
            F2wP (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) (Sum.inl (⟨a, by omega⟩, j)) *
            (F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inl (⟨a, by omega⟩, j)) 0) =
            (if r.1.1 = j.1 then legL DR r.1 * Real.sqrt 3 else 0) + (if r.1.1 + 1 = j.1 then legR DR r.1 * Real.sqrt 3 else 0) := by
          intro j; simp only [F2wP, F2pos, Fin.isValue, ↓reduceIte]; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single ⟨r.1.1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single ⟨r.1.1 + 1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h)]
        simp; ring
      . intro i _ hi; apply Finset.sum_eq_zero; intro j _; have : i.1 ≠ a := fun h => hi (Fin.ext h); simp [F2wP, this]
      . intro ha0; exact mem_u ha0
    have ht0 : ∑ t : {k : Fin a // k ∉ DT}, F2wP (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl t)) * (F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inl t)) 0) = 0 := by
      apply Finset.sum_eq_zero; intro t _; simp [F2wP]
    have hr0 : ∑ r2 : {k : Fin a // k ∉ DR}, F2wP (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inr r2)) * (F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inr r)) 0 - F2pos (DT := DT) (DR := DR) (Sum.inr (Sum.inr r2)) 0) = 0 := by
      apply Finset.sum_eq_zero; intro r2 _; simp [F2pos]
    rw [hg, ht0, hr0]; dsimp [F2wL, F2wR]; ring
theorem rigid_frame2 (a : ℕ) (ha : 1 <= a) (DT DR : Finset (Fin a))
    (hDT : ValidDel DT) (hDR : ValidDel DR) :
    HasRigid ((a + 1) * (a + 1) + (a - DT.card) + (a - DR.card)) := by
  have hcard : Fintype.card (F2V a DT DR) = (a + 1) * (a + 1) + (a - DT.card) + (a - DR.card) := by
    simp only [F2V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_coe]; omega
  apply rigid_of_card_eq hcard
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  let L : ℝ := 2 + 2 * (a : ℝ) + Real.sqrt 3
  have hL : 2 <= L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) a]
  have hwH_pos : ∀ i j, 0 < F2wH a DT i j := fun i j => by unfold F2wH; split_ifs <;> linarith
  have hwV_pos : ∀ i j, 0 < F2wV a DR i j := fun i j => by unfold F2wV; split_ifs <;> linarith
  have hpack : (∀ u k, F2pos (DT := DT) (DR := DR) u k ∈ Set.Icc 1 (L - 1)) /\
      ∀ u v, u ≠ v -> 4 <= (F2pos (DT := DT) (DR := DR) u 0 - F2pos v 0) ^ 2 + (F2pos (DT := DT) (DR := DR) u 1 - F2pos v 1) ^ 2 := by
    constructor
    . intro u k
      rcases u with ⟨i, j⟩ | (t | r)
      . have hi1 : (i.1 : ℝ) <= (a : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.2
        have hj1 : (j.1 : ℝ) <= (a : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.2
        have hi0 : (0 : ℝ) <= (i.1 : ℝ) := Nat.cast_nonneg _
        have hj0 : (0 : ℝ) <= (j.1 : ℝ) := Nat.cast_nonneg _
        fin_cases k <;> simp only [F2pos, L, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
      . have ht1 : (t.1.1 : ℝ) + 1 <= (a : ℝ) := by exact_mod_cast t.1.2
        have ht0 : (0 : ℝ) <= (t.1.1 : ℝ) := Nat.cast_nonneg _
        have ha0 : (0 : ℝ) <= (a : ℝ) := Nat.cast_nonneg _
        fin_cases k <;> simp only [F2pos, L, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
      . have hr1 : (r.1.1 : ℝ) + 1 <= (a : ℝ) := by exact_mod_cast r.1.2
        have hr0 : (0 : ℝ) <= (r.1.1 : ℝ) := Nat.cast_nonneg _
        have ha0 : (0 : ℝ) <= (a : ℝ) := Nat.cast_nonneg _
        fin_cases k <;> simp only [F2pos, L, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
    . intro u v huv
      rcases u with ⟨i1, j1⟩ | (t1 | r1) <;> rcases v with ⟨i2, j2⟩ | (t2 | r2) <;>
        simp only [F2pos, Fin.isValue, ↓reduceIte, fin2_ne]
      . have hne : i1.1 ≠ i2.1 \/ j1.1 ≠ j2.1 := by
          by_contra h; push Not at h; exact huv (congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2)))
        rcases hne with hi | hj
        . nlinarith [nat_ne_sq_ge_one hi, sq_nonneg ((j1.1 : ℝ) - (j2.1 : ℝ))]
        . nlinarith [nat_ne_sq_ge_one hj, sq_nonneg ((i1.1 : ℝ) - (i2.1 : ℝ))]
      . have hx := odd_int_sq_ge_one i1.1 t2.1.1; have hj : (j1.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ j1.2
        nlinarith [hr3_sq]
      . have hy := odd_int_sq_ge_one j1.1 r2.1.1; have hi : (i1.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ i1.2
        nlinarith [hr3_sq]
      . have hx := odd_int_sq_ge_one i2.1 t1.1.1; have hj : (j2.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ j2.2
        nlinarith [hr3_sq]
      . have hne : t1.1.1 ≠ t2.1.1 := fun h => huv (congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext (Fin.ext h)))
        nlinarith [nat_ne_sq_ge_one hne]
      . have ht : (t1.1.1 : ℝ) + 1 <= a := by exact_mod_cast t1.1.2
        nlinarith [hr3_sq, hr3_gt1]
      . have hy := odd_int_sq_ge_one j2.1 r1.1.1; have hi : (i2.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ i2.2
        nlinarith [hr3_sq]
      . have ht : (t2.1.1 : ℝ) + 1 <= a := by exact_mod_cast t2.1.2
        nlinarith [hr3_sq, hr3_gt1]
      . have hne : r1.1.1 ≠ r2.1.1 := fun h => huv (congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext (Fin.ext h)))
        nlinarith [nat_ne_sq_ge_one hne]
  refine rigid_of_sfocOn hL hpack {
    wL := F2wL, wR := F2wR, wB := F2wB, wT := F2wT, wP := F2wP
    wL_nn := fun u => by rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wL] <;> (try split_ifs) <;> positivity
    wR_nn := fun u => by rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wR] <;> (try exact le_rfl); exact mul_nonneg (by linarith [legL_pos DR r.1, legR_pos DR r.1]) hr3.le
    wB_nn := fun u => by rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wB] <;> (try split_ifs) <;> positivity
    wT_nn := fun u => by rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wT] <;> (try exact le_rfl); exact mul_nonneg (by linarith [legL_pos DT t.1, legR_pos DT t.1]) hr3.le
    wP_nn := fun u v => by
      rcases u with ⟨i1, j1⟩ | (t1 | r1) <;> rcases v with ⟨i2, j2⟩ | (t2 | r2) <;> dsimp [F2wP]
      all_goals try exact le_rfl
      . have h1 : 0 <= if h : i1.1 + 1 = i2.1 /\ j1 = j2 then F2wH a DT ⟨i1.1, by omega⟩ j1 else 0 := by split_ifs; exact (hwH_pos _ _).le; exact le_rfl
        have h2 : 0 <= if h : i2.1 + 1 = i1.1 /\ j1 = j2 then F2wH a DT ⟨i2.1, by omega⟩ j1 else 0 := by split_ifs; exact (hwH_pos _ _).le; exact le_rfl
        have h3 : 0 <= if h : i1 = i2 /\ j1.1 + 1 = j2.1 then F2wV a DR i1 ⟨j1.1, by omega⟩ else 0 := by split_ifs; exact (hwV_pos _ _).le; exact le_rfl
        have h4 : 0 <= if h : i1 = i2 /\ j2.1 + 1 = j1.1 then F2wV a DR i1 ⟨j2.1, by omega⟩ else 0 := by split_ifs; exact (hwV_pos _ _).le; exact le_rfl
        linarith
      all_goals split_ifs <;> first
        | exact le_rfl
        | exact zero_le_one
        | exact add_nonneg (legL_pos _ _).le (legR_pos _ _).le
        | exact add_nonneg (legL_pos _ _).le le_rfl
        | exact add_nonneg le_rfl (legR_pos _ _).le
        | exact add_nonneg le_rfl le_rfl
    wPs := fun u v => by
      rcases u with ⟨i1, j1⟩ | (t1 | r1) <;> rcases v with ⟨i2, j2⟩ | (t2 | r2) <;> dsimp [F2wP] <;> try rfl
      . have h1 : (if h : i1.1 + 1 = i2.1 /\ j1 = j2 then F2wH a DT ⟨i1.1, by omega⟩ j1 else 0) =
            (if h : i1.1 + 1 = i2.1 /\ j2 = j1 then F2wH a DT ⟨i1.1, by omega⟩ j2 else 0) := by
          by_cases ha0 : i1.1 + 1 = i2.1 /\ j1 = j2
          . rw [dif_pos ha0, dif_pos ⟨ha0.1, ha0.2.symm⟩]; cases ha0.2; rfl
          . rw [dif_neg ha0, dif_neg (fun h => ha0 ⟨h.1, h.2.symm⟩)]
        have h2 : (if h : i2.1 + 1 = i1.1 /\ j1 = j2 then F2wH a DT ⟨i2.1, by omega⟩ j1 else 0) =
            (if h : i2.1 + 1 = i1.1 /\ j2 = j1 then F2wH a DT ⟨i2.1, by omega⟩ j2 else 0) := by
          by_cases ha0 : i2.1 + 1 = i1.1 /\ j1 = j2
          . rw [dif_pos ha0, dif_pos ⟨ha0.1, ha0.2.symm⟩]; cases ha0.2; rfl
          . rw [dif_neg ha0, dif_neg (fun h => ha0 ⟨h.1, h.2.symm⟩)]
        have h3 : (if h : i1 = i2 /\ j1.1 + 1 = j2.1 then F2wV a DR i1 ⟨j1.1, by omega⟩ else 0) =
            (if h : i2 = i1 /\ j1.1 + 1 = j2.1 then F2wV a DR i2 ⟨j1.1, by omega⟩ else 0) := by
          by_cases ha0 : i1 = i2 /\ j1.1 + 1 = j2.1
          . rw [dif_pos ha0, dif_pos ⟨ha0.1.symm, ha0.2⟩]; cases ha0.1; rfl
          . rw [dif_neg ha0, dif_neg (fun h => ha0 ⟨h.1.symm, h.2⟩)]
        have h4 : (if h : i1 = i2 /\ j2.1 + 1 = j1.1 then F2wV a DR i1 ⟨j2.1, by omega⟩ else 0) =
            (if h : i2 = i1 /\ j2.1 + 1 = j1.1 then F2wV a DR i2 ⟨j2.1, by omega⟩ else 0) := by
          by_cases ha0 : i1 = i2 /\ j2.1 + 1 = j1.1
          . rw [dif_pos ha0, dif_pos ⟨ha0.1.symm, ha0.2⟩]; cases ha0.1; rfl
          . rw [dif_neg ha0, dif_neg (fun h => ha0 ⟨h.1.symm, h.2⟩)]
        rw [h1, h2, h3, h4]; ring
      . by_cases h : t1.1.1 + 1 = t2.1.1 \/ t2.1.1 + 1 = t1.1.1 <;> simp [h, or_comm]
      . by_cases h : r1.1.1 + 1 = r2.1.1 \/ r2.1.1 + 1 = r1.1.1 <;> simp [h, or_comm]
    wPd := fun u => by
      rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wP]
      . rw [dif_neg (by omega), dif_neg (by omega)]; ring
      . rw [if_neg (by omega)]
      . rw [if_neg (by omega)]
    actL := fun u h => by rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wL] at h <;> (try linarith); by_cases h0 : i.1 = 0; simp [F2pos, h0]; rw [if_neg h0] at h; linarith
    actR := fun u h => by rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wR] at h <;> (try linarith); dsimp [F2pos, L]; ring
    actB := fun u h => by rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wB] at h <;> (try linarith); by_cases h0 : j.1 = 0; simp [F2pos, h0]; rw [if_neg h0] at h; linarith
    actT := fun u h => by rcases u with ⟨i, j⟩ | (t | r) <;> dsimp [F2wT] at h <;> (try linarith); dsimp [F2pos, L]; ring
    actP := fun u v huv => by
      rcases u with ⟨i1, j1⟩ | (t1 | r1) <;> rcases v with ⟨i2, j2⟩ | (t2 | r2) <;>
        dsimp only [F2wP] at huv <;> simp only [F2pos, Fin.isValue, ↓reduceIte, fin2_ne]
      all_goals try linarith
      . by_cases h1 : i1.1 + 1 = i2.1 /\ j1 = j2
        . have hi : (i2.1 : ℝ) = (i1.1 : ℝ) + 1 := (by exact_mod_cast h1.1.symm); rw [h1.2, hi]; ring
        . by_cases h2 : i2.1 + 1 = i1.1 /\ j1 = j2
          . have hi : (i1.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast h2.1.symm); rw [h2.2, hi]; ring
          . by_cases h3 : i1 = i2 /\ j1.1 + 1 = j2.1
            . have hj : (j2.1 : ℝ) = (j1.1 : ℝ) + 1 := (by exact_mod_cast h3.2.symm); rw [h3.1, hj]; ring
            . by_cases h4 : i1 = i2 /\ j2.1 + 1 = j1.1
              . have hj : (j1.1 : ℝ) = (j2.1 : ℝ) + 1 := (by exact_mod_cast h4.2.symm); rw [h4.1, hj]; ring
              . rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4] at huv; linarith
      . by_cases h1 : j1.1 = a
        . rw [if_pos h1] at huv; have h1r : (j1.1 : ℝ) = a := (by exact_mod_cast h1)
          by_cases h2 : t2.1.1 = i1.1
          . rw [h1r, h2]; linear_combination hr3_sq
          . by_cases h3 : t2.1.1 + 1 = i1.1
            . have hi : (i1.1 : ℝ) = (t2.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hi]; linear_combination hr3_sq
            . simp [h2, h3] at huv
        . rw [if_neg h1] at huv; linarith
      . by_cases h1 : i1.1 = a
        . rw [if_pos h1] at huv; have h1r : (i1.1 : ℝ) = a := (by exact_mod_cast h1)
          by_cases h2 : r2.1.1 = j1.1
          . rw [h1r, h2]; linear_combination hr3_sq
          . by_cases h3 : r2.1.1 + 1 = j1.1
            . have hj : (j1.1 : ℝ) = (r2.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hj]; linear_combination hr3_sq
            . simp [h2, h3] at huv
        . rw [if_neg h1] at huv; linarith
      . by_cases h1 : j2.1 = a
        . rw [if_pos h1] at huv; have h1r : (j2.1 : ℝ) = a := (by exact_mod_cast h1)
          by_cases h2 : t1.1.1 = i2.1
          . rw [h1r, h2]; linear_combination hr3_sq
          . by_cases h3 : t1.1.1 + 1 = i2.1
            . have hi : (i2.1 : ℝ) = (t1.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hi]; linear_combination hr3_sq
            . simp [h2, h3] at huv
        . rw [if_neg h1] at huv; linarith
      . by_cases h1 : t1.1.1 + 1 = t2.1.1 \/ t2.1.1 + 1 = t1.1.1
        . rcases h1 with h1 | h1
          . have hr : (t2.1.1 : ℝ) = (t1.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
          . have hr : (t1.1.1 : ℝ) = (t2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
        . rw [if_neg h1] at huv; linarith
      . by_cases h1 : i2.1 = a
        . rw [if_pos h1] at huv; have h1r : (i2.1 : ℝ) = a := (by exact_mod_cast h1)
          by_cases h2 : r1.1.1 = j2.1
          . rw [h1r, h2]; linear_combination hr3_sq
          . by_cases h3 : r1.1.1 + 1 = j2.1
            . have hj : (j2.1 : ℝ) = (r1.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hj]; linear_combination hr3_sq
            . simp [h2, h3] at huv
        . rw [if_neg h1] at huv; linarith
      . by_cases h1 : r1.1.1 + 1 = r2.1.1 \/ r2.1.1 + 1 = r1.1.1
        . rcases h1 with h1 | h1
          . have hr : (r2.1.1 : ℝ) = (r1.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
          . have hr : (r1.1.1 : ℝ) = (r2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
        . rw [if_neg h1] at huv; linarith
    eqX := F2_eqX ha DT DR hDT hDR
    eqY := eqY_of_equiv (F2swap DT DR)
      (fun u => by rcases u with ⟨i, j⟩ | (t | r) <;> rfl)
      (fun u => by rcases u with ⟨i, j⟩ | (t | r) <;> rfl)
      (fun u => by rcases u with ⟨i, j⟩ | (t | r) <;> rfl)
      (fun u v => by
        rcases u with ⟨i1, j1⟩ | (t1 | r1) <;> rcases v with ⟨i2, j2⟩ | (t2 | r2) <;> (dsimp [F2swap, F2wP]; try rfl)
        have h1 : (if h : j1.1 + 1 = j2.1 /\ i1 = i2 then F2wV a DR i1 ⟨j1.1, by omega⟩ else 0) =
            (if h : i1 = i2 /\ j1.1 + 1 = j2.1 then F2wV a DR i1 ⟨j1.1, by omega⟩ else 0) := by
          by_cases hc : j1.1 + 1 = j2.1 /\ i1 = i2
          . rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩]
          . rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2, h.1⟩)]
        have h2 : (if h : j2.1 + 1 = j1.1 /\ i1 = i2 then F2wV a DR i1 ⟨j2.1, by omega⟩ else 0) =
            (if h : i1 = i2 /\ j2.1 + 1 = j1.1 then F2wV a DR i1 ⟨j2.1, by omega⟩ else 0) := by
          by_cases hc : j2.1 + 1 = j1.1 /\ i1 = i2
          . rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩]
          . rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2, h.1⟩)]
        have h3 : (if h : j1 = j2 /\ i1.1 + 1 = i2.1 then F2wH a DT ⟨i1.1, by omega⟩ j1 else 0) =
            (if h : i1.1 + 1 = i2.1 /\ j1 = j2 then F2wH a DT ⟨i1.1, by omega⟩ j1 else 0) := by
          by_cases hc : j1 = j2 /\ i1.1 + 1 = i2.1
          . rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩]
          . rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2, h.1⟩)]
        have h4 : (if h : j1 = j2 /\ i2.1 + 1 = i1.1 then F2wH a DT ⟨i2.1, by omega⟩ j1 else 0) =
            (if h : i2.1 + 1 = i1.1 /\ j1 = j2 then F2wH a DT ⟨i2.1, by omega⟩ j1 else 0) := by
          by_cases hc : j1 = j2 /\ i2.1 + 1 = i1.1
          . rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩]
          . rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2, h.1⟩)]
        change (if h : j1.1 + 1 = j2.1 /\ i1 = i2 then F2wV a DR i1 ⟨j1.1, by omega⟩ else 0) +
          (if h : j2.1 + 1 = j1.1 /\ i1 = i2 then F2wV a DR i1 ⟨j2.1, by omega⟩ else 0) +
          (if h : j1 = j2 /\ i1.1 + 1 = i2.1 then F2wH a DT ⟨i1.1, by omega⟩ j1 else 0) +
          (if h : j1 = j2 /\ i2.1 + 1 = i1.1 then F2wH a DT ⟨i2.1, by omega⟩ j1 else 0) = _
        rw [h1, h2, h3, h4]; ring)
      (F2_eqX ha DR DT hDR hDT)
    ker := fun v hvL hvR hvB hvT hvP => by
      have hgx : ∀ (i : ℕ) (hi : i < a + 1) (j : Fin (a + 1)), v (Sum.inl (⟨i, hi⟩, j)) 0 = 0 := by
        intro i; induction i with
        | zero => intro hi j; exact hvL (Sum.inl (⟨0, hi⟩, j)) (by dsimp [F2wL]; simp)
        | succ i ih =>
          intro hi j
          have hp := hvP (Sum.inl (⟨i, by omega⟩, j)) (Sum.inl (⟨i + 1, hi⟩, j)) (by
            dsimp [F2wP]; rw [dif_pos ⟨rfl, rfl⟩, dif_neg (by omega), dif_neg (by omega)]
            linarith [hwH_pos ⟨i, by omega⟩ j])
          simp only [F2pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
          have h0 := ih (by omega) j; push_cast at hp; linarith
      have hgy : ∀ (j : ℕ) (hj : j < a + 1) (i : Fin (a + 1)), v (Sum.inl (i, ⟨j, hj⟩)) 1 = 0 := by
        intro j; induction j with
        | zero => intro hj i; exact hvB (Sum.inl (i, ⟨0, hj⟩)) (by dsimp [F2wB]; simp)
        | succ j ih =>
          intro hj i
          have hp := hvP (Sum.inl (i, ⟨j, by omega⟩)) (Sum.inl (i, ⟨j + 1, hj⟩)) (by
            dsimp [F2wP]; rw [dif_neg (by omega), dif_pos ⟨rfl, rfl⟩, dif_neg (by omega)]
            linarith [hwV_pos i ⟨j, by omega⟩])
          simp only [F2pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
          have h0 := ih (by omega) i; push_cast at hp; linarith
      intro u k; rcases u with ⟨i, j⟩ | (t | r)
      . fin_cases k; exact hgx i.1 i.2 j; exact hgy j.1 j.2 i
      . have hty : v (Sum.inr (Sum.inl t)) 1 = 0 := hvT _ (mul_pos (by linarith [legL_pos DT t.1, legR_pos DT t.1]) hr3)
        fin_cases k
        . change v (Sum.inr (Sum.inl t)) 0 = 0
          have hp := hvP (Sum.inr (Sum.inl t)) (Sum.inl (⟨t.1.1, by omega⟩, ⟨a, by omega⟩)) (by dsimp [F2wP]; simp [legL_pos DT t.1])
          simp only [F2pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
          rw [hty, hgx t.1.1 (by omega) ⟨a, by omega⟩, hgy a (by omega) ⟨t.1.1, by omega⟩] at hp; linarith
        . exact hty
      . have hrx : v (Sum.inr (Sum.inr r)) 0 = 0 := hvR _ (mul_pos (by linarith [legL_pos DR r.1, legR_pos DR r.1]) hr3)
        fin_cases k
        . exact hrx
        . change v (Sum.inr (Sum.inr r)) 1 = 0
          have hp := hvP (Sum.inr (Sum.inr r)) (Sum.inl (⟨a, by omega⟩, ⟨r.1.1, by omega⟩)) (by dsimp [F2wP]; simp [legL_pos DR r.1])
          simp only [F2pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
          rw [hrx, hgx a (by omega) ⟨r.1.1, by omega⟩, hgy r.1.1 (by omega) ⟨a, by omega⟩] at hp; linarith
  }
theorem rigid_frame2_range (a d1 d2 : ℕ) (ha : 1 <= a) (h1 : 2 * d1 + 1 <= a) (h2 : 2 * d2 + 1 <= a) :
    HasRigid ((a + 1) * (a + 1) + 2 * a - d1 - d2) := by
  have h := rigid_frame2 a ha (oddDel a d1 h1) (oddDel a d2 h2) (oddDel_valid a d1 h1) (oddDel_valid a d2 h2)
  rw [oddDel_card, oddDel_card] at h
  exact rigid_of_card_eq (by omega) h
abbrev F4V (a : ℕ) (DT DB DL DR : Finset (Fin a)) :=
  (Fin (a + 1) × Fin (a + 1)) ⊕ {k : Fin a // k ∉ DT} ⊕ {k : Fin a // k ∉ DB} ⊕
    {k : Fin a // k ∉ DL} ⊕ {k : Fin a // k ∉ DR}
private noncomputable def F4pos {a : ℕ} {DT DB DL DR : Finset (Fin a)} : F4V a DT DB DL DR -> Fin 2 -> ℝ
  | Sum.inl (i, j), k => if k = 0 then 1 + Real.sqrt 3 + 2 * (i.1 : ℝ) else 1 + Real.sqrt 3 + 2 * (j.1 : ℝ)
  | Sum.inr (Sum.inl t), k => if k = 0 then 1 + Real.sqrt 3 + 2 * (t.1.1 : ℝ) + 1 else 1 + 2 * Real.sqrt 3 + 2 * (a : ℝ)
  | Sum.inr (Sum.inr (Sum.inl b)), k => if k = 0 then 1 + Real.sqrt 3 + 2 * (b.1.1 : ℝ) + 1 else 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))), k => if k = 0 then 1 else 1 + Real.sqrt 3 + 2 * (l.1.1 : ℝ) + 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))), k => if k = 0 then 1 + 2 * Real.sqrt 3 + 2 * (a : ℝ) else 1 + Real.sqrt 3 + 2 * (r.1.1 : ℝ) + 1
private noncomputable def F4wH (a : ℕ) (DT DB : Finset (Fin a)) (i : Fin a) (j : Fin (a + 1)) : ℝ :=
  2 * Real.sqrt 3 - (if j.1 = a /\ i ∉ DT then 2 else 0) - (if j.1 = 0 /\ i ∉ DB then 2 else 0)
private noncomputable def F4wV (a : ℕ) (DL DR : Finset (Fin a)) (i : Fin (a + 1)) (j : Fin a) : ℝ :=
  2 * Real.sqrt 3 - (if i.1 = a /\ j ∉ DR then 2 else 0) - (if i.1 = 0 /\ j ∉ DL then 2 else 0)
private noncomputable def F4wL {a : ℕ} {DT DB DL DR : Finset (Fin a)} : F4V a DT DB DL DR -> ℝ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => (legL DL l.1 + legR DL l.1) * Real.sqrt 3
  | _ => 0
private noncomputable def F4wR {a : ℕ} {DT DB DL DR : Finset (Fin a)} : F4V a DT DB DL DR -> ℝ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) => (legL DR r.1 + legR DR r.1) * Real.sqrt 3
  | _ => 0
private noncomputable def F4wB {a : ℕ} {DT DB DL DR : Finset (Fin a)} : F4V a DT DB DL DR -> ℝ
  | Sum.inr (Sum.inr (Sum.inl b)) => (legL DB b.1 + legR DB b.1) * Real.sqrt 3
  | _ => 0
private noncomputable def F4wT {a : ℕ} {DT DB DL DR : Finset (Fin a)} : F4V a DT DB DL DR -> ℝ
  | Sum.inr (Sum.inl t) => (legL DT t.1 + legR DT t.1) * Real.sqrt 3
  | _ => 0
private noncomputable def F4wP {a : ℕ} {DT DB DL DR : Finset (Fin a)} : F4V a DT DB DL DR -> F4V a DT DB DL DR -> ℝ
  | Sum.inl (i1, j1), Sum.inl (i2, j2) =>
      (if h : i1.1 + 1 = i2.1 /\ j1 = j2 then F4wH a DT DB ⟨i1.1, by omega⟩ j1 else 0) +
      (if h : i2.1 + 1 = i1.1 /\ j1 = j2 then F4wH a DT DB ⟨i2.1, by omega⟩ j1 else 0) +
      (if h : i1 = i2 /\ j1.1 + 1 = j2.1 then F4wV a DL DR i1 ⟨j1.1, by omega⟩ else 0) +
      (if h : i1 = i2 /\ j2.1 + 1 = j1.1 then F4wV a DL DR i1 ⟨j2.1, by omega⟩ else 0)
  | Sum.inl (i, j), Sum.inr (Sum.inl t) =>
      if j.1 = a then (if t.1.1 = i.1 then legL DT t.1 else 0) + (if t.1.1 + 1 = i.1 then legR DT t.1 else 0) else 0
  | Sum.inr (Sum.inl t), Sum.inl (i, j) =>
      if j.1 = a then (if t.1.1 = i.1 then legL DT t.1 else 0) + (if t.1.1 + 1 = i.1 then legR DT t.1 else 0) else 0
  | Sum.inl (i, j), Sum.inr (Sum.inr (Sum.inl b)) =>
      if j.1 = 0 then (if b.1.1 = i.1 then legL DB b.1 else 0) + (if b.1.1 + 1 = i.1 then legR DB b.1 else 0) else 0
  | Sum.inr (Sum.inr (Sum.inl b)), Sum.inl (i, j) =>
      if j.1 = 0 then (if b.1.1 = i.1 then legL DB b.1 else 0) + (if b.1.1 + 1 = i.1 then legR DB b.1 else 0) else 0
  | Sum.inl (i, j), Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) =>
      if i.1 = 0 then (if l.1.1 = j.1 then legL DL l.1 else 0) + (if l.1.1 + 1 = j.1 then legR DL l.1 else 0) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))), Sum.inl (i, j) =>
      if i.1 = 0 then (if l.1.1 = j.1 then legL DL l.1 else 0) + (if l.1.1 + 1 = j.1 then legR DL l.1 else 0) else 0
  | Sum.inl (i, j), Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) =>
      if i.1 = a then (if r.1.1 = j.1 then legL DR r.1 else 0) + (if r.1.1 + 1 = j.1 then legR DR r.1 else 0) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))), Sum.inl (i, j) =>
      if i.1 = a then (if r.1.1 = j.1 then legL DR r.1 else 0) + (if r.1.1 + 1 = j.1 then legR DR r.1 else 0) else 0
  | Sum.inr (Sum.inl t1), Sum.inr (Sum.inl t2) => if t1.1.1 + 1 = t2.1.1 \/ t2.1.1 + 1 = t1.1.1 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inl b1)), Sum.inr (Sum.inr (Sum.inl b2)) => if b1.1.1 + 1 = b2.1.1 \/ b2.1.1 + 1 = b1.1.1 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl l1))), Sum.inr (Sum.inr (Sum.inr (Sum.inl l2))) => if l1.1.1 + 1 = l2.1.1 \/ l2.1.1 + 1 = l1.1.1 then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr r1))), Sum.inr (Sum.inr (Sum.inr (Sum.inr r2))) => if r1.1.1 + 1 = r2.1.1 \/ r2.1.1 + 1 = r1.1.1 then 1 else 0
  | _, _ => 0
private def F4swap {a : ℕ} (DT DB DL DR : Finset (Fin a)) :
    F4V a DT DB DL DR ≃ F4V a DR DL DB DT where
  toFun
    | Sum.inl (i, j) => Sum.inl (j, i)
    | Sum.inr (Sum.inl t) => Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))
    | Sum.inr (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl b)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => Sum.inr (Sum.inr (Sum.inl l))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr r))) => Sum.inr (Sum.inl r)
  invFun
    | Sum.inl (j, i) => Sum.inl (i, j)
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))
    | Sum.inr (Sum.inr (Sum.inl l)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) => Sum.inr (Sum.inr (Sum.inl b))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) => Sum.inr (Sum.inl t)
  left_inv u := by rcases u with ⟨i, j⟩ | t | b | l | r <;> rfl
  right_inv u := by rcases u with ⟨j, i⟩ | r | l | b | t <;> rfl
private lemma F4_eqX_grid {a : ℕ} (ha : 2 <= a) (DT DB DL DR : Finset (Fin a))
    (hDT : ValidDel DT) (hDB : ValidDel DB) (hDL : ValidDel DL) (hDR : ValidDel DR)
    (i j : Fin (a + 1)) :
    F4wL (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) -
    F4wR (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) +
    ∑ v, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) v *
      (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 - F4pos v 0) = 0 := by
  have ha1 : 1 <= a := by omega
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hgrid : ∑ i2 : Fin (a + 1), ∑ j2 : Fin (a + 1),
      F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) (Sum.inl (i2, j2)) *
      (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 -
        F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i2, j2)) 0) =
      (if h : 0 < i.1 then 2 * F4wH a DT DB ⟨i.1 - 1, by omega⟩ j else 0) -
      (if h : i.1 < a then 2 * F4wH a DT DB ⟨i.1, by omega⟩ j else 0) := by
    have hinner : ∀ i2 : Fin (a + 1), ∑ j2 : Fin (a + 1),
        F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) (Sum.inl (i2, j2)) *
        (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 -
          F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i2, j2)) 0) =
        (if h : i2.1 + 1 = i.1 then 2 * F4wH a DT DB ⟨i2.1, by omega⟩ j else 0) -
        (if h : i.1 + 1 = i2.1 then 2 * F4wH a DT DB ⟨i.1, by omega⟩ j else 0) := by
      intro i2; rw [Finset.sum_eq_single j]
      . dsimp only [F4wP, F4pos]
        by_cases h1 : i.1 + 1 = i2.1
        . have h1r : (i2.1 : ℝ) = (i.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
          rw [dif_pos ⟨h1, rfl⟩, dif_neg (by omega), dif_neg (by omega),
              dif_neg (by omega), dif_pos h1]; simp only [Fin.isValue, ↓reduceIte, h1r]; ring
        . by_cases h2 : i2.1 + 1 = i.1
          . have h2r : (i.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
            rw [dif_neg (by omega), dif_pos ⟨h2, rfl⟩, dif_neg (by omega),
                dif_pos h2, dif_neg h1]; simp only [Fin.isValue, ↓reduceIte, h2r]; ring
          . rw [dif_neg (by tauto), dif_neg (by tauto), dif_neg h2, dif_neg h1]
            by_cases hi : i = i2; subst hi; simp only [Fin.isValue, ↓reduceIte]; ring
            rw [dif_neg (by tauto)]; ring
      . intro j2 _ hj2; dsimp only [F4wP, F4pos]
        have hne : j ≠ j2 := Ne.symm hj2
        rw [dif_neg (by tauto), dif_neg (by tauto)]
        by_cases hi : i = i2; subst hi; simp only [Fin.isValue, ↓reduceIte]; ring
        rw [dif_neg (by tauto), dif_neg (by tauto)]; ring
      . intro h; exact mem_u h
    simp_rw [hinner, Finset.sum_sub_distrib]; congr 1
    . split_ifs with h
      . rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        . rw [dif_pos (by dsimp only; omega)]
        . intro i2 _ hi2; rw [dif_neg (fun h1 => hi2 (Fin.ext (by dsimp only; omega)))]
        . intro ha0; exact mem_u ha0
      . apply Finset.sum_eq_zero; intro i2 _; rw [dif_neg (by omega)]
    . split_ifs with h
      . rw [Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
        . rw [dif_pos rfl]
        . intro i2 _ hi2; rw [dif_neg (fun h1 => hi2 (Fin.ext (by dsimp only; omega)))]
        . intro ha0; exact mem_u ha0
      . apply Finset.sum_eq_zero; intro i2 _; rw [dif_neg (by omega)]
  have htop : ∑ t : {k : Fin a // k ∉ DT},
      F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inl t)) *
      (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 -
        F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0) =
      if j.1 = a then (∑ k : {k : Fin a // k ∉ DT}, if k.1.1 + 1 = i.1 then legR DT k.1 else 0) -
        (∑ k : {k : Fin a // k ∉ DT}, if k.1.1 = i.1 then legL DT k.1 else 0) else 0 := by
    by_cases hja : j.1 = a
    . rw [if_pos hja, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t _; simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte, hja]
      by_cases h1 : t.1.1 = i.1
      . rw [if_pos h1, if_neg (by omega), h1]; ring
      . by_cases h2 : t.1.1 + 1 = i.1
        . have hi : (i.1 : ℝ) = (t.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
          rw [if_neg h1, if_pos h2, hi]; ring
        . rw [if_neg h1, if_neg h2]; ring
    . rw [if_neg hja]; apply Finset.sum_eq_zero; intro t _; simp [F4wP, hja]
  have hbot : ∑ b : {k : Fin a // k ∉ DB},
      F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inr (Sum.inl b))) *
      (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 -
        F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0) =
      if j.1 = 0 then (∑ k : {k : Fin a // k ∉ DB}, if k.1.1 + 1 = i.1 then legR DB k.1 else 0) -
        (∑ k : {k : Fin a // k ∉ DB}, if k.1.1 = i.1 then legL DB k.1 else 0) else 0 := by
    by_cases hj0 : j.1 = 0
    . rw [if_pos hj0, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _; simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte, hj0]
      by_cases h1 : b.1.1 = i.1
      . rw [if_pos h1, if_neg (by omega), h1]; ring
      . by_cases h2 : b.1.1 + 1 = i.1
        . have hi : (i.1 : ℝ) = (b.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
          rw [if_neg h1, if_pos h2, hi]; ring
        . rw [if_neg h1, if_neg h2]; ring
    . rw [if_neg hj0]; apply Finset.sum_eq_zero; intro b _; simp [F4wP, hj0]
  have hleft : ∑ l : {k : Fin a // k ∉ DL},
      F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) *
      (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 -
        F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0) =
      if i.1 = 0 then 4 * Real.sqrt 3 else 0 := by
    by_cases hi0 : i.1 = 0
    . rw [if_pos hi0]
      have h1 : ∀ l : {k : Fin a // k ∉ DL},
          F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) *
          (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 -
            F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0) =
          ((if l.1.1 = j.1 then legL DL l.1 else 0) + (if l.1.1 + 1 = j.1 then legR DL l.1 else 0)) * Real.sqrt 3 := by
        intro l; simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte, hi0]; norm_num
      simp_rw [h1, ← Finset.sum_mul, Finset.sum_add_distrib]
      rw [strip_col_sum ha1 DL hDL j]
    . rw [if_neg hi0]; apply Finset.sum_eq_zero; intro l _; simp [F4wP, hi0]
  have hright : ∑ r : {k : Fin a // k ∉ DR},
      F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) *
      (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 -
        F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0) =
      if i.1 = a then -4 * Real.sqrt 3 else 0 := by
    by_cases hia : i.1 = a
    . rw [if_pos hia]
      have h1 : ∀ r : {k : Fin a // k ∉ DR},
          F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) *
          (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0 -
            F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0) =
          -((if r.1.1 = j.1 then legL DR r.1 else 0) + (if r.1.1 + 1 = j.1 then legR DR r.1 else 0)) * Real.sqrt 3 := by
        intro r; simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte, hia]; ring
      simp_rw [h1, ← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      rw [strip_col_sum ha1 DR hDR j]
    . rw [if_neg hia]; apply Finset.sum_eq_zero; intro r _; simp [F4wP, hia]
  rw [hgrid, htop, hbot, hleft, hright]; dsimp only [F4wL, F4wR, F4wH]
  by_cases hja : j.1 = a
  . have hj0 : j.1 ≠ 0 := by omega
    have hxb := strip_x_bal ha1 DT hDT i
    simp only [hja, true_and, ↓reduceIte] at *
    by_cases hi0 : i.1 = 0
    . have h1 : ¬ (0 < i.1) := by omega
      have h2 : i.1 < a := by omega
      have hia : i.1 ≠ a := by omega
      simp only [dif_neg h1, dif_pos h2] at *; rw [if_pos hi0, if_neg hia]; split_ifs at * <;> linarith
    . by_cases hia : i.1 = a
      . have h1 : 0 < i.1 := by omega
        have h2 : ¬ (i.1 < a) := by omega
        simp only [dif_pos h1, dif_neg h2] at *; rw [if_neg hi0, if_pos hia]; split_ifs at * <;> linarith
      . have h1 : 0 < i.1 := by omega
        have h2 : i.1 < a := by omega
        simp only [dif_pos h1, dif_pos h2] at *; rw [if_neg hi0, if_neg hia]; split_ifs at * <;> linarith
  . by_cases hj0 : j.1 = 0
    . have hxb := strip_x_bal ha1 DB hDB i
      simp only [hj0, true_and, ↓reduceIte] at *
      by_cases hi0 : i.1 = 0
      . have h1 : ¬ (0 < i.1) := by omega
        have h2 : i.1 < a := by omega
        have hia : i.1 ≠ a := by omega
        simp only [dif_neg h1, dif_pos h2] at *; rw [if_pos hi0, if_neg hia]; split_ifs at * <;> linarith
      . by_cases hia : i.1 = a
        . have h1 : 0 < i.1 := by omega
          have h2 : ¬ (i.1 < a) := by omega
          simp only [dif_pos h1, dif_neg h2] at *; rw [if_neg hi0, if_pos hia]; split_ifs at * <;> linarith
        . have h1 : 0 < i.1 := by omega
          have h2 : i.1 < a := by omega
          simp only [dif_pos h1, dif_pos h2] at *; rw [if_neg hi0, if_neg hia]; split_ifs at * <;> linarith
    . simp only [hja, hj0, false_and, ↓reduceIte]
      by_cases hi0 : i.1 = 0
      . have h1 : ¬ (0 < i.1) := by omega
        have h2 : i.1 < a := by omega
        have hia : i.1 ≠ a := by omega
        simp only [dif_neg h1, dif_pos h2]; rw [if_pos hi0, if_neg hia]; ring
      . by_cases hia : i.1 = a
        . have h1 : 0 < i.1 := by omega
          have h2 : ¬ (i.1 < a) := by omega
          simp only [dif_pos h1, dif_neg h2]; rw [if_neg hi0, if_pos hia]; ring
        . have h1 : 0 < i.1 := by omega
          have h2 : i.1 < a := by omega
          simp only [dif_pos h1, dif_pos h2]; rw [if_neg hi0, if_neg hia]; ring
private lemma F4_eqX {a : ℕ} (ha : 2 <= a) (DT DB DL DR : Finset (Fin a))
    (hDT : ValidDel DT) (hDB : ValidDel DB) (hDL : ValidDel DL) (hDR : ValidDel DR)
    (u : F4V a DT DB DL DR) :
    F4wL u - F4wR u + ∑ v, F4wP u v * (F4pos u 0 - F4pos v 0) = 0 := by
  rcases u with ⟨i, j⟩ | t | b | l | r
  . exact F4_eqX_grid ha DT DB DL DR hDT hDB hDL hDR i j
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hg : ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
        F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inl (i, j)) *
        (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0 -
          F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0) = legL DT t.1 - legR DT t.1 := by
      have hi : ∀ i : Fin (a + 1), ∑ j : Fin (a + 1),
          F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inl (i, j)) *
          (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0 -
            F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0) =
          (if t.1.1 = i.1 then legL DT t.1 else 0) - (if t.1.1 + 1 = i.1 then legR DT t.1 else 0) := by
        intro i; rw [Finset.sum_eq_single ⟨a, by omega⟩]
        . simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte]
          by_cases h1 : t.1.1 = i.1
          . rw [if_pos h1, if_neg (by omega), h1]; ring
          . by_cases h2 : t.1.1 + 1 = i.1
            . have hi : (i.1 : ℝ) = (t.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
              rw [if_neg h1, if_pos h2, hi]; ring
            . rw [if_neg h1, if_neg h2]; ring
        . intro j _ hj; have : j.1 ≠ a := fun h => hj (Fin.ext h); simp [F4wP, this]
        . intro ha0; exact mem_u ha0
      simp_rw [hi, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨t.1.1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single ⟨t.1.1 + 1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have ht : ∑ t2 : {k : Fin a // k ∉ DT},
        F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inl t2)) *
        (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0 -
          F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t2)) 0) =
        2 * (∑ m : {m : Fin a // m ∉ DT}, if m.1.1 + 1 = t.1.1 then (1 : ℝ) else 0) -
        2 * (∑ m : {m : Fin a // m ∉ DT}, if t.1.1 + 1 = m.1.1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro t2 _; simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte]
      by_cases h1 : t2.1.1 + 1 = t.1.1
      . have hx : (t.1.1 : ℝ) = (t2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
        rw [if_pos (Or.inr h1), if_pos h1, if_neg (by omega), hx]; ring
      . by_cases h2 : t.1.1 + 1 = t2.1.1
        . have hx : (t2.1.1 : ℝ) = (t.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
          rw [if_pos (Or.inl h2), if_neg h1, if_pos h2, hx]; ring
        . rw [if_neg (by tauto), if_neg h1, if_neg h2]; ring
    have hb0 : ∑ b : {k : Fin a // k ∉ DB}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inr (Sum.inl b))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro b _; simp [F4wP]
    have hl0 : ∑ l : {k : Fin a // k ∉ DL}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro l _; simp [F4wP]
    have hr0 : ∑ r : {k : Fin a // k ∉ DR}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro r _; simp [F4wP]
    rw [hg, ht, hb0, hl0, hr0]; dsimp [F4wL, F4wR]; linarith [strip_along_bal DT t]
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hg : ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
        F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) (Sum.inl (i, j)) *
        (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0 -
          F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0) = legL DB b.1 - legR DB b.1 := by
      have hi : ∀ i : Fin (a + 1), ∑ j : Fin (a + 1),
          F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) (Sum.inl (i, j)) *
          (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0 -
            F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0) =
          (if b.1.1 = i.1 then legL DB b.1 else 0) - (if b.1.1 + 1 = i.1 then legR DB b.1 else 0) := by
        intro i; rw [Finset.sum_eq_single ⟨0, by omega⟩]
        . simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte]
          by_cases h1 : b.1.1 = i.1
          . rw [if_pos h1, if_neg (by omega), h1]; ring
          . by_cases h2 : b.1.1 + 1 = i.1
            . have hi : (i.1 : ℝ) = (b.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
              rw [if_neg h1, if_pos h2, hi]; ring
            . rw [if_neg h1, if_neg h2]; ring
        . intro j _ hj; have : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [F4wP, this]
        . intro ha0; exact mem_u ha0
      simp_rw [hi, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single ⟨b.1.1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single ⟨b.1.1 + 1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hb : ∑ b2 : {k : Fin a // k ∉ DB},
        F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) (Sum.inr (Sum.inr (Sum.inl b2))) *
        (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0 -
          F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b2))) 0) =
        2 * (∑ m : {m : Fin a // m ∉ DB}, if m.1.1 + 1 = b.1.1 then (1 : ℝ) else 0) -
        2 * (∑ m : {m : Fin a // m ∉ DB}, if b.1.1 + 1 = m.1.1 then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b2 _; simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte]
      by_cases h1 : b2.1.1 + 1 = b.1.1
      . have hx : (b.1.1 : ℝ) = (b2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
        rw [if_pos (Or.inr h1), if_pos h1, if_neg (by omega), hx]; ring
      . by_cases h2 : b.1.1 + 1 = b2.1.1
        . have hx : (b2.1.1 : ℝ) = (b.1.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
          rw [if_pos (Or.inl h2), if_neg h1, if_pos h2, hx]; ring
        . rw [if_neg (by tauto), if_neg h1, if_neg h2]; ring
    have ht0 : ∑ t : {k : Fin a // k ∉ DT}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) (Sum.inr (Sum.inl t)) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0) = 0 := by
      apply Finset.sum_eq_zero; intro t _; simp [F4wP]
    have hl0 : ∑ l : {k : Fin a // k ∉ DL}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro l _; simp [F4wP]
    have hr0 : ∑ r : {k : Fin a // k ∉ DR}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro r _; simp [F4wP]
    rw [hg, ht0, hb, hl0, hr0]; dsimp [F4wL, F4wR]; linarith [strip_along_bal DB b]
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hg : ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
        F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (Sum.inl (i, j)) *
        (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0 -
          F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0) =
        -(legL DL l.1 + legR DL l.1) * Real.sqrt 3 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      . have h1 : ∀ j : Fin (a + 1),
            F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (Sum.inl (⟨0, by omega⟩, j)) *
            (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0 -
              F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (⟨0, by omega⟩, j)) 0) =
            (if l.1.1 = j.1 then -legL DL l.1 * Real.sqrt 3 else 0) + (if l.1.1 + 1 = j.1 then -legR DL l.1 * Real.sqrt 3 else 0) := by
          intro j; simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte]; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single ⟨l.1.1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single ⟨l.1.1 + 1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h)]
        simp; ring
      . intro i _ hi; apply Finset.sum_eq_zero; intro j _; have : i.1 ≠ 0 := fun h => hi (Fin.ext h); simp [F4wP, this]
      . intro ha0; exact mem_u ha0
    have ht0 : ∑ t : {k : Fin a // k ∉ DT}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (Sum.inr (Sum.inl t)) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0) = 0 := by
      apply Finset.sum_eq_zero; intro t _; simp [F4wP]
    have hb0 : ∑ b : {k : Fin a // k ∉ DB}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (Sum.inr (Sum.inr (Sum.inl b))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro b _; simp [F4wP]
    have hl0 : ∑ l2 : {k : Fin a // k ∉ DL}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l2)))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l2)))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro l2 _; simp [F4pos]
    have hr0 : ∑ r : {k : Fin a // k ∉ DR}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro r _; simp [F4wP]
    rw [hg, ht0, hb0, hl0, hr0]; dsimp [F4wL, F4wR]; ring
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hg : ∑ i : Fin (a + 1), ∑ j : Fin (a + 1),
        F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Sum.inl (i, j)) *
        (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0 -
          F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (i, j)) 0) =
        (legL DR r.1 + legR DR r.1) * Real.sqrt 3 := by
      rw [Finset.sum_eq_single ⟨a, by omega⟩]
      . have h1 : ∀ j : Fin (a + 1),
            F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Sum.inl (⟨a, by omega⟩, j)) *
            (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0 -
              F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inl (⟨a, by omega⟩, j)) 0) =
            (if r.1.1 = j.1 then legL DR r.1 * Real.sqrt 3 else 0) + (if r.1.1 + 1 = j.1 then legR DR r.1 * Real.sqrt 3 else 0) := by
          intro j; simp only [F4wP, F4pos, Fin.isValue, ↓reduceIte]; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single ⟨r.1.1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single ⟨r.1.1 + 1, by omega⟩ (fun x _ hx => by rw [if_neg (fun h => hx (Fin.ext h.symm))]) (fun h => absurd (Finset.mem_univ _) h)]
        simp; ring
      . intro i _ hi; apply Finset.sum_eq_zero; intro j _; have : i.1 ≠ a := fun h => hi (Fin.ext h); simp [F4wP, this]
      . intro ha0; exact mem_u ha0
    have ht0 : ∑ t : {k : Fin a // k ∉ DT}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Sum.inr (Sum.inl t)) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inl t)) 0) = 0 := by
      apply Finset.sum_eq_zero; intro t _; simp [F4wP]
    have hb0 : ∑ b : {k : Fin a // k ∉ DB}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Sum.inr (Sum.inr (Sum.inl b))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inl b))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro b _; simp [F4wP]
    have hl0 : ∑ l : {k : Fin a // k ∉ DL}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro l _; simp [F4wP]
    have hr0 : ∑ r2 : {k : Fin a // k ∉ DR}, F4wP (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r2)))) * (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0 - F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r2)))) 0) = 0 := by
      apply Finset.sum_eq_zero; intro r2 _; simp [F4pos]
    rw [hg, ht0, hb0, hl0, hr0]; dsimp [F4wL, F4wR]; ring
private lemma F4_pack {a : ℕ} (_ha : 2 <= a) (DT DB DL DR : Finset (Fin a)) :
    (∀ u k, F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) u k ∈ Set.Icc 1 (2 + 2 * (a : ℝ) + 2 * Real.sqrt 3 - 1)) /\
    ∀ u v, u ≠ v -> 4 <= (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) u 0 - F4pos v 0) ^ 2 +
      (F4pos (DT := DT) (DB := DB) (DL := DL) (DR := DR) u 1 - F4pos v 1) ^ 2 := by
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  constructor
  . intro u k
    rcases u with ⟨i, j⟩ | t | b | l | r
    . have hi1 : (i.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ i.2
      have hj1 : (j.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ j.2
      have hi0 : (0 : ℝ) <= i.1 := Nat.cast_nonneg _
      have hj0 : (0 : ℝ) <= j.1 := Nat.cast_nonneg _
      fin_cases k <;> simp only [F4pos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
    . have ht1 : (t.1.1 : ℝ) + 1 <= a := by exact_mod_cast t.1.2
      have ht0 : (0 : ℝ) <= t.1.1 := Nat.cast_nonneg _
      have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _
      fin_cases k <;> simp only [F4pos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
    . have hb1 : (b.1.1 : ℝ) + 1 <= a := by exact_mod_cast b.1.2
      have hb0 : (0 : ℝ) <= b.1.1 := Nat.cast_nonneg _
      have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _
      fin_cases k <;> simp only [F4pos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
    . have hl1 : (l.1.1 : ℝ) + 1 <= a := by exact_mod_cast l.1.2
      have hl0 : (0 : ℝ) <= l.1.1 := Nat.cast_nonneg _
      have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _
      fin_cases k <;> simp only [F4pos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
    . have hr1 : (r.1.1 : ℝ) + 1 <= a := by exact_mod_cast r.1.2
      have hr0 : (0 : ℝ) <= r.1.1 := Nat.cast_nonneg _
      have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _
      fin_cases k <;> simp only [F4pos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
  . intro u v huv
    rcases u with ⟨i1, j1⟩ | t1 | b1 | l1 | r1 <;> rcases v with ⟨i2, j2⟩ | t2 | b2 | l2 | r2 <;>
      simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne]
    . have hne : i1.1 ≠ i2.1 \/ j1.1 ≠ j2.1 := by
        by_contra hc; push Not at hc; exact huv (congrArg Sum.inl (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2)))
      rcases hne with h | h
      . nlinarith [nat_ne_sq_ge_one h, sq_nonneg ((j1.1 : ℝ) - (j2.1 : ℝ))]
      . nlinarith [nat_ne_sq_ge_one h, sq_nonneg ((i1.1 : ℝ) - (i2.1 : ℝ))]
    . have hx := odd_int_sq_ge_one i1.1 t2.1.1; have hj : (j1.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ j1.2
      nlinarith
    . have hx := odd_int_sq_ge_one i1.1 b2.1.1; have hj : (0 : ℝ) <= j1.1 := Nat.cast_nonneg _; nlinarith
    . have hy := odd_int_sq_ge_one j1.1 l2.1.1; have hi : (0 : ℝ) <= i1.1 := Nat.cast_nonneg _; nlinarith
    . have hy := odd_int_sq_ge_one j1.1 r2.1.1; have hi : (i1.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ i1.2
      nlinarith
    . have hx := odd_int_sq_ge_one i2.1 t1.1.1; have hj : (j2.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ j2.2
      nlinarith
    . have hne : t1.1.1 ≠ t2.1.1 := fun h => huv (congrArg (fun x => Sum.inr (Sum.inl x)) (Subtype.ext (Fin.ext h)))
      nlinarith [nat_ne_sq_ge_one hne]
    . have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _; nlinarith
    . have ht0 : (0 : ℝ) <= t1.1.1 := Nat.cast_nonneg _; nlinarith
    . have hta : (t1.1.1 : ℝ) + 1 <= a := (by exact_mod_cast t1.1.2); nlinarith
    . have hx := odd_int_sq_ge_one i2.1 b1.1.1; have hj : (0 : ℝ) <= j2.1 := Nat.cast_nonneg _; nlinarith
    . have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _; nlinarith
    . have hne : b1.1.1 ≠ b2.1.1 := fun h => huv (congrArg (fun x => Sum.inr (Sum.inr (Sum.inl x))) (Subtype.ext (Fin.ext h)))
      nlinarith [nat_ne_sq_ge_one hne]
    . have hb0 : (0 : ℝ) <= b1.1.1 := Nat.cast_nonneg _; nlinarith
    . have hba : (b1.1.1 : ℝ) + 1 <= a := (by exact_mod_cast b1.1.2); nlinarith
    . have hy := odd_int_sq_ge_one j2.1 l1.1.1; have hi : (0 : ℝ) <= i2.1 := Nat.cast_nonneg _; nlinarith
    . have ht0 : (0 : ℝ) <= t2.1.1 := Nat.cast_nonneg _; nlinarith
    . have hb0 : (0 : ℝ) <= b2.1.1 := Nat.cast_nonneg _; nlinarith
    . have hne : l1.1.1 ≠ l2.1.1 := fun h => huv (congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) (Subtype.ext (Fin.ext h)))
      nlinarith [nat_ne_sq_ge_one hne]
    . have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _; nlinarith
    . have hy := odd_int_sq_ge_one j2.1 r1.1.1; have hi : (i2.1 : ℝ) <= a := by exact_mod_cast Nat.le_of_lt_succ i2.2
      nlinarith
    . have hta : (t2.1.1 : ℝ) + 1 <= a := (by exact_mod_cast t2.1.2); nlinarith
    . have hba : (b2.1.1 : ℝ) + 1 <= a := (by exact_mod_cast b2.1.2); nlinarith
    . have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _; nlinarith
    . have hne : r1.1.1 ≠ r2.1.1 := fun h => huv (congrArg (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) (Subtype.ext (Fin.ext h)))
      nlinarith [nat_ne_sq_ge_one hne]
private lemma F4_ker {a : ℕ} (ha : 2 <= a) (DT DB DL DR : Finset (Fin a))
    (hTB : ∀ k : Fin a, k ∉ DT \/ k ∉ DB) (hLR : ∀ k : Fin a, k ∉ DL \/ k ∉ DR)
    (hB0 : ⟨0, by omega⟩ ∉ DB) (hB1 : ⟨1, by omega⟩ ∉ DB)
    (hR0 : ⟨0, by omega⟩ ∉ DR) (hR1 : ⟨1, by omega⟩ ∉ DR)
    (v : F4V a DT DB DL DR -> Fin 2 -> ℝ)
    (hvL : ∀ i, 0 < F4wL i -> v i 0 = 0) (hvR : ∀ i, 0 < F4wR i -> v i 0 = 0)
    (hvB : ∀ i, 0 < F4wB i -> v i 1 = 0) (hvT : ∀ i, 0 < F4wT i -> v i 1 = 0)
    (hvP : ∀ i j, 0 < F4wP i j -> (F4pos i 0 - F4pos j 0) * (v i 0 - v j 0) + (F4pos i 1 - F4pos j 1) * (v i 1 - v j 1) = 0) :
    ∀ u k, v u k = 0 := by
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hwH_pos : ∀ i j, 0 < F4wH a DT DB i j := by
    intro i j; unfold F4wH; by_cases h1 : j.1 = a /\ i ∉ DT
    . rw [if_pos h1, if_neg (by omega)]; linarith
    . rw [if_neg h1]; split_ifs <;> linarith
  have hwV_pos : ∀ i j, 0 < F4wV a DL DR i j := by
    intro i j; unfold F4wV; by_cases h1 : i.1 = a /\ j ∉ DR
    . rw [if_pos h1, if_neg (by omega)]; linarith
    . rw [if_neg h1]; split_ifs <;> linarith
  let X : Fin (a + 1) -> ℝ := fun j => v (Sum.inl (⟨0, by omega⟩, j)) 0
  let Y : Fin (a + 1) -> ℝ := fun i => v (Sum.inl (i, ⟨0, by omega⟩)) 1
  have hgx : ∀ (i : ℕ) (hi : i < a + 1) (j : Fin (a + 1)), v (Sum.inl (⟨i, hi⟩, j)) 0 = X j := by
    intro i; induction i with
    | zero => intro hi j; rfl
    | succ i ih =>
      intro hi j
      have hp := hvP (Sum.inl (⟨i, by omega⟩, j)) (Sum.inl (⟨i + 1, hi⟩, j)) (by
        dsimp [F4wP]; rw [dif_pos ⟨rfl, rfl⟩, dif_neg (by omega), dif_neg (by omega)]
        linarith [hwH_pos ⟨i, by omega⟩ j])
      simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      have h0 := ih (by omega) j; push_cast at hp; linarith
  have hgy : ∀ (j : ℕ) (hj : j < a + 1) (i : Fin (a + 1)), v (Sum.inl (i, ⟨j, hj⟩)) 1 = Y i := by
    intro j; induction j with
    | zero => intro hj i; rfl
    | succ j ih =>
      intro hj i
      have hp := hvP (Sum.inl (i, ⟨j, by omega⟩)) (Sum.inl (i, ⟨j + 1, hj⟩)) (by
        dsimp [F4wP]; rw [dif_neg (by omega), dif_pos ⟨rfl, rfl⟩, dif_neg (by omega)]
        linarith [hwV_pos i ⟨j, by omega⟩])
      simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      have h0 := ih (by omega) i; push_cast at hp; linarith
  have hty : ∀ t : {k : Fin a // k ∉ DT}, v (Sum.inr (Sum.inl t)) 1 = 0 := fun t =>
    hvT _ (mul_pos (by linarith [legL_pos DT t.1, legR_pos DT t.1]) hr3)
  have hby : ∀ b : {k : Fin a // k ∉ DB}, v (Sum.inr (Sum.inr (Sum.inl b))) 1 = 0 := fun b =>
    hvB _ (mul_pos (by linarith [legL_pos DB b.1, legR_pos DB b.1]) hr3)
  have hlx : ∀ l : {k : Fin a // k ∉ DL}, v (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 0 = 0 := fun l =>
    hvL _ (mul_pos (by linarith [legL_pos DL l.1, legR_pos DL l.1]) hr3)
  have hrx : ∀ r : {k : Fin a // k ∉ DR}, v (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 0 = 0 := fun r =>
    hvR _ (mul_pos (by linarith [legL_pos DR r.1, legR_pos DR r.1]) hr3)
  have ht_eq : ∀ t : {k : Fin a // k ∉ DT},
      v (Sum.inr (Sum.inl t)) 0 = X ⟨a, by omega⟩ + Real.sqrt 3 * Y ⟨t.1.1, by omega⟩ /\
      Y ⟨t.1.1, by omega⟩ + Y ⟨t.1.1 + 1, by omega⟩ = 0 := by
    intro t
    have hp1 := hvP (Sum.inr (Sum.inl t)) (Sum.inl (⟨t.1.1, by omega⟩, ⟨a, by omega⟩)) (by dsimp [F4wP]; simp [legL_pos DT t.1])
    have hp2 := hvP (Sum.inr (Sum.inl t)) (Sum.inl (⟨t.1.1 + 1, by omega⟩, ⟨a, by omega⟩)) (by dsimp [F4wP]; simp [legR_pos DT t.1])
    simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp1 hp2
    rw [hty t, hgx t.1.1 (by omega), hgy a (by omega)] at hp1
    rw [hty t, hgx (t.1.1 + 1) (by omega), hgy a (by omega)] at hp2
    push_cast at hp1 hp2; exact ⟨by linarith, by nlinarith⟩
  have hb_eq : ∀ b : {k : Fin a // k ∉ DB},
      v (Sum.inr (Sum.inr (Sum.inl b))) 0 = X ⟨0, by omega⟩ - Real.sqrt 3 * Y ⟨b.1.1, by omega⟩ /\
      Y ⟨b.1.1, by omega⟩ + Y ⟨b.1.1 + 1, by omega⟩ = 0 := by
    intro b
    have hp1 := hvP (Sum.inr (Sum.inr (Sum.inl b))) (Sum.inl (⟨b.1.1, by omega⟩, ⟨0, by omega⟩)) (by dsimp [F4wP]; simp [legL_pos DB b.1])
    have hp2 := hvP (Sum.inr (Sum.inr (Sum.inl b))) (Sum.inl (⟨b.1.1 + 1, by omega⟩, ⟨0, by omega⟩)) (by dsimp [F4wP]; simp [legR_pos DB b.1])
    simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp1 hp2
    rw [hby b, hgx b.1.1 (by omega), hgy 0 (by omega)] at hp1
    rw [hby b, hgx (b.1.1 + 1) (by omega), hgy 0 (by omega)] at hp2
    push_cast at hp1 hp2; exact ⟨by linarith, by nlinarith⟩
  have hl_eq : ∀ l : {k : Fin a // k ∉ DL},
      v (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) 1 = Y ⟨0, by omega⟩ - Real.sqrt 3 * X ⟨l.1.1, by omega⟩ /\
      X ⟨l.1.1, by omega⟩ + X ⟨l.1.1 + 1, by omega⟩ = 0 := by
    intro l
    have hp1 := hvP (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (Sum.inl (⟨0, by omega⟩, ⟨l.1.1, by omega⟩)) (by dsimp [F4wP]; simp [legL_pos DL l.1])
    have hp2 := hvP (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))) (Sum.inl (⟨0, by omega⟩, ⟨l.1.1 + 1, by omega⟩)) (by dsimp [F4wP]; simp [legR_pos DL l.1])
    simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp1 hp2
    rw [hlx l, hgx 0 (by omega), hgy l.1.1 (by omega)] at hp1
    rw [hlx l, hgx 0 (by omega), hgy (l.1.1 + 1) (by omega)] at hp2
    push_cast at hp1 hp2; exact ⟨by linarith, by nlinarith⟩
  have hr_eq : ∀ r : {k : Fin a // k ∉ DR},
      v (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) 1 = Y ⟨a, by omega⟩ + Real.sqrt 3 * X ⟨r.1.1, by omega⟩ /\
      X ⟨r.1.1, by omega⟩ + X ⟨r.1.1 + 1, by omega⟩ = 0 := by
    intro r
    have hp1 := hvP (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Sum.inl (⟨a, by omega⟩, ⟨r.1.1, by omega⟩)) (by dsimp [F4wP]; simp [legL_pos DR r.1])
    have hp2 := hvP (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) (Sum.inl (⟨a, by omega⟩, ⟨r.1.1 + 1, by omega⟩)) (by dsimp [F4wP]; simp [legR_pos DR r.1])
    simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne] at hp1 hp2
    rw [hrx r, hgx a (by omega), hgy r.1.1 (by omega)] at hp1
    rw [hrx r, hgx a (by omega), hgy (r.1.1 + 1) (by omega)] at hp2
    push_cast at hp1 hp2; exact ⟨by linarith, by nlinarith⟩
  have hYstep : ∀ (k : ℕ) (hk : k < a), Y ⟨k, by omega⟩ + Y ⟨k + 1, by omega⟩ = 0 := fun k hk => by
    rcases hTB ⟨k, hk⟩ with h | h; exact (ht_eq ⟨⟨k, hk⟩, h⟩).2; exact (hb_eq ⟨⟨k, hk⟩, h⟩).2
  have hXstep : ∀ (k : ℕ) (hk : k < a), X ⟨k, by omega⟩ + X ⟨k + 1, by omega⟩ = 0 := fun k hk => by
    rcases hLR ⟨k, hk⟩ with h | h; exact (hl_eq ⟨⟨k, hk⟩, h⟩).2; exact (hr_eq ⟨⟨k, hk⟩, h⟩).2
  have hY0 : Y ⟨0, by omega⟩ = 0 := by
    let b0 : {k : Fin a // k ∉ DB} := ⟨⟨0, by omega⟩, hB0⟩
    let b1 : {k : Fin a // k ∉ DB} := ⟨⟨1, by omega⟩, hB1⟩
    have hp := hvP (Sum.inr (Sum.inr (Sum.inl b0))) (Sum.inr (Sum.inr (Sum.inl b1))) (by dsimp [F4wP, b0, b1]; norm_num)
    simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne, b0, b1] at hp
    have h0 := (hb_eq b0).1; have h1 := (hb_eq b1).1; have hs := hYstep 0 (by omega)
    dsimp only [b0, b1] at h0 h1; norm_num at hp; nlinarith
  have hX0 : X ⟨0, by omega⟩ = 0 := by
    let r0 : {k : Fin a // k ∉ DR} := ⟨⟨0, by omega⟩, hR0⟩
    let r1 : {k : Fin a // k ∉ DR} := ⟨⟨1, by omega⟩, hR1⟩
    have hp := hvP (Sum.inr (Sum.inr (Sum.inr (Sum.inr r0)))) (Sum.inr (Sum.inr (Sum.inr (Sum.inr r1)))) (by dsimp [F4wP, r0, r1]; norm_num)
    simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne, r0, r1] at hp
    have h0 := (hr_eq r0).1; have h1 := (hr_eq r1).1; have hs := hXstep 0 (by omega)
    dsimp only [r0, r1] at h0 h1; norm_num at hp; nlinarith
  have hYall : ∀ (i : ℕ) (hi : i < a + 1), Y ⟨i, hi⟩ = 0 := by
    intro i; induction i with
    | zero => intro hi; exact hY0
    | succ i ih => intro hi; linarith [ih (by omega), hYstep i (by omega)]
  have hXall : ∀ (j : ℕ) (hj : j < a + 1), X ⟨j, hj⟩ = 0 := by
    intro j; induction j with
    | zero => intro hj; exact hX0
    | succ j ih => intro hj; linarith [ih (by omega), hXstep j (by omega)]
  intro u k; rcases u with ⟨i, j⟩ | t | b | l | r <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
  . rw [hgx i.1 i.2 j, hXall j.1 j.2]
  . rw [hgy j.1 j.2 i, hYall i.1 i.2]
  . rw [(ht_eq t).1, hXall a (by omega), hYall t.1.1 (by omega)]; ring
  . exact hty t
  . rw [(hb_eq b).1, hXall 0 (by omega), hYall b.1.1 (by omega)]; ring
  . exact hby b
  . exact hlx l
  . rw [(hl_eq l).1, hYall 0 (by omega), hXall l.1.1 (by omega)]; ring
  . exact hrx r
  . rw [(hr_eq r).1, hYall a (by omega), hXall r.1.1 (by omega)]; ring
private lemma F4_actP {a : ℕ} {DT DB DL DR : Finset (Fin a)}
    (u v : F4V a DT DB DL DR) (huv : 0 < F4wP u v) :
    (F4pos u 0 - F4pos v 0) ^ 2 + (F4pos u 1 - F4pos v 1) ^ 2 = 4 := by
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases u with ⟨i1, j1⟩ | t1 | b1 | l1 | r1 <;> rcases v with ⟨i2, j2⟩ | t2 | b2 | l2 | r2 <;>
    dsimp only [F4wP] at huv <;> simp only [F4pos, Fin.isValue, ↓reduceIte, fin2_ne]
  all_goals try linarith
  . by_cases h1 : i1.1 + 1 = i2.1 /\ j1 = j2
    . have hi : (i2.1 : ℝ) = (i1.1 : ℝ) + 1 := (by exact_mod_cast h1.1.symm); rw [h1.2, hi]; ring
    . by_cases h2 : i2.1 + 1 = i1.1 /\ j1 = j2
      . have hi : (i1.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast h2.1.symm); rw [h2.2, hi]; ring
      . by_cases h3 : i1 = i2 /\ j1.1 + 1 = j2.1
        . have hj : (j2.1 : ℝ) = (j1.1 : ℝ) + 1 := (by exact_mod_cast h3.2.symm); rw [h3.1, hj]; ring
        . by_cases h4 : i1 = i2 /\ j2.1 + 1 = j1.1
          . have hj : (j1.1 : ℝ) = (j2.1 : ℝ) + 1 := (by exact_mod_cast h4.2.symm); rw [h4.1, hj]; ring
          . rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4] at huv; linarith
  . by_cases h1 : j1.1 = a
    . rw [if_pos h1] at huv; have h1r : (j1.1 : ℝ) = a := (by exact_mod_cast h1)
      by_cases h2 : t2.1.1 = i1.1
      . rw [h1r, h2]; linear_combination hr3_sq
      . by_cases h3 : t2.1.1 + 1 = i1.1
        . have hi : (i1.1 : ℝ) = (t2.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hi]; linear_combination hr3_sq
        . simp [h2, h3] at huv
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : j1.1 = 0
    . rw [if_pos h1] at huv; have h1r : (j1.1 : ℝ) = 0 := (by exact_mod_cast h1)
      by_cases h2 : b2.1.1 = i1.1
      . rw [h1r, h2]; linear_combination hr3_sq
      . by_cases h3 : b2.1.1 + 1 = i1.1
        . have hi : (i1.1 : ℝ) = (b2.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hi]; linear_combination hr3_sq
        . simp [h2, h3] at huv
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : i1.1 = 0
    . rw [if_pos h1] at huv; have h1r : (i1.1 : ℝ) = 0 := (by exact_mod_cast h1)
      by_cases h2 : l2.1.1 = j1.1
      . rw [h1r, h2]; linear_combination hr3_sq
      . by_cases h3 : l2.1.1 + 1 = j1.1
        . have hj : (j1.1 : ℝ) = (l2.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hj]; linear_combination hr3_sq
        . simp [h2, h3] at huv
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : i1.1 = a
    . rw [if_pos h1] at huv; have h1r : (i1.1 : ℝ) = a := (by exact_mod_cast h1)
      by_cases h2 : r2.1.1 = j1.1
      . rw [h1r, h2]; linear_combination hr3_sq
      . by_cases h3 : r2.1.1 + 1 = j1.1
        . have hj : (j1.1 : ℝ) = (r2.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hj]; linear_combination hr3_sq
        . simp [h2, h3] at huv
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : j2.1 = a
    . rw [if_pos h1] at huv; have h1r : (j2.1 : ℝ) = a := (by exact_mod_cast h1)
      by_cases h2 : t1.1.1 = i2.1
      . rw [h1r, h2]; linear_combination hr3_sq
      . by_cases h3 : t1.1.1 + 1 = i2.1
        . have hi : (i2.1 : ℝ) = (t1.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hi]; linear_combination hr3_sq
        . simp [h2, h3] at huv
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : t1.1.1 + 1 = t2.1.1 \/ t2.1.1 + 1 = t1.1.1
    . rcases h1 with h1 | h1
      . have hr : (t2.1.1 : ℝ) = (t1.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
      . have hr : (t1.1.1 : ℝ) = (t2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : j2.1 = 0
    . rw [if_pos h1] at huv; have h1r : (j2.1 : ℝ) = 0 := (by exact_mod_cast h1)
      by_cases h2 : b1.1.1 = i2.1
      . rw [h1r, h2]; linear_combination hr3_sq
      . by_cases h3 : b1.1.1 + 1 = i2.1
        . have hi : (i2.1 : ℝ) = (b1.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hi]; linear_combination hr3_sq
        . simp [h2, h3] at huv
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : b1.1.1 + 1 = b2.1.1 \/ b2.1.1 + 1 = b1.1.1
    . rcases h1 with h1 | h1
      . have hr : (b2.1.1 : ℝ) = (b1.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
      . have hr : (b1.1.1 : ℝ) = (b2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : i2.1 = 0
    . rw [if_pos h1] at huv; have h1r : (i2.1 : ℝ) = 0 := (by exact_mod_cast h1)
      by_cases h2 : l1.1.1 = j2.1
      . rw [h1r, h2]; linear_combination hr3_sq
      . by_cases h3 : l1.1.1 + 1 = j2.1
        . have hj : (j2.1 : ℝ) = (l1.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hj]; linear_combination hr3_sq
        . simp [h2, h3] at huv
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : l1.1.1 + 1 = l2.1.1 \/ l2.1.1 + 1 = l1.1.1
    . rcases h1 with h1 | h1
      . have hr : (l2.1.1 : ℝ) = (l1.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
      . have hr : (l1.1.1 : ℝ) = (l2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : i2.1 = a
    . rw [if_pos h1] at huv; have h1r : (i2.1 : ℝ) = a := (by exact_mod_cast h1)
      by_cases h2 : r1.1.1 = j2.1
      . rw [h1r, h2]; linear_combination hr3_sq
      . by_cases h3 : r1.1.1 + 1 = j2.1
        . have hj : (j2.1 : ℝ) = (r1.1.1 : ℝ) + 1 := (by exact_mod_cast h3.symm); rw [h1r, hj]; linear_combination hr3_sq
        . simp [h2, h3] at huv
    . rw [if_neg h1] at huv; linarith
  . by_cases h1 : r1.1.1 + 1 = r2.1.1 \/ r2.1.1 + 1 = r1.1.1
    . rcases h1 with h1 | h1
      . have hr : (r2.1.1 : ℝ) = (r1.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
      . have hr : (r1.1.1 : ℝ) = (r2.1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm); rw [hr]; ring
    . rw [if_neg h1] at huv; linarith
theorem rigid_frame4 (a : ℕ) (ha : 2 <= a) (DT DB DL DR : Finset (Fin a))
    (hDT : ValidDel DT) (hDB : ValidDel DB) (hDL : ValidDel DL) (hDR : ValidDel DR)
    (hTB : ∀ k : Fin a, k ∉ DT \/ k ∉ DB) (hLR : ∀ k : Fin a, k ∉ DL \/ k ∉ DR)
    (hB0 : ⟨0, by omega⟩ ∉ DB) (hB1 : ⟨1, by omega⟩ ∉ DB)
    (hR0 : ⟨0, by omega⟩ ∉ DR) (hR1 : ⟨1, by omega⟩ ∉ DR) :
    HasRigid ((a + 1) * (a + 1) + (a - DT.card) + (a - DB.card) + (a - DL.card) + (a - DR.card)) := by
  have hcard : Fintype.card (F4V a DT DB DL DR) =
      (a + 1) * (a + 1) + (a - DT.card) + (a - DB.card) + (a - DL.card) + (a - DR.card) := by
    simp only [F4V, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_coe]; omega
  apply rigid_of_card_eq hcard
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hL : 2 <= 2 + 2 * (a : ℝ) + 2 * Real.sqrt 3 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hwH_pos : ∀ i j, 0 < F4wH a DT DB i j := by
    intro i j; unfold F4wH; by_cases h1 : j.1 = a /\ i ∉ DT
    . rw [if_pos h1, if_neg (by omega)]; linarith
    . rw [if_neg h1]; split_ifs <;> linarith
  have hwV_pos : ∀ i j, 0 < F4wV a DL DR i j := by
    intro i j; unfold F4wV; by_cases h1 : i.1 = a /\ j ∉ DR
    . rw [if_pos h1, if_neg (by omega)]; linarith
    . rw [if_neg h1]; split_ifs <;> linarith
  refine rigid_of_sfocOn hL (F4_pack ha DT DB DL DR) {
    wL := F4wL, wR := F4wR, wB := F4wB, wT := F4wT, wP := F4wP
    wL_nn := fun u => by rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wL] <;> (try exact le_rfl); exact mul_nonneg (by linarith [legL_pos DL l.1, legR_pos DL l.1]) hr3.le
    wR_nn := fun u => by rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wR] <;> (try exact le_rfl); exact mul_nonneg (by linarith [legL_pos DR r.1, legR_pos DR r.1]) hr3.le
    wB_nn := fun u => by rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wB] <;> (try exact le_rfl); exact mul_nonneg (by linarith [legL_pos DB b.1, legR_pos DB b.1]) hr3.le
    wT_nn := fun u => by rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wT] <;> (try exact le_rfl); exact mul_nonneg (by linarith [legL_pos DT t.1, legR_pos DT t.1]) hr3.le
    wP_nn := fun u v => by
      rcases u with ⟨i1, j1⟩ | t1 | b1 | l1 | r1 <;> rcases v with ⟨i2, j2⟩ | t2 | b2 | l2 | r2 <;> dsimp [F4wP]
      all_goals try exact le_rfl
      . have h1 : 0 <= if h : i1.1 + 1 = i2.1 /\ j1 = j2 then F4wH a DT DB ⟨i1.1, by omega⟩ j1 else 0 := by split_ifs; exact (hwH_pos _ _).le; exact le_rfl
        have h2 : 0 <= if h : i2.1 + 1 = i1.1 /\ j1 = j2 then F4wH a DT DB ⟨i2.1, by omega⟩ j1 else 0 := by split_ifs; exact (hwH_pos _ _).le; exact le_rfl
        have h3 : 0 <= if h : i1 = i2 /\ j1.1 + 1 = j2.1 then F4wV a DL DR i1 ⟨j1.1, by omega⟩ else 0 := by split_ifs; exact (hwV_pos _ _).le; exact le_rfl
        have h4 : 0 <= if h : i1 = i2 /\ j2.1 + 1 = j1.1 then F4wV a DL DR i1 ⟨j2.1, by omega⟩ else 0 := by split_ifs; exact (hwV_pos _ _).le; exact le_rfl
        linarith
      all_goals split_ifs <;> first
        | exact le_rfl
        | exact zero_le_one
        | exact add_nonneg (legL_pos _ _).le (legR_pos _ _).le
        | exact add_nonneg (legL_pos _ _).le le_rfl
        | exact add_nonneg le_rfl (legR_pos _ _).le
        | exact add_nonneg le_rfl le_rfl
    wPs := fun u v => by
      rcases u with ⟨i1, j1⟩ | t1 | b1 | l1 | r1 <;> rcases v with ⟨i2, j2⟩ | t2 | b2 | l2 | r2 <;> dsimp [F4wP] <;> try rfl
      . have h1 : (if h : i1.1 + 1 = i2.1 /\ j1 = j2 then F4wH a DT DB ⟨i1.1, by omega⟩ j1 else 0) =
            (if h : i1.1 + 1 = i2.1 /\ j2 = j1 then F4wH a DT DB ⟨i1.1, by omega⟩ j2 else 0) := by
          by_cases ha0 : i1.1 + 1 = i2.1 /\ j1 = j2
          . rw [dif_pos ha0, dif_pos ⟨ha0.1, ha0.2.symm⟩]; cases ha0.2; rfl
          . rw [dif_neg ha0, dif_neg (fun h => ha0 ⟨h.1, h.2.symm⟩)]
        have h2 : (if h : i2.1 + 1 = i1.1 /\ j1 = j2 then F4wH a DT DB ⟨i2.1, by omega⟩ j1 else 0) =
            (if h : i2.1 + 1 = i1.1 /\ j2 = j1 then F4wH a DT DB ⟨i2.1, by omega⟩ j2 else 0) := by
          by_cases ha0 : i2.1 + 1 = i1.1 /\ j1 = j2
          . rw [dif_pos ha0, dif_pos ⟨ha0.1, ha0.2.symm⟩]; cases ha0.2; rfl
          . rw [dif_neg ha0, dif_neg (fun h => ha0 ⟨h.1, h.2.symm⟩)]
        have h3 : (if h : i1 = i2 /\ j1.1 + 1 = j2.1 then F4wV a DL DR i1 ⟨j1.1, by omega⟩ else 0) =
            (if h : i2 = i1 /\ j1.1 + 1 = j2.1 then F4wV a DL DR i2 ⟨j1.1, by omega⟩ else 0) := by
          by_cases ha0 : i1 = i2 /\ j1.1 + 1 = j2.1
          . rw [dif_pos ha0, dif_pos ⟨ha0.1.symm, ha0.2⟩]; cases ha0.1; rfl
          . rw [dif_neg ha0, dif_neg (fun h => ha0 ⟨h.1.symm, h.2⟩)]
        have h4 : (if h : i1 = i2 /\ j2.1 + 1 = j1.1 then F4wV a DL DR i1 ⟨j2.1, by omega⟩ else 0) =
            (if h : i2 = i1 /\ j2.1 + 1 = j1.1 then F4wV a DL DR i2 ⟨j2.1, by omega⟩ else 0) := by
          by_cases ha0 : i1 = i2 /\ j2.1 + 1 = j1.1
          . rw [dif_pos ha0, dif_pos ⟨ha0.1.symm, ha0.2⟩]; cases ha0.1; rfl
          . rw [dif_neg ha0, dif_neg (fun h => ha0 ⟨h.1.symm, h.2⟩)]
        rw [h1, h2, h3, h4]; ring
      . by_cases h : t1.1.1 + 1 = t2.1.1 \/ t2.1.1 + 1 = t1.1.1 <;> simp [h, or_comm]
      . by_cases h : b1.1.1 + 1 = b2.1.1 \/ b2.1.1 + 1 = b1.1.1 <;> simp [h, or_comm]
      . by_cases h : l1.1.1 + 1 = l2.1.1 \/ l2.1.1 + 1 = l1.1.1 <;> simp [h, or_comm]
      . by_cases h : r1.1.1 + 1 = r2.1.1 \/ r2.1.1 + 1 = r1.1.1 <;> simp [h, or_comm]
    wPd := fun u => by
      rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wP]
      . rw [dif_neg (by omega), dif_neg (by omega)]; ring
      all_goals rw [if_neg (by omega)]
    actL := fun u hu => by rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wL] at hu <;> (try linarith); rfl
    actR := fun u hu => by rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wR] at hu <;> (try linarith); dsimp [F4pos]; ring
    actB := fun u hu => by rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wB] at hu <;> (try linarith); rfl
    actT := fun u hu => by rcases u with ⟨i, j⟩ | t | b | l | r <;> dsimp [F4wT] at hu <;> (try linarith); dsimp [F4pos]; ring
    actP := F4_actP
    eqX := F4_eqX ha DT DB DL DR hDT hDB hDL hDR
    eqY := eqY_of_equiv (F4swap DT DB DL DR)
      (fun u => by rcases u with ⟨i, j⟩ | t | b | l | r <;> rfl)
      (fun u => by rcases u with ⟨i, j⟩ | t | b | l | r <;> rfl)
      (fun u => by rcases u with ⟨i, j⟩ | t | b | l | r <;> rfl)
      (fun u v => by
        rcases u with ⟨i1, j1⟩ | t1 | b1 | l1 | r1 <;> rcases v with ⟨i2, j2⟩ | t2 | b2 | l2 | r2 <;>
          (dsimp [F4swap, F4wP]; try rfl)
        have h1 : (if h : j1.1 + 1 = j2.1 /\ i1 = i2 then F4wV a DL DR i1 ⟨j1.1, by omega⟩ else 0) =
            (if h : i1 = i2 /\ j1.1 + 1 = j2.1 then F4wV a DL DR i1 ⟨j1.1, by omega⟩ else 0) := by
          by_cases hc : j1.1 + 1 = j2.1 /\ i1 = i2
          . rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩]
          . rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2, h.1⟩)]
        have h2 : (if h : j2.1 + 1 = j1.1 /\ i1 = i2 then F4wV a DL DR i1 ⟨j2.1, by omega⟩ else 0) =
            (if h : i1 = i2 /\ j2.1 + 1 = j1.1 then F4wV a DL DR i1 ⟨j2.1, by omega⟩ else 0) := by
          by_cases hc : j2.1 + 1 = j1.1 /\ i1 = i2
          . rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩]
          . rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2, h.1⟩)]
        have h3 : (if h : j1 = j2 /\ i1.1 + 1 = i2.1 then F4wH a DT DB ⟨i1.1, by omega⟩ j1 else 0) =
            (if h : i1.1 + 1 = i2.1 /\ j1 = j2 then F4wH a DT DB ⟨i1.1, by omega⟩ j1 else 0) := by
          by_cases hc : j1 = j2 /\ i1.1 + 1 = i2.1
          . rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩]
          . rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2, h.1⟩)]
        have h4 : (if h : j1 = j2 /\ i2.1 + 1 = i1.1 then F4wH a DT DB ⟨i2.1, by omega⟩ j1 else 0) =
            (if h : i2.1 + 1 = i1.1 /\ j1 = j2 then F4wH a DT DB ⟨i2.1, by omega⟩ j1 else 0) := by
          by_cases hc : j1 = j2 /\ i2.1 + 1 = i1.1
          . rw [dif_pos hc, dif_pos ⟨hc.2, hc.1⟩]
          . rw [dif_neg hc, dif_neg (fun h => hc ⟨h.2, h.1⟩)]
        change (if h : j1.1 + 1 = j2.1 /\ i1 = i2 then F4wV a DL DR i1 ⟨j1.1, by omega⟩ else 0) +
          (if h : j2.1 + 1 = j1.1 /\ i1 = i2 then F4wV a DL DR i1 ⟨j2.1, by omega⟩ else 0) +
          (if h : j1 = j2 /\ i1.1 + 1 = i2.1 then F4wH a DT DB ⟨i1.1, by omega⟩ j1 else 0) +
          (if h : j1 = j2 /\ i2.1 + 1 = i1.1 then F4wH a DT DB ⟨i2.1, by omega⟩ j1 else 0) = _
        rw [h1, h2, h3, h4]; ring)
      (F4_eqX ha DR DL DB DT hDR hDL hDB hDT)
    ker := F4_ker ha DT DB DL DR hTB hLR hB0 hB1 hR0 hR1
  }
theorem rigid_frame4_range (a d1 d2 d3 d4 : ℕ) (ha : 2 <= a)
    (h1 : 2 * d1 + 1 <= a) (h2 : 2 * d2 + 2 <= a) (h3 : 2 * d3 + 1 <= a) (h4 : 2 * d4 + 2 <= a) :
    HasRigid ((a + 1) * (a + 1) + 4 * a - d1 - d2 - d3 - d4) := by
  have h := rigid_frame4 a ha (oddDel a d1 h1) (evenDel a d2 h2) (oddDel a d3 h3) (evenDel a d4 h4)
    (oddDel_valid a d1 h1) (evenDel_valid a d2 h2) (oddDel_valid a d3 h3) (evenDel_valid a d4 h4)
    (odd_even_disj a d1 d2 h1 h2) (odd_even_disj a d3 d4 h3 h4)
    (zero_not_mem_evenDel a d2 ha h2) (one_not_mem_evenDel a d2 ha h2)
    (zero_not_mem_evenDel a d4 ha h4) (one_not_mem_evenDel a d4 ha h4)
  rw [oddDel_card, evenDel_card, oddDel_card, evenDel_card] at h
  exact rigid_of_card_eq (by omega) h
private noncomputable def lbC : ℝ := (Real.sqrt 6 + Real.sqrt 2) / 2
private noncomputable def lbS : ℝ := (Real.sqrt 6 - Real.sqrt 2) / 2
private lemma r2_mul_r3 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num
private lemma r2_mul_r6 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
  rw [← r2_mul_r3, ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
private lemma r3_mul_r6 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
  rw [← r2_mul_r3]; calc Real.sqrt 3 * (Real.sqrt 2 * Real.sqrt 3) = Real.sqrt 3 * Real.sqrt 3 * Real.sqrt 2 := by ring
    _ = 3 * Real.sqrt 2 := by rw [Real.mul_self_sqrt (by norm_num)]
private lemma lbC_mul_lbS : lbC * lbS = 1 := by
  dsimp [lbC, lbS]; nlinarith [Real.sq_sqrt (show (0 : ℝ) <= 6 by norm_num), Real.sq_sqrt (show (0 : ℝ) <= 2 by norm_num)]
private lemma lbC_sq_add_lbS_sq : lbC ^ 2 + lbS ^ 2 = 4 := by
  dsimp [lbC, lbS]; nlinarith [Real.sq_sqrt (show (0 : ℝ) <= 6 by norm_num), Real.sq_sqrt (show (0 : ℝ) <= 2 by norm_num)]
private lemma lbC_sub_lbS : lbC - lbS = Real.sqrt 2 := by dsimp [lbC, lbS]; ring
private lemma lbC_add_lbS : lbC + lbS = Real.sqrt 6 := by dsimp [lbC, lbS]; ring
private lemma lbS_pos : 0 < lbS := by
  dsimp [lbS]; have : Real.sqrt 2 < Real.sqrt 6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num); linarith
private lemma lbC_pos : 0 < lbC := by
  dsimp [lbC]; positivity
private lemma lbC_gt_r2 : Real.sqrt 2 < lbC := by linarith [lbC_sub_lbS, lbS_pos]
private lemma lbS_lt_055 : lbS < 11 / 20 := by
  have hsq : lbS ^ 2 < (11 / 20 : ℝ) ^ 2 := by
    have h1 : lbS ^ 2 = 2 - Real.sqrt 3 := by
      dsimp [lbS]; nlinarith [Real.sq_sqrt (show (0 : ℝ) <= 6 by norm_num), Real.sq_sqrt (show (0 : ℝ) <= 2 by norm_num), r2_mul_r6]
    have h2 : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  nlinarith [lbS_pos]
private lemma lbC_gt_19 : (19 / 10 : ℝ) < lbC := by
  have h1 : lbC ^ 2 = 2 + Real.sqrt 3 := by
    dsimp [lbC]; nlinarith [Real.sq_sqrt (show (0 : ℝ) <= 6 by norm_num), Real.sq_sqrt (show (0 : ℝ) <= 2 by norm_num), r2_mul_r6]
  have h2 : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith [lbC_pos]
private lemma lbC_lt_2 : lbC < 2 := by
  have h1 : lbC ^ 2 = 2 + Real.sqrt 3 := by
    dsimp [lbC]; nlinarith [Real.sq_sqrt (show (0 : ℝ) <= 6 by norm_num), Real.sq_sqrt (show (0 : ℝ) <= 2 by norm_num), r2_mul_r6]
  have h2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith [lbC_pos]
private lemma r2_mul_lbS : Real.sqrt 2 * lbS = Real.sqrt 3 - 1 := by
  dsimp [lbS]; nlinarith [Real.sq_sqrt (show (0 : ℝ) <= 2 by norm_num), r2_mul_r6]
private lemma r2_mul_lbC : Real.sqrt 2 * lbC = Real.sqrt 3 + 1 := by
  dsimp [lbC]; nlinarith [Real.sq_sqrt (show (0 : ℝ) <= 2 by norm_num), r2_mul_r6]
private lemma r3_mul_lbS : Real.sqrt 3 * lbS = Real.sqrt 2 - lbS := by
  dsimp [lbS]; nlinarith [r2_mul_r3, r3_mul_r6]
private lemma r3_mul_lbC : Real.sqrt 3 * lbC = lbC + Real.sqrt 2 := by
  dsimp [lbC]; nlinarith [r2_mul_r3, r3_mul_r6]
abbrev LBV (is8 : Bool) (a : ℕ) :=
  Fin 6 ⊕ Fin (if is8 then 2 else 1) ⊕ (Fin a × Fin 3) ⊕ (Fin a × Fin 3) ⊕ (Fin a × Fin a)
private abbrev lI {is8 : Bool} {a : ℕ} (x : Fin (if is8 then 2 else 1)) : LBV is8 a := Sum.inr (Sum.inl x)
private abbrev lR {is8 : Bool} {a : ℕ} (x : Fin a × Fin 3) : LBV is8 a := Sum.inr (Sum.inr (Sum.inl x))
private abbrev lT {is8 : Bool} {a : ℕ} (x : Fin a × Fin 3) : LBV is8 a := Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))
private abbrev lG {is8 : Bool} {a : ℕ} (x : Fin a × Fin a) : LBV is8 a := Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))
private noncomputable def lbUtop (is8 : Bool) : ℝ := if is8 then Real.sqrt 3 + 1 else 3
private noncomputable def lbUbot (is8 : Bool) (a : ℕ) : ℝ :=
  (if is8 then Real.sqrt 3 + 1 else 2 * Real.sqrt 3) + (Real.sqrt 3 - 1) * (a : ℝ)
private noncomputable def lbWR_BR (is8 : Bool) (a : ℕ) : ℝ :=
  (if is8 then (Real.sqrt 3 + 1) * lbC else 0) + lbUbot is8 a * lbS
private noncomputable def lbWR_TR (is8 : Bool) : ℝ := lbUtop is8 * Real.sqrt 6
private lemma lbUtop_pos (is8 : Bool) : 0 < lbUtop is8 := by
  cases is8 <;> dsimp [lbUtop] <;> positivity
private lemma lbUbot_pos (is8 : Bool) (a : ℕ) : 0 < lbUbot is8 a := by
  have hr3 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha : (0 : ℝ) <= a := Nat.cast_nonneg _
  cases is8 <;> dsimp [lbUbot] <;> nlinarith
private lemma lbWR_BR_pos (is8 : Bool) (a : ℕ) : 0 < lbWR_BR is8 a := by
  have h1 := lbUbot_pos is8 a; have h2 := lbS_pos; have h3 := lbC_pos
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  cases is8 <;> dsimp [lbWR_BR] <;> nlinarith
private lemma lbWR_TR_pos (is8 : Bool) : 0 < lbWR_TR is8 :=
  mul_pos (lbUtop_pos is8) (Real.sqrt_pos.mpr (by norm_num))
private noncomputable def LBpos {is8 : Bool} {a : ℕ} : LBV is8 a -> Fin 2 -> ℝ
  | Sum.inl b, k =>
      match b.1 with
      | 0 => 1
      | 1 => if k = 0 then 1 + 2 * lbC else 1
      | 2 => if k = 0 then 1 else 1 + 2 * lbC
      | 3 => if k = 0 then 1 + 2 * lbC - lbS else 1 + lbC
      | 4 => if k = 0 then 1 + lbC else 1 + 2 * lbC - lbS
      | _ => 1 + 2 * lbC
  | Sum.inr (Sum.inl i), k =>
      if is8 then
        if i.1 = 0 then (if k = 0 then 1 + lbC else 1 + lbS)
        else (if k = 0 then 1 + lbS else 1 + lbC)
      else 1 + Real.sqrt 2
  | Sum.inr (Sum.inr (Sum.inl (i, r))), k =>
      match r.1 with
      | 0 => if k = 0 then 1 + 2 * lbC + 2 * ((i.1 : ℝ) + 1) else 1
      | 1 => if k = 0 then 1 + 2 * lbC - lbS + 2 * ((i.1 : ℝ) + 1) else 1 + lbC
      | _ => if k = 0 then 1 + 2 * lbC + 2 * ((i.1 : ℝ) + 1) else 1 + 2 * lbC
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, r)))), k =>
      match r.1 with
      | 0 => if k = 0 then 1 else 1 + 2 * lbC + 2 * ((j.1 : ℝ) + 1)
      | 1 => if k = 0 then 1 + lbC else 1 + 2 * lbC - lbS + 2 * ((j.1 : ℝ) + 1)
      | _ => if k = 0 then 1 + 2 * lbC else 1 + 2 * lbC + 2 * ((j.1 : ℝ) + 1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))), k =>
      if k = 0 then 1 + 2 * lbC + 2 * ((i.1 : ℝ) + 1) else 1 + 2 * lbC + 2 * ((j.1 : ℝ) + 1)
private def LBswap {is8 : Bool} {a : ℕ} : LBV is8 a ≃ LBV is8 a where
  toFun
    | Sum.inl b => Sum.inl (match b.1 with
        | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨1, by omega⟩
        | 3 => ⟨4, by omega⟩ | 4 => ⟨3, by omega⟩ | _ => ⟨5, by omega⟩)
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (if h : is8 then ⟨1 - i.1, by simp only [h, ↓reduceIte]; omega⟩ else ⟨0, by simp [h]⟩))
    | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => Sum.inr (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, i))))
  invFun
    | Sum.inl b => Sum.inl (match b.1 with
        | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨1, by omega⟩
        | 3 => ⟨4, by omega⟩ | 4 => ⟨3, by omega⟩ | _ => ⟨5, by omega⟩)
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (if h : is8 then ⟨1 - i.1, by simp only [h, ↓reduceIte]; omega⟩ else ⟨0, by simp [h]⟩))
    | Sum.inr (Sum.inr (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => Sum.inr (Sum.inr (Sum.inl p))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) => Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, i))))
  left_inv u := by
    rcases u with b | i | p | p | ⟨i, j⟩ <;> try rfl
    . fin_cases b <;> rfl
    . cases is8 <;> fin_cases i <;> rfl
  right_inv u := by
    rcases u with b | i | p | p | ⟨i, j⟩ <;> try rfl
    . fin_cases b <;> rfl
    . cases is8 <;> fin_cases i <;> rfl
private noncomputable def LBwL {is8 : Bool} {a : ℕ} : LBV is8 a -> ℝ
  | Sum.inl b => match b.1 with
      | 0 => if is8 then (Real.sqrt 3 + 1) * Real.sqrt 6 else Real.sqrt 6
      | 2 => (if is8 then (Real.sqrt 3 + 1) * lbS else 0) + lbUbot is8 a * lbC
      | _ => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, r)))) => if r.1 = 0 then lbC else 0
  | _ => 0
private noncomputable def LBwR {is8 : Bool} {a : ℕ} : LBV is8 a -> ℝ
  | Sum.inl b => if a = 0 then (match b.1 with | 1 => lbWR_BR is8 0 | 5 => lbWR_TR is8 | _ => 0) else 0
  | Sum.inr (Sum.inr (Sum.inl (i, r))) =>
      if i.1 + 1 = a then (match r.1 with | 0 => lbWR_BR is8 a + (a : ℝ) * lbS | 2 => lbWR_TR is8 + (a : ℝ) * lbS | _ => 0) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, _)))) => if i.1 + 1 = a then lbC else 0
  | _ => 0
private noncomputable def LBwB {is8 : Bool} {a : ℕ} : LBV is8 a -> ℝ
  | Sum.inl b => match b.1 with
      | 0 => if is8 then (Real.sqrt 3 + 1) * Real.sqrt 6 else Real.sqrt 6
      | 1 => (if is8 then (Real.sqrt 3 + 1) * lbS else 0) + lbUbot is8 a * lbC
      | _ => 0
  | Sum.inr (Sum.inr (Sum.inl (_, r))) => if r.1 = 0 then lbC else 0
  | _ => 0
private noncomputable def LBwT {is8 : Bool} {a : ℕ} : LBV is8 a -> ℝ
  | Sum.inl b => if a = 0 then (match b.1 with | 2 => lbWR_BR is8 0 | 5 => lbWR_TR is8 | _ => 0) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, r)))) =>
      if j.1 + 1 = a then (match r.1 with | 0 => lbWR_BR is8 a + (a : ℝ) * lbS | 2 => lbWR_TR is8 + (a : ℝ) * lbS | _ => 0) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, j)))) => if j.1 + 1 = a then lbC else 0
  | _ => 0
private noncomputable def LBwBase (is8 : Bool) (a : ℕ) (b1 b2 : ℕ) : ℝ :=
  if (b1 = 3 /\ b2 = 4) \/ (b1 = 4 /\ b2 = 3) then 1 + (a : ℝ)
  else if (b1 = 3 /\ b2 = 5) \/ (b1 = 5 /\ b2 = 3) \/ (b1 = 4 /\ b2 = 5) \/ (b1 = 5 /\ b2 = 4) then lbUtop is8
  else if (b1 = 1 /\ b2 = 3) \/ (b1 = 3 /\ b2 = 1) \/ (b1 = 2 /\ b2 = 4) \/ (b1 = 4 /\ b2 = 2) then lbUbot is8 a
  else 0
private noncomputable def LBwBI (is8 : Bool) (b i : ℕ) : ℝ :=
  if is8 then
    if (b = 0 /\ (i = 0 \/ i = 1)) \/ (b = 1 /\ i = 0) \/ (b = 2 /\ i = 1) then Real.sqrt 3 + 1
    else if (b = 3 /\ i = 0) \/ (b = 4 /\ i = 1) then 1 else 0
  else
    if b = 0 then Real.sqrt 3 else if b = 3 \/ b = 4 then 1 else 0
private noncomputable def LBwP {is8 : Bool} {a : ℕ} : LBV is8 a -> LBV is8 a -> ℝ
  | Sum.inl b1, Sum.inl b2 => LBwBase is8 a b1.1 b2.1
  | Sum.inl b, Sum.inr (Sum.inl i) => LBwBI is8 b.1 i.1
  | Sum.inr (Sum.inl i), Sum.inl b => LBwBI is8 b.1 i.1
  | Sum.inr (Sum.inl i1), Sum.inr (Sum.inl i2) => if is8 /\ i1.1 ≠ i2.1 then 1 else 0
  | Sum.inl b, Sum.inr (Sum.inr (Sum.inl (i, r))) =>
      if i.1 = 0 then
        if b.1 = 1 /\ r.1 = 0 then lbWR_BR is8 a / 2
        else if b.1 = 3 /\ r.1 = 1 then (a : ℝ) * lbS
        else if b.1 = 5 /\ r.1 = 2 then lbWR_TR is8 / 2
        else 0
      else 0
  | Sum.inr (Sum.inr (Sum.inl (i, r))), Sum.inl b =>
      if i.1 = 0 then
        if b.1 = 1 /\ r.1 = 0 then lbWR_BR is8 a / 2
        else if b.1 = 3 /\ r.1 = 1 then (a : ℝ) * lbS
        else if b.1 = 5 /\ r.1 = 2 then lbWR_TR is8 / 2
        else 0
      else 0
  | Sum.inl b, Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, r)))) =>
      if j.1 = 0 then
        if b.1 = 2 /\ r.1 = 0 then lbWR_BR is8 a / 2
        else if b.1 = 4 /\ r.1 = 1 then (a : ℝ) * lbS
        else if b.1 = 5 /\ r.1 = 2 then lbWR_TR is8 / 2
        else 0
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, r)))), Sum.inl b =>
      if j.1 = 0 then
        if b.1 = 2 /\ r.1 = 0 then lbWR_BR is8 a / 2
        else if b.1 = 4 /\ r.1 = 1 then (a : ℝ) * lbS
        else if b.1 = 5 /\ r.1 = 2 then lbWR_TR is8 / 2
        else 0
      else 0
  | Sum.inr (Sum.inr (Sum.inl (i1, r1))), Sum.inr (Sum.inr (Sum.inl (i2, r2))) =>
      if i1 = i2 then (if (r1.1 = 1 /\ (r2.1 = 0 \/ r2.1 = 2)) \/ (r2.1 = 1 /\ (r1.1 = 0 \/ r1.1 = 2)) then 1 else 0)
      else if r1 = r2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1) then
        let m : ℕ := max i1.1 i2.1
        match r1.1 with
        | 0 => (lbWR_BR is8 a + (m : ℝ) * lbS) / 2
        | 1 => ((a - m : ℕ) : ℝ) * lbS
        | _ => (lbWR_TR is8 + (m : ℝ) * lbS) / 2
      else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j1, r1)))), Sum.inr (Sum.inr (Sum.inr (Sum.inl (j2, r2)))) =>
      if j1 = j2 then (if (r1.1 = 1 /\ (r2.1 = 0 \/ r2.1 = 2)) \/ (r2.1 = 1 /\ (r1.1 = 0 \/ r1.1 = 2)) then 1 else 0)
      else if r1 = r2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1) then
        let m : ℕ := max j1.1 j2.1
        match r1.1 with
        | 0 => (lbWR_BR is8 a + (m : ℝ) * lbS) / 2
        | 1 => ((a - m : ℕ) : ℝ) * lbS
        | _ => (lbWR_TR is8 + (m : ℝ) * lbS) / 2
      else 0
  | Sum.inr (Sum.inr (Sum.inl (i, r))), Sum.inr (Sum.inr (Sum.inr (Sum.inr (ig, jg)))) =>
      if r.1 = 2 /\ i = ig /\ jg.1 = 0 then lbC / 2 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (ig, jg)))), Sum.inr (Sum.inr (Sum.inl (i, r))) =>
      if r.1 = 2 /\ i = ig /\ jg.1 = 0 then lbC / 2 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, r)))), Sum.inr (Sum.inr (Sum.inr (Sum.inr (ig, jg)))) =>
      if r.1 = 2 /\ j = jg /\ ig.1 = 0 then lbC / 2 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (ig, jg)))), Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, r)))) =>
      if r.1 = 2 /\ j = jg /\ ig.1 = 0 then lbC / 2 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i1, j1)))), Sum.inr (Sum.inr (Sum.inr (Sum.inr (i2, j2)))) =>
      (if j1 = j2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1) then lbC / 2 else 0) +
      (if i1 = i2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1) then lbC / 2 else 0)
  | _, _ => 0
private lemma LBpos_swap {is8 : Bool} {a : ℕ} (u : LBV is8 a) :
    LBpos (LBswap u) 0 = LBpos u 1 /\ LBpos (LBswap u) 1 = LBpos u 0 := by
  rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩
  . fin_cases b <;> simp [LBswap, LBpos]
  . cases is8 <;> fin_cases i <;> simp [LBswap, LBpos]
  . fin_cases r <;> simp [LBswap, LBpos]
  . fin_cases r <;> simp [LBswap, LBpos]
  . simp [LBswap, LBpos]
private lemma LBwP_swap {is8 : Bool} {a : ℕ} (u v : LBV is8 a) :
    LBwP (LBswap u) (LBswap v) = LBwP u v := by
  rcases u with b1 | i1 | ⟨i1, r1⟩ | ⟨j1, r1⟩ | ⟨i1, j1⟩ <;>
    rcases v with b2 | i2 | ⟨i2, r2⟩ | ⟨j2, r2⟩ | ⟨i2, j2⟩
  all_goals try rfl
  . fin_cases b1 <;> fin_cases b2 <;> simp [LBswap, LBwP, LBwBase]
  . cases is8 <;> fin_cases b1 <;> fin_cases i2 <;> simp [LBswap, LBwP, LBwBI]
  . fin_cases b1 <;> fin_cases r2 <;> simp [LBswap, LBwP]
  . fin_cases b1 <;> fin_cases r2 <;> simp [LBswap, LBwP]
  . cases is8 <;> fin_cases i1 <;> fin_cases b2 <;> simp [LBswap, LBwP, LBwBI]
  . cases is8 <;> fin_cases i1 <;> fin_cases i2 <;> simp [LBswap, LBwP]
  . fin_cases r1 <;> fin_cases b2 <;> simp [LBswap, LBwP]
  . fin_cases r1 <;> fin_cases b2 <;> simp [LBswap, LBwP]
  . simp only [LBswap, Equiv.coe_fn_mk, LBwP]; ring
private lemma lb_strip_dist (dx _dy : ℝ) (h : (1 : ℝ) <= |dx|) :
    4 <= (2 * dx - lbS) ^ 2 + lbC ^ 2 /\ 4 <= (2 * dx + lbS) ^ 2 + lbC ^ 2 := by
  have hs := lbS_pos; have hs1 := lbS_lt_055; have hcs := lbC_sq_add_lbS_sq
  have habs : dx <= -1 \/ 1 <= dx := by rcases le_total 0 dx with h0 | h0; rw [abs_of_nonneg h0] at h; exact Or.inr h; rw [abs_of_nonpos h0] at h; exact Or.inl (by linarith)
  rcases habs with hx | hx <;> constructor <;> nlinarith
private lemma LB_bounds {is8 : Bool} {a : ℕ} (u : LBV is8 a) (k : Fin 2) :
    LBpos (is8 := is8) (a := a) u k ∈ Set.Icc 1 (2 + 2 * lbC + 2 * (a : ℝ) - 1) := by
  have hc := lbC_pos; have hc19 := lbC_gt_19; have hs := lbS_pos; have hc2 := lbC_lt_2; have hs55 := lbS_lt_055
  have hsub := lbC_sub_lbS; have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _
  rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩
  . fin_cases b <;> fin_cases k <;> simp only [LBpos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
  . cases is8 <;> fin_cases i <;> fin_cases k <;> simp only [LBpos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc, Bool.false_eq_true, Nat.one_ne_zero] <;> constructor <;> linarith
  . have hi1 : (i.1 : ℝ) + 1 <= a := by exact_mod_cast i.2
    have hi0 : (0 : ℝ) <= i.1 := Nat.cast_nonneg _
    fin_cases r <;> fin_cases k <;> simp only [LBpos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
  . have hj1 : (j.1 : ℝ) + 1 <= a := by exact_mod_cast j.2
    have hj0 : (0 : ℝ) <= j.1 := Nat.cast_nonneg _
    fin_cases r <;> fin_cases k <;> simp only [LBpos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
  . have hi1 : (i.1 : ℝ) + 1 <= a := by exact_mod_cast i.2
    have hj1 : (j.1 : ℝ) + 1 <= a := by exact_mod_cast j.2
    have hi0 : (0 : ℝ) <= i.1 := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) <= j.1 := Nat.cast_nonneg _
    fin_cases k <;> simp only [LBpos, Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Set.mem_Icc] <;> constructor <;> linarith
private lemma LB_R_vs_R (x1 x2 : ℝ) (r1 r2 : Fin 3) (hsep : x1 ≠ x2 -> 1 <= |x1 - x2|)
    (hne : x1 ≠ x2 \/ r1 ≠ r2) :
    4 <= ((if r1.1 = 1 then 2*lbC-lbS+2*x1 else 2*lbC+2*x1) -
          (if r2.1 = 1 then 2*lbC-lbS+2*x2 else 2*lbC+2*x2)) ^ 2 +
          ((if r1.1 = 0 then 0 else if r1.1 = 1 then lbC else 2*lbC) -
          (if r2.1 = 0 then 0 else if r2.1 = 1 then lbC else 2*lbC)) ^ 2 := by
  have hc19 := lbC_gt_19; have hcs := lbC_sq_add_lbS_sq
  by_cases hx : x1 = x2
  . subst hx; have hr : r1 ≠ r2 := hne.resolve_left (not_not.mpr rfl)
    fin_cases r1 <;> fin_cases r2 <;> try exact absurd rfl hr
    all_goals simp; nlinarith
  . have h1 := hsep hx
    have hsq : 1 <= (x1 - x2) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x1 - x2)]
    have hsd := lb_strip_dist (x1 - x2) 0 h1
    fin_cases r1 <;> fin_cases r2 <;> simp <;> nlinarith
private lemma LB_BR {is8 : Bool} {a : ℕ} (b : Fin 6) (i : Fin a) (r : Fin 3) :
    4 <= (LBpos (is8 := is8) (a := a) (Sum.inl b) 0 - LBpos (is8 := is8) (a := a) (lR (i, r)) 0) ^ 2 +
          (LBpos (is8 := is8) (a := a) (Sum.inl b) 1 - LBpos (is8 := is8) (a := a) (lR (i, r)) 1) ^ 2 := by
  have hc19 := lbC_gt_19; have hs55 := lbS_lt_055; have hs := lbS_pos
  have hi0 : (0 : ℝ) <= i.1 := Nat.cast_nonneg _
  have hge1 : (1 : ℝ) <= |(0 : ℝ) - ((i.1 : ℝ) + 1)| := by rw [abs_of_nonpos (by linarith)]; linarith
  fin_cases b
  . fin_cases r <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . have h := LB_R_vs_R 0 ((i.1 : ℝ) + 1) ⟨0, by omega⟩ r (fun _ => hge1) (Or.inl (by linarith))
    fin_cases r <;> simp [LBpos] at h ⊢ <;> linarith
  . fin_cases r <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . have h := LB_R_vs_R 0 ((i.1 : ℝ) + 1) ⟨1, by omega⟩ r (fun _ => hge1) (Or.inl (by linarith))
    fin_cases r <;> simp [LBpos] at h ⊢ <;> linarith
  . fin_cases r <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . have h := LB_R_vs_R 0 ((i.1 : ℝ) + 1) ⟨2, by omega⟩ r (fun _ => hge1) (Or.inl (by linarith))
    fin_cases r <;> simp [LBpos] at h ⊢ <;> linarith
private lemma LB_sep_BI {is8 : Bool} {a : ℕ} (u : Fin 6 ⊕ Fin (if is8 then 2 else 1)) (v : LBV is8 a)
    (huv : (match u with | Sum.inl b => Sum.inl b | Sum.inr i => lI i) ≠ v) :
    (4 : ℝ) <= (LBpos (is8 := is8) (a := a) (match u with | Sum.inl b => Sum.inl b | Sum.inr i => lI i) 0 - LBpos v 0) ^ 2 +
          (LBpos (is8 := is8) (a := a) (match u with | Sum.inl b => Sum.inl b | Sum.inr i => lI i) 1 - LBpos v 1) ^ 2 := by
  have hc19 := lbC_gt_19; have hs := lbS_pos; have hs55 := lbS_lt_055; have hcs := lbC_sq_add_lbS_sq; have hmul := lbC_mul_lbS
  have hsym : ∀ x y : LBV is8 a,
      (LBpos (LBswap x) 0 - LBpos (LBswap y) 0) ^ 2 + (LBpos (LBswap x) 1 - LBpos (LBswap y) 1) ^ 2 =
      (LBpos x 0 - LBpos y 0) ^ 2 + (LBpos x 1 - LBpos y 1) ^ 2 := fun x y => by
    rw [(LBpos_swap x).1, (LBpos_swap y).1, (LBpos_swap x).2, (LBpos_swap y).2]; ring
  rcases u with b1 | i1 <;> rcases v with b2 | i2 | ⟨i2, r2⟩ | ⟨j2, r2⟩ | ⟨i2, j2⟩ <;> dsimp only at huv ⊢
  . fin_cases b1 <;> fin_cases b2 <;> try exact absurd rfl huv
    all_goals simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne]; nlinarith
  . cases is8 <;> fin_cases b1 <;> fin_cases i2 <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Bool.false_eq_true, Nat.one_ne_zero] <;>
      (try rw [← lbC_sub_lbS]) <;> nlinarith
  . exact LB_BR b1 i2 r2
  . rw [← hsym]; simp only [LBswap, Equiv.coe_fn_mk]; exact LB_BR _ j2 r2
  . have hi0 : (0 : ℝ) <= i2.1 := Nat.cast_nonneg _
    fin_cases b1 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . cases is8 <;> fin_cases i1 <;> fin_cases b2 <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Bool.false_eq_true, Nat.one_ne_zero] <;>
      (try rw [← lbC_sub_lbS]) <;> nlinarith
  . cases is8 <;> fin_cases i1 <;> fin_cases i2 <;> try exact absurd rfl huv
    all_goals simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Nat.one_ne_zero]; nlinarith
  . have hi0 : (0 : ℝ) <= i2.1 := Nat.cast_nonneg _
    cases is8 <;> fin_cases i1 <;> fin_cases r2 <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Bool.false_eq_true, Nat.one_ne_zero] <;>
      (try rw [← lbC_sub_lbS]) <;> nlinarith
  . have hj0 : (0 : ℝ) <= j2.1 := Nat.cast_nonneg _
    cases is8 <;> fin_cases i1 <;> fin_cases r2 <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Bool.false_eq_true, Nat.one_ne_zero] <;>
      (try rw [← lbC_sub_lbS]) <;> nlinarith
  . have hi0 : (0 : ℝ) <= i2.1 := Nat.cast_nonneg _
    cases is8 <;> fin_cases i1 <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Bool.false_eq_true, Nat.one_ne_zero] <;>
      (try rw [← lbC_sub_lbS]) <;> nlinarith
private lemma LB_sep_rest {is8 : Bool} {a : ℕ}
    (u v : (Fin a × Fin 3) ⊕ (Fin a × Fin 3) ⊕ (Fin a × Fin a)) (huv : u ≠ v) :
    (4 : ℝ) <= (LBpos (is8 := is8) (a := a) (Sum.inr (Sum.inr u)) 0 - LBpos (is8 := is8) (a := a) (Sum.inr (Sum.inr v)) 0) ^ 2 +
          (LBpos (is8 := is8) (a := a) (Sum.inr (Sum.inr u)) 1 - LBpos (is8 := is8) (a := a) (Sum.inr (Sum.inr v)) 1) ^ 2 := by
  have hc19 := lbC_gt_19; have hs := lbS_pos; have hs55 := lbS_lt_055; have hcs := lbC_sq_add_lbS_sq
  rcases u with ⟨i1, r1⟩ | ⟨j1, r1⟩ | ⟨i1, j1⟩ <;> rcases v with ⟨i2, r2⟩ | ⟨j2, r2⟩ | ⟨i2, j2⟩
  . have hne : ((i1.1 : ℝ) + 1 ≠ (i2.1 : ℝ) + 1) \/ r1 ≠ r2 := by
      by_contra hc; push Not at hc
      have hi : i1 = i2 := Fin.ext (by have : (i1.1 : ℝ) = i2.1 := (by linarith [hc.1]); exact_mod_cast this)
      exact huv (by rw [hi, hc.2])
    have hsep : ((i1.1 : ℝ) + 1 ≠ (i2.1 : ℝ) + 1) -> 1 <= |((i1.1 : ℝ) + 1) - ((i2.1 : ℝ) + 1)| := fun h => by
      have hni : i1.1 ≠ i2.1 := fun he => h (by rw [he])
      have hsq := nat_ne_sq_ge_one hni
      have : |((i1.1 : ℝ) + 1) - ((i2.1 : ℝ) + 1)| ^ 2 = ((i1.1 : ℝ) - (i2.1 : ℝ)) ^ 2 := by rw [sq_abs]; ring
      nlinarith [abs_nonneg (((i1.1 : ℝ) + 1) - ((i2.1 : ℝ) + 1))]
    have h := LB_R_vs_R ((i1.1 : ℝ) + 1) ((i2.1 : ℝ) + 1) r1 r2 hsep hne
    fin_cases r1 <;> fin_cases r2 <;> simp [LBpos] at h ⊢ <;> linarith
  . have hi0 : (0 : ℝ) <= i1.1 := Nat.cast_nonneg _; have hj0 : (0 : ℝ) <= j2.1 := Nat.cast_nonneg _
    fin_cases r1 <;> fin_cases r2 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . have hj0 : (0 : ℝ) <= j2.1 := Nat.cast_nonneg _
    fin_cases r1 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . have hj0 : (0 : ℝ) <= j1.1 := Nat.cast_nonneg _; have hi0 : (0 : ℝ) <= i2.1 := Nat.cast_nonneg _
    fin_cases r1 <;> fin_cases r2 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . have hne : ((j1.1 : ℝ) + 1 ≠ (j2.1 : ℝ) + 1) \/ r1 ≠ r2 := by
      by_contra hc; push Not at hc
      have hj : j1 = j2 := Fin.ext (by have : (j1.1 : ℝ) = j2.1 := (by linarith [hc.1]); exact_mod_cast this)
      exact huv (by rw [hj, hc.2])
    have hsep : ((j1.1 : ℝ) + 1 ≠ (j2.1 : ℝ) + 1) -> 1 <= |((j1.1 : ℝ) + 1) - ((j2.1 : ℝ) + 1)| := fun h => by
      have hnj : j1.1 ≠ j2.1 := fun he => h (by rw [he])
      have hsq := nat_ne_sq_ge_one hnj
      have : |((j1.1 : ℝ) + 1) - ((j2.1 : ℝ) + 1)| ^ 2 = ((j1.1 : ℝ) - (j2.1 : ℝ)) ^ 2 := by rw [sq_abs]; ring
      nlinarith [abs_nonneg (((j1.1 : ℝ) + 1) - ((j2.1 : ℝ) + 1))]
    have h := LB_R_vs_R ((j1.1 : ℝ) + 1) ((j2.1 : ℝ) + 1) r1 r2 hsep hne
    fin_cases r1 <;> fin_cases r2 <;> simp [LBpos] at h ⊢ <;> linarith
  . have hi0 : (0 : ℝ) <= i2.1 := Nat.cast_nonneg _
    fin_cases r1 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . have hj0 : (0 : ℝ) <= j1.1 := Nat.cast_nonneg _
    fin_cases r2 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . have hi0 : (0 : ℝ) <= i1.1 := Nat.cast_nonneg _
    fin_cases r2 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne]
    have hne : i1.1 ≠ i2.1 \/ j1.1 ≠ j2.1 := by
      by_contra hc; push Not at hc
      exact huv (by rw [Fin.ext hc.1, Fin.ext hc.2])
    rcases hne with hi | hj
    . nlinarith [nat_ne_sq_ge_one hi, sq_nonneg ((j1.1 : ℝ) - (j2.1 : ℝ))]
    . nlinarith [nat_ne_sq_ge_one hj, sq_nonneg ((i1.1 : ℝ) - (i2.1 : ℝ))]
private lemma LB_pack {is8 : Bool} {a : ℕ} :
    (∀ u k, LBpos (is8 := is8) (a := a) u k ∈ Set.Icc 1 (2 + 2 * lbC + 2 * (a : ℝ) - 1)) /\
    ∀ u v, u ≠ v -> 4 <= (LBpos (is8 := is8) (a := a) u 0 - LBpos v 0) ^ 2 +
      (LBpos (is8 := is8) (a := a) u 1 - LBpos v 1) ^ 2 := by
  refine ⟨LB_bounds, fun u v huv => ?_⟩
  rcases u with b | i | u'
  . exact LB_sep_BI (Sum.inl b) v huv
  . exact LB_sep_BI (Sum.inr i) v huv
  . rcases v with b | i | v'
    . have h := LB_sep_BI (Sum.inl b) (Sum.inr (Sum.inr u')) huv.symm; linarith
    . have h := LB_sep_BI (Sum.inr i) (Sum.inr (Sum.inr u')) huv.symm; linarith
    . exact LB_sep_rest u' v' (fun h => huv (by rw [h]))
private lemma LB_actP {is8 : Bool} {a : ℕ} (u v : LBV is8 a) (huv : 0 < LBwP u v) :
    (LBpos u 0 - LBpos v 0) ^ 2 + (LBpos u 1 - LBpos v 1) ^ 2 = 4 := by
  have hcs := lbC_sq_add_lbS_sq; have hsub := lbC_sub_lbS; have hmul := lbC_mul_lbS
  have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases u with b1 | i1 | ⟨i1, r1⟩ | ⟨j1, r1⟩ | ⟨i1, j1⟩ <;>
    rcases v with b2 | i2 | ⟨i2, r2⟩ | ⟨j2, r2⟩ | ⟨i2, j2⟩ <;>
    dsimp only [LBwP] at huv <;> (try linarith)
  . fin_cases b1 <;> fin_cases b2 <;> dsimp [LBwBase] at huv <;> (try norm_num at huv) <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
  . cases is8 <;> fin_cases b1 <;> fin_cases i2 <;> dsimp [LBwBI] at huv <;> (try norm_num at huv) <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Bool.false_eq_true, Nat.one_ne_zero] <;> (try rw [← lbC_sub_lbS]) <;> nlinarith
  . by_cases hi0 : i2.1 = 0; swap; rw [if_neg hi0] at huv; linarith
    rw [if_pos hi0] at huv; fin_cases b1 <;> fin_cases r2 <;> dsimp at huv <;> (try norm_num at huv) <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hi0, Nat.cast_zero] <;> ring
  . by_cases hj0 : j2.1 = 0; swap; rw [if_neg hj0] at huv; linarith
    rw [if_pos hj0] at huv; fin_cases b1 <;> fin_cases r2 <;> dsimp at huv <;> (try norm_num at huv) <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hj0, Nat.cast_zero] <;> ring
  . cases is8 <;> fin_cases i1 <;> fin_cases b2 <;> dsimp [LBwBI] at huv <;> (try norm_num at huv) <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Bool.false_eq_true, Nat.one_ne_zero] <;> (try rw [← lbC_sub_lbS]) <;> nlinarith
  . cases is8 <;> fin_cases i1 <;> fin_cases i2 <;> dsimp at huv <;> (try norm_num at huv) <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, Nat.one_ne_zero] <;> nlinarith
  . by_cases hi0 : i1.1 = 0; swap; rw [if_neg hi0] at huv; linarith
    rw [if_pos hi0] at huv; fin_cases b2 <;> fin_cases r1 <;> dsimp at huv <;> (try norm_num at huv) <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hi0, Nat.cast_zero] <;> ring
  . by_cases he : i1 = i2
    . subst he; rw [if_pos rfl] at huv
      fin_cases r1 <;> fin_cases r2 <;> dsimp at huv <;> (try norm_num at huv) <;>
        simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
    . rw [if_neg he] at huv
      by_cases hc : r1 = r2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1)
      . rcases hc with ⟨rfl, h1 | h1⟩
        . have hr : (i2.1 : ℝ) = (i1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
          fin_cases r1 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hr] <;> ring
        . have hr : (i1.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
          fin_cases r1 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hr] <;> ring
      . rw [if_neg hc] at huv; linarith
  . by_cases hc : r1.1 = 2 /\ i1 = i2 /\ j2.1 = 0
    . rcases hc with ⟨hr, rfl, hj0⟩; fin_cases r1 <;> try (dsimp at hr; omega)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hj0, Nat.cast_zero]; ring
    . rw [if_neg hc] at huv; linarith
  . by_cases hj0 : j1.1 = 0; swap; rw [if_neg hj0] at huv; linarith
    rw [if_pos hj0] at huv; fin_cases b2 <;> fin_cases r1 <;> dsimp at huv <;> (try norm_num at huv) <;>
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hj0, Nat.cast_zero] <;> ring
  . by_cases he : j1 = j2
    . subst he; rw [if_pos rfl] at huv
      fin_cases r1 <;> fin_cases r2 <;> dsimp at huv <;> (try norm_num at huv) <;>
        simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] <;> nlinarith
    . rw [if_neg he] at huv
      by_cases hc : r1 = r2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1)
      . rcases hc with ⟨rfl, h1 | h1⟩
        . have hr : (j2.1 : ℝ) = (j1.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
          fin_cases r1 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hr] <;> ring
        . have hr : (j1.1 : ℝ) = (j2.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
          fin_cases r1 <;> simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hr] <;> ring
      . rw [if_neg hc] at huv; linarith
  . by_cases hc : r1.1 = 2 /\ j1 = j2 /\ i2.1 = 0
    . rcases hc with ⟨hr, rfl, hi0⟩; fin_cases r1 <;> try (dsimp at hr; omega)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hi0, Nat.cast_zero]; ring
    . rw [if_neg hc] at huv; linarith
  . by_cases hc : r2.1 = 2 /\ i2 = i1 /\ j1.1 = 0
    . rcases hc with ⟨hr, rfl, hj0⟩; fin_cases r2 <;> try (dsimp at hr; omega)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hj0, Nat.cast_zero]; ring
    . rw [if_neg hc] at huv; linarith
  . by_cases hc : r2.1 = 2 /\ j2 = j1 /\ i1.1 = 0
    . rcases hc with ⟨hr, rfl, hi0⟩; fin_cases r2 <;> try (dsimp at hr; omega)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne, hi0, Nat.cast_zero]; ring
    . rw [if_neg hc] at huv; linarith
  . simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne]
    by_cases h1 : j1 = j2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1)
    . rcases h1 with ⟨rfl, ha | ha⟩
      . have hr : (i2.1 : ℝ) = (i1.1 : ℝ) + 1 := (by exact_mod_cast ha.symm); rw [hr]; ring
      . have hr : (i1.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast ha.symm); rw [hr]; ring
    . by_cases h2 : i1 = i2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1)
      . rcases h2 with ⟨rfl, ha | ha⟩
        . have hr : (j2.1 : ℝ) = (j1.1 : ℝ) + 1 := (by exact_mod_cast ha.symm); rw [hr]; ring
        . have hr : (j1.1 : ℝ) = (j2.1 : ℝ) + 1 := (by exact_mod_cast ha.symm); rw [hr]; ring
      . rw [if_neg h1, if_neg h2] at huv; linarith
private lemma LB_eqX_base {is8 : Bool} {a : ℕ} (b : Fin 6) :
    LBwL (is8 := is8) (a := a) (Sum.inl b) - LBwR (is8 := is8) (a := a) (Sum.inl b) +
    ∑ v, LBwP (is8 := is8) (a := a) (Sum.inl b) v * (LBpos (is8 := is8) (a := a) (Sum.inl b) 0 - LBpos v 0) = 0 := by
  have hcs := lbC_sq_add_lbS_sq; have hsub := lbC_sub_lbS; have hadd := lbC_add_lbS
  have hmul := lbC_mul_lbS; have h2s := r2_mul_lbS; have h2c := r2_mul_lbC
  have h3s := r3_mul_lbS; have h3c := r3_mul_lbC; have h23 := r2_mul_r3; have h26 := r2_mul_r6; have h36 := r3_mul_r6
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hG0 : ∑ g : Fin a × Fin a, LBwP (is8 := is8) (a := a) (Sum.inl b) (lG g) *
      (LBpos (is8 := is8) (a := a) (Sum.inl b) 0 - LBpos (is8 := is8) (a := a) (lG g) 0) = 0 := by
    apply Finset.sum_eq_zero; intro g _; simp [LBwP]
  have hT0 : ∑ p : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (Sum.inl b) (lT p) *
      (LBpos (is8 := is8) (a := a) (Sum.inl b) 0 - LBpos (is8 := is8) (a := a) (lT p) 0) = 0 := by
    apply Finset.sum_eq_zero; intro ⟨j, r⟩ _
    by_cases hj0 : j.1 = 0
    . fin_cases b <;> fin_cases r <;> simp [LBwP, LBpos, hj0]
    . simp [LBwP, hj0]
  have hR : ∑ p : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (Sum.inl b) (lR p) *
      (LBpos (is8 := is8) (a := a) (Sum.inl b) 0 - LBpos (is8 := is8) (a := a) (lR p) 0) =
      if a = 0 then 0 else if b.1 = 1 then -lbWR_BR is8 a else if b.1 = 3 then -2 * (a : ℝ) * lbS else if b.1 = 5 then -lbWR_TR is8 else 0 := by
    by_cases ha0 : a = 0
    . subst ha0; rw [if_pos rfl]; apply Finset.sum_eq_zero; intro ⟨i, _⟩ _; exact Fin.elim0 i
    . rw [if_neg ha0, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, by omega⟩]
      . rw [Fin.sum_univ_three]
        fin_cases b <;> (simp [LBwP, LBpos]; try ring)
      . intro i _ hi; apply Finset.sum_eq_zero; intro r _
        have : i.1 ≠ 0 := fun h => hi (Fin.ext h); simp [LBwP, this]
      . intro h; exact mem_u h
  rw [hG0, hT0, hR, Fin.sum_univ_six]
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  cases is8
  . have h1 : ∀ f : Fin (if false = true then 2 else 1) -> ℝ, ∑ x, f x = f ⟨0, by decide⟩ := fun f => Fin.sum_univ_one (f := f)
    rw [h1]
    fin_cases b <;> (dsimp only [LBwL, LBwR, LBwP, LBwBase, LBwBI, LBpos, lbUtop, lbUbot, lbWR_BR, lbWR_TR]; norm_num)
    all_goals by_cases ha0 : a = 0
    all_goals try (subst ha0; (try simp only [↓reduceIte, Nat.cast_zero]); (try dsimp only [lbC, lbS]); (try rw [← r2_mul_r3]); ring_nf; (try simp only [h3sq]); (try ring))
    all_goals ((try simp only [ha0, ↓reduceIte]); (try dsimp only [lbC, lbS]); (try rw [← r2_mul_r3]); ring_nf; (try simp only [h3sq]); (try ring))
  . have h2 : ∀ f : Fin (if true = true then 2 else 1) -> ℝ, ∑ x, f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f => Fin.sum_univ_two (f := f)
    rw [h2]
    fin_cases b <;> (dsimp only [LBwL, LBwR, LBwP, LBwBase, LBwBI, LBpos, lbUtop, lbUbot, lbWR_BR, lbWR_TR]; norm_num)
    all_goals by_cases ha0 : a = 0
    all_goals try (subst ha0; (try simp only [↓reduceIte, Nat.cast_zero]); (try dsimp only [lbC, lbS]); (try rw [← r2_mul_r3]); ring_nf; (try simp only [h3sq]); (try ring))
    all_goals ((try simp only [ha0, ↓reduceIte]); (try dsimp only [lbC, lbS]); (try rw [← r2_mul_r3]); ring_nf; (try simp only [h3sq]); (try ring))
private lemma LB_eqX_inner {is8 : Bool} {a : ℕ} (i : Fin (if is8 then 2 else 1)) :
    LBwL (is8 := is8) (a := a) (lI i) - LBwR (is8 := is8) (a := a) (lI i) +
    ∑ v, LBwP (is8 := is8) (a := a) (lI i) v * (LBpos (is8 := is8) (a := a) (lI i) 0 - LBpos v 0) = 0 := by
  have hsub := lbC_sub_lbS; have h2s := r2_mul_lbS; have h2c := r2_mul_lbC
  have h3s := r3_mul_lbS; have h3c := r3_mul_lbC; have h23 := r2_mul_r3
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hR0 : ∑ p : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (lI i) (lR p) * (LBpos (is8 := is8) (a := a) (lI i) 0 - LBpos (is8 := is8) (a := a) (lR p) 0) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [LBwP]
  have hT0 : ∑ p : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (lI i) (lT p) * (LBpos (is8 := is8) (a := a) (lI i) 0 - LBpos (is8 := is8) (a := a) (lT p) 0) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [LBwP]
  have hG0 : ∑ p : Fin a × Fin a, LBwP (is8 := is8) (a := a) (lI i) (lG p) * (LBpos (is8 := is8) (a := a) (lI i) 0 - LBpos (is8 := is8) (a := a) (lG p) 0) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [LBwP]
  rw [hR0, hT0, hG0, Fin.sum_univ_six]
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  cases is8
  . have h1 : ∀ f : Fin (if false = true then 2 else 1) -> ℝ, ∑ x, f x = f ⟨0, by decide⟩ := fun f => Fin.sum_univ_one (f := f)
    rw [h1]; fin_cases i
    dsimp only [LBwL, LBwR, LBwP, LBwBI, LBpos]; norm_num; dsimp only [lbC, lbS]; rw [← r2_mul_r3]; ring_nf
  . have h2 : ∀ f : Fin (if true = true then 2 else 1) -> ℝ, ∑ x, f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f => Fin.sum_univ_two (f := f)
    rw [h2]; fin_cases i <;>
      (dsimp only [LBwL, LBwR, LBwP, LBwBI, LBpos]; norm_num; (try dsimp only [lbC, lbS]); (try rw [← r2_mul_r3]); ring_nf; (try simp only [h3sq]; ring))
private lemma LB_eqX_rest {is8 : Bool} {a : ℕ}
    (u : (Fin a × Fin 3) ⊕ (Fin a × Fin 3) ⊕ (Fin a × Fin a)) :
    LBwL (is8 := is8) (a := a) (Sum.inr (Sum.inr u)) - LBwR (is8 := is8) (a := a) (Sum.inr (Sum.inr u)) +
    ∑ v, LBwP (is8 := is8) (a := a) (Sum.inr (Sum.inr u)) v * (LBpos (is8 := is8) (a := a) (Sum.inr (Sum.inr u)) 0 - LBpos v 0) = 0 := by
  rcases u with ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hI0 : ∑ x : Fin (if is8 then 2 else 1), LBwP (is8 := is8) (a := a) (lR (i, r)) (lI x) *
        (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (lI x) 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [LBwP]
    have hT0 : ∑ x : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (lR (i, r)) (lT x) *
        (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (lT x) 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [LBwP]
    have hG0 : ∑ x : Fin a × Fin a, LBwP (is8 := is8) (a := a) (lR (i, r)) (lG x) *
        (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (lG x) 0) = 0 := by
      apply Finset.sum_eq_zero; intro ⟨ig, jg⟩ _
      by_cases hc : r.1 = 2 /\ i = ig /\ jg.1 = 0
      . rcases hc with ⟨hr, rfl, _⟩; fin_cases r <;> try (dsimp at hr; omega)
        simp [LBwP, LBpos]
      . simp [LBwP, hc]
    have hB : ∑ b : Fin 6, LBwP (is8 := is8) (a := a) (lR (i, r)) (Sum.inl b) *
        (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (Sum.inl b) 0) =
        if i.1 = 0 then (if r.1 = 0 then lbWR_BR is8 a else if r.1 = 1 then 2 * (a : ℝ) * lbS else lbWR_TR is8) else 0 := by
      by_cases hi0 : i.1 = 0
      . rw [if_pos hi0, Fin.sum_univ_six]; fin_cases r <;> (simp [LBwP, LBpos, hi0]; try ring)
      . rw [if_neg hi0]; apply Finset.sum_eq_zero; intro b _; simp [LBwP, hi0]
    have hR : ∑ p : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (lR (i, r)) (lR p) *
        (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (lR p) 0) =
        (if r.1 = 1 then -2 * lbS else lbS) +
        (if i.1 = 0 then 0 else if r.1 = 0 then lbWR_BR is8 a + (i.1 : ℝ) * lbS else if r.1 = 1 then 2 * ((a - i.1 : ℕ) : ℝ) * lbS else lbWR_TR is8 + (i.1 : ℝ) * lbS) -
        (if i.1 + 1 = a then 0 else if r.1 = 0 then lbWR_BR is8 a + ((i.1 : ℝ) + 1) * lbS else if r.1 = 1 then 2 * ((a - (i.1 + 1) : ℕ) : ℝ) * lbS else lbWR_TR is8 + ((i.1 : ℝ) + 1) * lbS) := by
      rw [Fintype.sum_prod_type]
      have hsame : ∑ r2 : Fin 3, LBwP (is8 := is8) (a := a) (lR (i, r)) (lR (i, r2)) *
          (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (lR (i, r2)) 0) =
          if r.1 = 1 then -2 * lbS else lbS := by
        rw [Fin.sum_univ_three]; fin_cases r <;> (simp [LBwP, LBpos]; try ring)
      have hne : ∀ i2 : Fin a, i2 ≠ i ->
          ∑ r2 : Fin 3, LBwP (is8 := is8) (a := a) (lR (i, r)) (lR (i2, r2)) *
          (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (lR (i2, r2)) 0) =
          (if i2.1 + 1 = i.1 then (if r.1 = 0 then lbWR_BR is8 a + (i.1 : ℝ) * lbS else if r.1 = 1 then 2 * ((a - i.1 : ℕ) : ℝ) * lbS else lbWR_TR is8 + (i.1 : ℝ) * lbS) else 0) -
          (if i.1 + 1 = i2.1 then (if r.1 = 0 then lbWR_BR is8 a + ((i.1 : ℝ) + 1) * lbS else if r.1 = 1 then 2 * ((a - (i.1 + 1) : ℕ) : ℝ) * lbS else lbWR_TR is8 + ((i.1 : ℝ) + 1) * lbS) else 0) := by
        intro i2 hi2; rw [Finset.sum_eq_single r]
        . dsimp only [LBwP]; rw [if_neg hi2.symm]
          by_cases h1 : i2.1 + 1 = i.1
          . have h1r : (i.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
            have hmx : max i.1 i2.1 = i.1 := by omega
            rw [if_pos ⟨rfl, Or.inr h1⟩, hmx, if_pos h1, if_neg (show ¬ (i.1 + 1 = i2.1) by omega)]
            fin_cases r <;> simp only [LBpos, Fin.isValue, ↓reduceIte, h1r, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] <;> ring
          . by_cases h2 : i.1 + 1 = i2.1
            . have h2r : (i2.1 : ℝ) = (i.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
              have hmx : max i.1 i2.1 = i.1 + 1 := by omega
              rw [if_pos ⟨rfl, Or.inl h2⟩, hmx, if_neg h1, if_pos h2]
              fin_cases r <;> simp only [LBpos, Fin.isValue, ↓reduceIte, h2r, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] <;> push_cast <;> ring
            . rw [if_neg (by tauto), if_neg h1, if_neg h2]; ring
        . intro r2 _ hr2; dsimp only [LBwP]; rw [if_neg hi2.symm, if_neg (fun h => hr2 h.1.symm)]; ring
        . intro h; exact mem_u h
      have hsplit : ∑ i2 : Fin a, ∑ r2 : Fin 3,
          LBwP (is8 := is8) (a := a) (lR (i, r)) (lR (i2, r2)) *
          (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (lR (i2, r2)) 0) =
          (∑ r2 : Fin 3, LBwP (is8 := is8) (a := a) (lR (i, r)) (lR (i, r2)) *
            (LBpos (is8 := is8) (a := a) (lR (i, r)) 0 - LBpos (is8 := is8) (a := a) (lR (i, r2)) 0)) +
          ∑ i2 ∈ Finset.univ.erase i,
            ((if i2.1 + 1 = i.1 then (if r.1 = 0 then lbWR_BR is8 a + (i.1 : ℝ) * lbS else if r.1 = 1 then 2 * ((a - i.1 : ℕ) : ℝ) * lbS else lbWR_TR is8 + (i.1 : ℝ) * lbS) else 0) -
              (if i.1 + 1 = i2.1 then (if r.1 = 0 then lbWR_BR is8 a + ((i.1 : ℝ) + 1) * lbS else if r.1 = 1 then 2 * ((a - (i.1 + 1) : ℕ) : ℝ) * lbS else lbWR_TR is8 + ((i.1 : ℝ) + 1) * lbS) else 0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
        apply Finset.sum_congr rfl; intro i2 hi2; exact hne i2 (Finset.ne_of_mem_erase hi2)
      rw [hsplit, hsame, Finset.sum_sub_distrib, add_sub_assoc]; congr 1; congr 1
      . by_cases hi0 : i.1 = 0
        . rw [if_pos hi0]; apply Finset.sum_eq_zero; intro i2 _; rw [if_neg (by omega)]
        . rw [if_neg hi0, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
          . rw [if_pos (by dsimp; omega)]
          . intro i2 _ hi2; rw [if_neg (fun h => hi2 (Fin.ext (by dsimp; omega)))]
          . intro h; exact absurd (Finset.mem_erase.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, Finset.mem_univ _⟩) h
      . by_cases hia : i.1 + 1 = a
        . rw [if_pos hia]; apply Finset.sum_eq_zero; intro i2 _; rw [if_neg (by omega)]
        . rw [if_neg hia, Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
          . rw [if_pos rfl]
          . intro i2 _ hi2; rw [if_neg (fun h => hi2 (Fin.ext (by dsimp; omega)))]
          . intro h; exact absurd (Finset.mem_erase.mpr ⟨fun he => by have := congrArg Fin.val he; dsimp at this; omega, Finset.mem_univ _⟩) h
    rw [hI0, hT0, hG0, hB, hR]; dsimp only [LBwL, LBwR]
    fin_cases r
    . by_cases hia : i.1 + 1 = a
      . simp only [hia, ↓reduceIte]; have ha1 : (a : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast hia.symm
        by_cases hi0 : i.1 = 0 <;> (simp [hi0, ha1]; try ring)
      . simp only [hia, ↓reduceIte]; by_cases hi0 : i.1 = 0 <;> (simp [hi0]; try ring)
    . by_cases hia : i.1 + 1 = a
      . simp only [hia, ↓reduceIte]
        by_cases hi0 : i.1 = 0
        . have ha1 : a = 1 := by omega
          subst ha1; simp
        . have hs1 : a - i.1 = 1 := by omega
          simp [hi0, hs1]
      . simp only [hia, ↓reduceIte]
        by_cases hi0 : i.1 = 0
        . have hs1 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (show 1 <= a by omega)
          simp [hi0, hs1]; ring
        . have hs1 : ((a - i.1 : ℕ) : ℝ) = (a : ℝ) - (i.1 : ℝ) := by exact_mod_cast Nat.cast_sub (show i.1 <= a by omega)
          have hs2 : ((a - (i.1 + 1) : ℕ) : ℝ) = (a : ℝ) - ((i.1 : ℝ) + 1) := by rw [Nat.cast_sub (show i.1 + 1 <= a by omega)]; push_cast; rfl
          simp [hi0, hs1, hs2]; ring
    . by_cases hia : i.1 + 1 = a
      . simp only [hia, ↓reduceIte]; have ha1 : (a : ℝ) = (i.1 : ℝ) + 1 := by exact_mod_cast hia.symm
        by_cases hi0 : i.1 = 0 <;> (simp [hi0, ha1]; try ring)
      . simp only [hia, ↓reduceIte]; by_cases hi0 : i.1 = 0 <;> (simp [hi0]; try ring)
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hB0 : ∑ b : Fin 6, LBwP (is8 := is8) (a := a) (lT (j, r)) (Sum.inl b) *
        (LBpos (is8 := is8) (a := a) (lT (j, r)) 0 - LBpos (is8 := is8) (a := a) (Sum.inl b) 0) = 0 := by
      apply Finset.sum_eq_zero; intro b _
      by_cases hj0 : j.1 = 0
      . fin_cases b <;> fin_cases r <;> simp [LBwP, LBpos, hj0]
      . simp [LBwP, hj0]
    have hI0 : ∑ x : Fin (if is8 then 2 else 1), LBwP (is8 := is8) (a := a) (lT (j, r)) (lI x) *
        (LBpos (is8 := is8) (a := a) (lT (j, r)) 0 - LBpos (is8 := is8) (a := a) (lI x) 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [LBwP]
    have hR0 : ∑ x : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (lT (j, r)) (lR x) *
        (LBpos (is8 := is8) (a := a) (lT (j, r)) 0 - LBpos (is8 := is8) (a := a) (lR x) 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [LBwP]
    have hT : ∑ p : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (lT (j, r)) (lT p) *
        (LBpos (is8 := is8) (a := a) (lT (j, r)) 0 - LBpos (is8 := is8) (a := a) (lT p) 0) =
        if r.1 = 0 then -lbC else if r.1 = 1 then 0 else lbC := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      . rw [Fin.sum_univ_three]; fin_cases r <;> simp [LBwP, LBpos] <;> ring
      . intro j2 _ hj2; apply Finset.sum_eq_zero; intro r2 _
        by_cases hr : r = r2
        . subst hr; fin_cases r <;> simp [LBpos]
        . dsimp only [LBwP]; rw [if_neg hj2.symm, if_neg (fun h => hr h.1)]; ring
      . intro h; exact mem_u h
    have hG : ∑ g : Fin a × Fin a, LBwP (is8 := is8) (a := a) (lT (j, r)) (lG g) *
        (LBpos (is8 := is8) (a := a) (lT (j, r)) 0 - LBpos (is8 := is8) (a := a) (lG g) 0) =
        if r.1 = 2 then -lbC else 0 := by
      by_cases hr2 : r.1 = 2
      . rw [if_pos hr2, Fintype.sum_prod_type, Finset.sum_eq_single ⟨0, Nat.zero_lt_of_lt j.2⟩]
        . rw [Finset.sum_eq_single j]
          . fin_cases r <;> first | (dsimp at hr2; omega) | simp [LBwP, LBpos]
          . intro jg _ hjg; simp [LBwP, Ne.symm hjg]
          . intro h; exact mem_u h
        . intro ig _ hig; apply Finset.sum_eq_zero; intro jg _; have : ig.1 ≠ 0 := fun h => hig (Fin.ext h); simp [LBwP, this]
        . intro h; exact mem_u h
      . rw [if_neg hr2]; apply Finset.sum_eq_zero; intro ⟨ig, jg⟩ _; simp [LBwP, hr2]
    rw [hB0, hI0, hR0, hT, hG]; dsimp only [LBwL, LBwR]; fin_cases r <;> simp
  . rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hB0 : ∑ b : Fin 6, LBwP (is8 := is8) (a := a) (lG (i, j)) (Sum.inl b) *
        (LBpos (is8 := is8) (a := a) (lG (i, j)) 0 - LBpos (is8 := is8) (a := a) (Sum.inl b) 0) = 0 := by
      apply Finset.sum_eq_zero; intro b _; simp [LBwP]
    have hI0 : ∑ x : Fin (if is8 then 2 else 1), LBwP (is8 := is8) (a := a) (lG (i, j)) (lI x) *
        (LBpos (is8 := is8) (a := a) (lG (i, j)) 0 - LBpos (is8 := is8) (a := a) (lI x) 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [LBwP]
    have hR0 : ∑ p : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (lG (i, j)) (lR p) *
        (LBpos (is8 := is8) (a := a) (lG (i, j)) 0 - LBpos (is8 := is8) (a := a) (lR p) 0) = 0 := by
      apply Finset.sum_eq_zero; intro ⟨i2, r2⟩ _
      by_cases hc : r2.1 = 2 /\ i2 = i /\ j.1 = 0
      . rcases hc with ⟨hr, rfl, _⟩; fin_cases r2 <;> first | (dsimp at hr; omega) | simp [LBwP, LBpos]
      . simp [LBwP, hc]
    have hT : ∑ p : Fin a × Fin 3, LBwP (is8 := is8) (a := a) (lG (i, j)) (lT p) *
        (LBpos (is8 := is8) (a := a) (lG (i, j)) 0 - LBpos (is8 := is8) (a := a) (lT p) 0) =
        if i.1 = 0 then lbC else 0 := by
      by_cases hi0 : i.1 = 0
      . rw [if_pos hi0, Fintype.sum_prod_type, Finset.sum_eq_single j]
        . rw [Fin.sum_univ_three]; simp [LBwP, LBpos, hi0]
        . intro j2 _ hj2; apply Finset.sum_eq_zero; intro r2 _; simp [LBwP, hj2]
        . intro h; exact mem_u h
      . rw [if_neg hi0]; apply Finset.sum_eq_zero; intro ⟨j2, r2⟩ _; simp [LBwP, hi0]
    have hG : ∑ g : Fin a × Fin a, LBwP (is8 := is8) (a := a) (lG (i, j)) (lG g) *
        (LBpos (is8 := is8) (a := a) (lG (i, j)) 0 - LBpos (is8 := is8) (a := a) (lG g) 0) =
        (if i.1 = 0 then 0 else lbC) - (if i.1 + 1 = a then 0 else lbC) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i2 : Fin a, ∑ j2 : Fin a,
          LBwP (is8 := is8) (a := a) (lG (i, j)) (lG (i2, j2)) *
          (LBpos (is8 := is8) (a := a) (lG (i, j)) 0 - LBpos (is8 := is8) (a := a) (lG (i2, j2)) 0) =
          (if i2.1 + 1 = i.1 then lbC else 0) - (if i.1 + 1 = i2.1 then lbC else 0) := by
        intro i2; rw [Finset.sum_eq_single j]
        . dsimp only [LBwP, LBpos]; simp only [Fin.isValue, ↓reduceIte]
          by_cases h1 : i2.1 + 1 = i.1
          . have hr : (i.1 : ℝ) = (i2.1 : ℝ) + 1 := (by exact_mod_cast h1.symm)
            rw [if_pos ⟨trivial, Or.inr h1⟩, if_neg (by intro h; have := congrArg Fin.val h.1; omega), if_pos h1, if_neg (by omega), hr]; ring
          . by_cases h2 : i.1 + 1 = i2.1
            . have hr : (i2.1 : ℝ) = (i.1 : ℝ) + 1 := (by exact_mod_cast h2.symm)
              rw [if_pos ⟨trivial, Or.inl h2⟩, if_neg (by intro h; have := congrArg Fin.val h.1; omega), if_neg h1, if_pos h2, hr]; ring
            . rw [if_neg (by tauto), if_neg h1, if_neg h2]
              by_cases hi : i = i2; subst hi; ring; rw [if_neg (by tauto)]; ring
        . intro j2 _ hj2; dsimp only [LBwP, LBpos]; simp only [Fin.isValue, ↓reduceIte, show j ≠ j2 from Ne.symm hj2, false_and, ↓reduceIte, zero_add]
          by_cases hi : i = i2; subst hi; ring; simp [hi]
        . intro h; exact mem_u h
      simp_rw [hinner, Finset.sum_sub_distrib]; congr 1
      . by_cases hi0 : i.1 = 0
        . rw [if_pos hi0]; apply Finset.sum_eq_zero; intro i2 _; rw [if_neg (by omega)]
        . rw [if_neg hi0, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
          . rw [if_pos (by dsimp; omega)]
          . intro i2 _ hi2; rw [if_neg (fun h => hi2 (Fin.ext (by dsimp; omega)))]
          . intro h; exact mem_u h
      . by_cases hia : i.1 + 1 = a
        . rw [if_pos hia]; apply Finset.sum_eq_zero; intro i2 _; rw [if_neg (by omega)]
        . rw [if_neg hia, Finset.sum_eq_single ⟨i.1 + 1, by omega⟩]
          . rw [if_pos rfl]
          . intro i2 _ hi2; rw [if_neg (fun h => hi2 (Fin.ext (by dsimp; omega)))]
          . intro h; exact mem_u h
    rw [hB0, hI0, hR0, hT, hG]; dsimp only [LBwL, LBwR]; split_ifs <;> ring
private lemma LB_eqX {is8 : Bool} {a : ℕ} (u : LBV is8 a) :
    LBwL u - LBwR u + ∑ v, LBwP u v * (LBpos u 0 - LBpos v 0) = 0 := by
  rcases u with b | i | p | p | p
  . exact LB_eqX_base b
  . exact LB_eqX_inner i
  . exact LB_eqX_rest (Sum.inl p)
  . exact LB_eqX_rest (Sum.inr (Sum.inl p))
  . exact LB_eqX_rest (Sum.inr (Sum.inr p))
private lemma LB_ker_outer {is8 : Bool} {a : ℕ} (v : LBV is8 a -> Fin 2 -> ℝ)
    (hvL : ∀ i, 0 < LBwL i -> v i 0 = 0) (hvR : ∀ i, 0 < LBwR i -> v i 0 = 0)
    (hvB : ∀ i, 0 < LBwB i -> v i 1 = 0) (hvT : ∀ i, 0 < LBwT i -> v i 1 = 0)
    (hvP : ∀ i j, 0 < LBwP i j -> (LBpos i 0 - LBpos j 0) * (v i 0 - v j 0) + (LBpos i 1 - LBpos j 1) * (v i 1 - v j 1) = 0) :
    (∀ i j : Fin a, v (lG (i, j)) 0 = 0 /\ v (lG (i, j)) 1 = 0) /\
    (∀ i : Fin a, v (lR (i, ⟨0, by omega⟩)) 0 = 0 /\ v (lR (i, ⟨0, by omega⟩)) 1 = 0 /\ v (lR (i, ⟨2, by omega⟩)) 0 = 0 /\ v (lR (i, ⟨2, by omega⟩)) 1 = 0) /\
    (∀ i : Fin a, v (lR (i, ⟨1, by omega⟩)) 0 = 0 /\ v (lR (i, ⟨1, by omega⟩)) 1 = 0) /\
    (∀ j : Fin a, v (lT (j, ⟨0, by omega⟩)) 0 = 0 /\ v (lT (j, ⟨0, by omega⟩)) 1 = 0 /\ v (lT (j, ⟨2, by omega⟩)) 0 = 0 /\ v (lT (j, ⟨2, by omega⟩)) 1 = 0) /\
    (∀ j : Fin a, v (lT (j, ⟨1, by omega⟩)) 0 = 0 /\ v (lT (j, ⟨1, by omega⟩)) 1 = 0) := by
  have hc := lbC_pos; have hs := lbS_pos; have hmul := lbC_mul_lbS; have hsub := lbC_sub_lbS
  have hbr := lbWR_BR_pos is8 a; have htr := lbWR_TR_pos is8; have hut := lbUtop_pos is8; have hub := lbUbot_pos is8 a
  have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hGx : ∀ (d : ℕ) (hd : d < a) (j : Fin a), v (lG (⟨a - 1 - d, by omega⟩, j)) 0 = 0 := by
    intro d; induction d with
    | zero => intro hd j; exact hvR _ (by dsimp [LBwR]; rw [if_pos (by omega)]; exact hc)
    | succ d ih =>
      intro hd j
      have hp := hvP (lG (⟨a - 1 - (d + 1), by omega⟩, j))
        (lG (⟨a - 1 - d, by omega⟩, j))
        (by dsimp [LBwP]; rw [if_pos ⟨rfl, Or.inl (by omega)⟩]; split_ifs <;> linarith)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      have h0 := ih (by omega) j
      have hcast : ((a - 1 - d : ℕ) : ℝ) = ((a - 1 - (d + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (show a - 1 - d = a - 1 - (d + 1) + 1 by omega)
      rw [hcast, h0] at hp; linarith
  have hGy : ∀ (d : ℕ) (hd : d < a) (i : Fin a), v (lG (i, ⟨a - 1 - d, by omega⟩)) 1 = 0 := by
    intro d; induction d with
    | zero => intro hd i; exact hvT _ (by dsimp [LBwT]; rw [if_pos (by omega)]; exact hc)
    | succ d ih =>
      intro hd i
      have hp := hvP (lG (i, ⟨a - 1 - (d + 1), by omega⟩))
        (lG (i, ⟨a - 1 - d, by omega⟩))
        (by dsimp [LBwP]; rw [if_neg (by intro h; have := congrArg Fin.val h.1; omega), if_pos ⟨rfl, Or.inl (by omega)⟩]; linarith)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      have h0 := ih (by omega) i
      have hcast : ((a - 1 - d : ℕ) : ℝ) = ((a - 1 - (d + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (show a - 1 - d = a - 1 - (d + 1) + 1 by omega)
      rw [hcast, h0] at hp; linarith
  have hG0 : ∀ i j : Fin a, v (lG (i, j)) 0 = 0 /\ v (lG (i, j)) 1 = 0 := fun i j => by
    constructor
    . have heq : (⟨a - 1 - (a - 1 - i.1), by omega⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
      have h0 := hGx (a - 1 - i.1) (by omega) j; rw [heq] at h0; exact h0
    . have heq : (⟨a - 1 - (a - 1 - j.1), by omega⟩ : Fin a) = j := Fin.ext (by dsimp; omega)
      have h0 := hGy (a - 1 - j.1) (by omega) i; rw [heq] at h0; exact h0
  have hRBx : ∀ (d : ℕ) (hd : d < a), v (lR (⟨a - 1 - d, by omega⟩, ⟨0, by omega⟩)) 0 = 0 := by
    intro d; induction d with
    | zero => intro hd; exact hvR _ (by dsimp [LBwR]; rw [if_pos (by omega)]; simp; nlinarith [Nat.cast_nonneg (α := ℝ) a])
    | succ d ih =>
      intro hd
      have hp := hvP (lR (⟨a - 1 - (d + 1), by omega⟩, ⟨0, by omega⟩))
        (lR (⟨a - 1 - d, by omega⟩, ⟨0, by omega⟩))
        (by dsimp [LBwP]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega), if_pos ⟨rfl, Or.inl (by omega)⟩]; simp; positivity)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      have h0 := ih (by omega)
      have hcast : ((a - 1 - d : ℕ) : ℝ) = ((a - 1 - (d + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (show a - 1 - d = a - 1 - (d + 1) + 1 by omega)
      rw [hcast, h0] at hp; linarith
  have hRTx : ∀ (d : ℕ) (hd : d < a), v (lR (⟨a - 1 - d, by omega⟩, ⟨2, by omega⟩)) 0 = 0 := by
    intro d; induction d with
    | zero => intro hd; exact hvR _ (by dsimp [LBwR]; rw [if_pos (by omega)]; simp; nlinarith [Nat.cast_nonneg (α := ℝ) a])
    | succ d ih =>
      intro hd
      have hp := hvP (lR (⟨a - 1 - (d + 1), by omega⟩, ⟨2, by omega⟩))
        (lR (⟨a - 1 - d, by omega⟩, ⟨2, by omega⟩))
        (by dsimp [LBwP]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega), if_pos ⟨rfl, Or.inl (by omega)⟩]; simp; positivity)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      have h0 := ih (by omega)
      have hcast : ((a - 1 - d : ℕ) : ℝ) = ((a - 1 - (d + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (show a - 1 - d = a - 1 - (d + 1) + 1 by omega)
      rw [hcast, h0] at hp; linarith
  have hR02 : ∀ i : Fin a,
      v (lR (i, ⟨0, by omega⟩)) 0 = 0 /\ v (lR (i, ⟨0, by omega⟩)) 1 = 0 /\
      v (lR (i, ⟨2, by omega⟩)) 0 = 0 /\ v (lR (i, ⟨2, by omega⟩)) 1 = 0 := fun i => by
    have heq : (⟨a - 1 - (a - 1 - i.1), by omega⟩ : Fin a) = i := Fin.ext (by dsimp; omega)
    have hx0 := hRBx (a - 1 - i.1) (by omega); rw [heq] at hx0
    have hx2 := hRTx (a - 1 - i.1) (by omega); rw [heq] at hx2
    have hy0 : v (lR (i, ⟨0, by omega⟩)) 1 = 0 := hvB _ (by simp only [LBwB, ↓reduceIte]; exact hc)
    have hy2 : v (lR (i, ⟨2, by omega⟩)) 1 = 0 := by
      have hp := hvP (lR (i, ⟨2, by omega⟩)) (lG (i, ⟨0, Nat.zero_lt_of_lt i.2⟩))
        (by dsimp [LBwP]; rw [if_pos ⟨rfl, rfl, rfl⟩]; linarith)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      rw [(hG0 i ⟨0, Nat.zero_lt_of_lt i.2⟩).2, hx2, (hG0 i ⟨0, Nat.zero_lt_of_lt i.2⟩).1] at hp; ring_nf at hp; linarith
    exact ⟨hx0, hy0, hx2, hy2⟩
  have hTLby : ∀ (d : ℕ) (hd : d < a), v (lT (⟨a - 1 - d, by omega⟩, ⟨0, by omega⟩)) 1 = 0 := by
    intro d; induction d with
    | zero => intro hd; exact hvT _ (by dsimp [LBwT]; rw [if_pos (by omega)]; simp; nlinarith [Nat.cast_nonneg (α := ℝ) a])
    | succ d ih =>
      intro hd
      have hp := hvP (lT (⟨a - 1 - (d + 1), by omega⟩, ⟨0, by omega⟩))
        (lT (⟨a - 1 - d, by omega⟩, ⟨0, by omega⟩))
        (by dsimp [LBwP]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega), if_pos ⟨rfl, Or.inl (by omega)⟩]; simp; positivity)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      have h0 := ih (by omega)
      have hcast : ((a - 1 - d : ℕ) : ℝ) = ((a - 1 - (d + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (show a - 1 - d = a - 1 - (d + 1) + 1 by omega)
      rw [hcast, h0] at hp; linarith
  have hTRty : ∀ (d : ℕ) (hd : d < a), v (lT (⟨a - 1 - d, by omega⟩, ⟨2, by omega⟩)) 1 = 0 := by
    intro d; induction d with
    | zero => intro hd; exact hvT _ (by dsimp [LBwT]; rw [if_pos (by omega)]; simp; nlinarith [Nat.cast_nonneg (α := ℝ) a])
    | succ d ih =>
      intro hd
      have hp := hvP (lT (⟨a - 1 - (d + 1), by omega⟩, ⟨2, by omega⟩))
        (lT (⟨a - 1 - d, by omega⟩, ⟨2, by omega⟩))
        (by dsimp [LBwP]; rw [if_neg (by intro h; have := congrArg Fin.val h; dsimp at this; omega), if_pos ⟨rfl, Or.inl (by omega)⟩]; simp; positivity)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      have h0 := ih (by omega)
      have hcast : ((a - 1 - d : ℕ) : ℝ) = ((a - 1 - (d + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (show a - 1 - d = a - 1 - (d + 1) + 1 by omega)
      rw [hcast, h0] at hp; linarith
  have hT02 : ∀ j : Fin a,
      v (lT (j, ⟨0, by omega⟩)) 0 = 0 /\ v (lT (j, ⟨0, by omega⟩)) 1 = 0 /\
      v (lT (j, ⟨2, by omega⟩)) 0 = 0 /\ v (lT (j, ⟨2, by omega⟩)) 1 = 0 := fun j => by
    have heq : (⟨a - 1 - (a - 1 - j.1), by omega⟩ : Fin a) = j := Fin.ext (by dsimp; omega)
    have hy0 := hTLby (a - 1 - j.1) (by omega); rw [heq] at hy0
    have hy2 := hTRty (a - 1 - j.1) (by omega); rw [heq] at hy2
    have hx0 : v (lT (j, ⟨0, by omega⟩)) 0 = 0 := hvL _ (by simp only [LBwL, ↓reduceIte]; exact hc)
    have hx2 : v (lT (j, ⟨2, by omega⟩)) 0 = 0 := by
      have hp := hvP (lT (j, ⟨2, by omega⟩)) (lG (⟨0, Nat.zero_lt_of_lt j.2⟩, j))
        (by dsimp [LBwP]; rw [if_pos ⟨rfl, rfl, rfl⟩]; linarith)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      rw [(hG0 ⟨0, Nat.zero_lt_of_lt j.2⟩ j).1, hy2, (hG0 ⟨0, Nat.zero_lt_of_lt j.2⟩ j).2] at hp; ring_nf at hp; linarith
    exact ⟨hx0, hy0, hx2, hy2⟩
  have hRM : ∀ i : Fin a, v (lR (i, ⟨1, by omega⟩)) 0 = 0 /\ v (lR (i, ⟨1, by omega⟩)) 1 = 0 := fun i => by
    have hp0 := hvP (lR (i, ⟨1, by omega⟩)) (lR (i, ⟨0, by omega⟩))
      (by simp [LBwP])
    have hp2 := hvP (lR (i, ⟨1, by omega⟩)) (lR (i, ⟨2, by omega⟩))
      (by simp [LBwP])
    simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp0 hp2
    rw [(hR02 i).1, (hR02 i).2.1] at hp0; rw [(hR02 i).2.2.1, (hR02 i).2.2.2] at hp2
    exact ⟨by nlinarith only [hp0, hp2, hc, hs], by nlinarith only [hp0, hp2, hc, hs]⟩
  have hTM : ∀ j : Fin a, v (lT (j, ⟨1, by omega⟩)) 0 = 0 /\ v (lT (j, ⟨1, by omega⟩)) 1 = 0 := fun j => by
    have hp0 := hvP (lT (j, ⟨1, by omega⟩)) (lT (j, ⟨0, by omega⟩))
      (by simp [LBwP])
    have hp2 := hvP (lT (j, ⟨1, by omega⟩)) (lT (j, ⟨2, by omega⟩))
      (by simp [LBwP])
    simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp0 hp2
    rw [(hT02 j).1, (hT02 j).2.1] at hp0; rw [(hT02 j).2.2.1, (hT02 j).2.2.2] at hp2
    exact ⟨by nlinarith only [hp0, hp2, hc, hs], by nlinarith only [hp0, hp2, hc, hs]⟩
  exact ⟨hG0, hR02, hRM, hT02, hTM⟩
private lemma LB_ker {is8 : Bool} {a : ℕ} (v : LBV is8 a -> Fin 2 -> ℝ)
    (hvL : ∀ i, 0 < LBwL i -> v i 0 = 0) (hvR : ∀ i, 0 < LBwR i -> v i 0 = 0)
    (hvB : ∀ i, 0 < LBwB i -> v i 1 = 0) (hvT : ∀ i, 0 < LBwT i -> v i 1 = 0)
    (hvP : ∀ i j, 0 < LBwP i j -> (LBpos i 0 - LBpos j 0) * (v i 0 - v j 0) + (LBpos i 1 - LBpos j 1) * (v i 1 - v j 1) = 0) :
    ∀ u k, v u k = 0 := by
  have ⟨hG0, hR02, hRM, hT02, hTM⟩ := LB_ker_outer v hvL hvR hvB hvT hvP
  have hc := lbC_pos; have hs := lbS_pos; have hsub := lbC_sub_lbS
  have hbr := lbWR_BR_pos is8 a; have htr := lbWR_TR_pos is8; have hut := lbUtop_pos is8; have hub := lbUbot_pos is8 a
  have hr2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hC0x : v (Sum.inl ⟨0, by omega⟩) 0 = 0 := hvL _ (by dsimp [LBwL]; cases is8 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> positivity)
  have hC0y : v (Sum.inl ⟨0, by omega⟩) 1 = 0 := hvB _ (by dsimp [LBwB]; cases is8 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> positivity)
  have hBRy : v (Sum.inl ⟨1, by omega⟩) 1 = 0 := hvB _ (by dsimp [LBwB]; cases is8 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith)
  have hTLx : v (Sum.inl ⟨2, by omega⟩) 0 = 0 := hvL _ (by dsimp [LBwL]; cases is8 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith)
  have hBRx : v (Sum.inl ⟨1, by omega⟩) 0 = 0 := by
    by_cases ha0 : a = 0
    . subst ha0; exact hvR _ (by simp [LBwR]; exact hbr)
    . have hp := hvP (Sum.inl ⟨1, by omega⟩) (lR (⟨0, by omega⟩, ⟨0, by omega⟩))
        (by simp [LBwP]; linarith)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      rw [(hR02 ⟨0, by omega⟩).1, hBRy, (hR02 ⟨0, by omega⟩).2.1] at hp; ring_nf at hp; linarith
  have hTLy : v (Sum.inl ⟨2, by omega⟩) 1 = 0 := by
    by_cases ha0 : a = 0
    . subst ha0; exact hvT _ (by simp [LBwT]; exact hbr)
    . have hp := hvP (Sum.inl ⟨2, by omega⟩) (lT (⟨0, by omega⟩, ⟨0, by omega⟩))
        (by simp [LBwP]; linarith)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      rw [(hT02 ⟨0, by omega⟩).2.1, hTLx, (hT02 ⟨0, by omega⟩).1] at hp; ring_nf at hp; linarith
  have hTRx : v (Sum.inl ⟨5, by omega⟩) 0 = 0 := by
    by_cases ha0 : a = 0
    . subst ha0; exact hvR _ (by simp [LBwR]; exact htr)
    . have hp := hvP (Sum.inl ⟨5, by omega⟩) (lR (⟨0, by omega⟩, ⟨2, by omega⟩))
        (by simp [LBwP]; linarith)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      rw [(hR02 ⟨0, by omega⟩).2.2.1, (hR02 ⟨0, by omega⟩).2.2.2] at hp; ring_nf at hp; linarith
  have hTRy : v (Sum.inl ⟨5, by omega⟩) 1 = 0 := by
    by_cases ha0 : a = 0
    . subst ha0; exact hvT _ (by simp [LBwT]; exact htr)
    . have hp := hvP (Sum.inl ⟨5, by omega⟩) (lT (⟨0, by omega⟩, ⟨2, by omega⟩))
        (by simp [LBwP]; linarith)
      simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp
      rw [(hT02 ⟨0, by omega⟩).2.2.1, (hT02 ⟨0, by omega⟩).2.2.2] at hp; ring_nf at hp; linarith
  have hMR : v (Sum.inl ⟨3, by omega⟩) 0 = 0 /\ v (Sum.inl ⟨3, by omega⟩) 1 = 0 := by
    have hp1 := hvP (Sum.inl ⟨3, by omega⟩) (Sum.inl ⟨1, by omega⟩) (by simp [LBwP, LBwBase]; exact hub)
    have hp5 := hvP (Sum.inl ⟨3, by omega⟩) (Sum.inl ⟨5, by omega⟩) (by simp [LBwP, LBwBase]; exact hut)
    simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp1 hp5
    rw [hBRx, hBRy] at hp1; rw [hTRx, hTRy] at hp5; exact ⟨by nlinarith only [hp1, hp5, hc, hs], by nlinarith only [hp1, hp5, hc, hs]⟩
  have hMT : v (Sum.inl ⟨4, by omega⟩) 0 = 0 /\ v (Sum.inl ⟨4, by omega⟩) 1 = 0 := by
    have hp2 := hvP (Sum.inl ⟨4, by omega⟩) (Sum.inl ⟨2, by omega⟩) (by simp [LBwP, LBwBase]; exact hub)
    have hp5 := hvP (Sum.inl ⟨4, by omega⟩) (Sum.inl ⟨5, by omega⟩) (by simp [LBwP, LBwBase]; exact hut)
    simp only [LBpos, Fin.isValue, ↓reduceIte, fin2_ne] at hp2 hp5
    rw [hTLx, hTLy] at hp2; rw [hTRx, hTRy] at hp5; exact ⟨by nlinarith only [hp2, hp5, hc, hs], by nlinarith only [hp2, hp5, hc, hs]⟩
  intro u k
  rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩
  . fin_cases b <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    . exact hC0x
    . exact hC0y
    . exact hBRx
    . exact hBRy
    . exact hTLx
    . exact hTLy
    . exact hMR.1
    . exact hMR.2
    . exact hMT.1
    . exact hMT.2
    . exact hTRx
    . exact hTRy
  . cases is8
    . fin_cases i
      have hp0 := hvP (Sum.inr (Sum.inl ⟨0, by decide⟩)) (Sum.inl ⟨0, by omega⟩) (by simp [LBwP, LBwBI])
      have hp3 := hvP (Sum.inr (Sum.inl ⟨0, by decide⟩)) (Sum.inl ⟨3, by omega⟩) (by simp [LBwP, LBwBI])
      rw [hC0x, hC0y] at hp0; rw [hMR.1, hMR.2] at hp3
      simp only [LBpos, Fin.zero_eta, Fin.isValue, ↓reduceIte, fin2_ne, Bool.false_eq_true] at hp0 hp3
      have hxy : v (Sum.inr (Sum.inl 0)) 0 + v (Sum.inr (Sum.inl 0)) 1 = 0 := by nlinarith only [hp0, hr2]
      have hvx : v (Sum.inr (Sum.inl 0)) 0 = 0 := by nlinarith only [show -Real.sqrt 2 * v (Sum.inr (Sum.inl 0)) 0 = 0 by linear_combination hp3 - (Real.sqrt 2 - lbC) * hxy + v (Sum.inr (Sum.inl 0)) 0 * hsub, hr2]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith
    . fin_cases i
      . have hp0 := hvP (Sum.inr (Sum.inl ⟨0, by decide⟩)) (Sum.inl ⟨0, by omega⟩) (by simp [LBwP, LBwBI]; positivity)
        have hp1 := hvP (Sum.inr (Sum.inl ⟨0, by decide⟩)) (Sum.inl ⟨1, by omega⟩) (by simp [LBwP, LBwBI]; positivity)
        rw [hC0x, hC0y] at hp0; rw [hBRx, hBRy] at hp1
        simp only [LBpos, Fin.zero_eta, Fin.isValue, ↓reduceIte, fin2_ne] at hp0 hp1
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> nlinarith only [hp0, hp1, hc, hs]
      . have hp0 := hvP (Sum.inr (Sum.inl ⟨1, by decide⟩)) (Sum.inl ⟨0, by omega⟩) (by simp [LBwP, LBwBI]; positivity)
        have hp2 := hvP (Sum.inr (Sum.inl ⟨1, by decide⟩)) (Sum.inl ⟨2, by omega⟩) (by simp [LBwP, LBwBI]; positivity)
        rw [hC0x, hC0y] at hp0; rw [hTLx, hTLy] at hp2
        simp only [LBpos, Fin.mk_one, Fin.isValue, ↓reduceIte, fin2_ne, Nat.one_ne_zero] at hp0 hp2
        fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> nlinarith only [hp0, hp2, hc, hs]
  . fin_cases r <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    . exact (hR02 i).1
    . exact (hR02 i).2.1
    . exact (hRM i).1
    . exact (hRM i).2
    . exact (hR02 i).2.2.1
    . exact (hR02 i).2.2.2
  . fin_cases r <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    . exact (hT02 j).1
    . exact (hT02 j).2.1
    . exact (hTM j).1
    . exact (hTM j).2
    . exact (hT02 j).2.2.1
    . exact (hT02 j).2.2.2
  . fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    . exact (hG0 i j).1
    . exact (hG0 i j).2
private lemma LB_wP_nn {is8 : Bool} {a : ℕ} (u v : LBV is8 a) : 0 <= LBwP u v := by
  have hc := lbC_pos; have hs := lbS_pos; have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _
  have hbr := lbWR_BR_pos is8 a; have htr := lbWR_TR_pos is8; have hut := lbUtop_pos is8; have hub := lbUbot_pos is8 a
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases u with b1 | i1 | ⟨i1, r1⟩ | ⟨j1, r1⟩ | ⟨i1, j1⟩ <;>
    rcases v with b2 | i2 | ⟨i2, r2⟩ | ⟨j2, r2⟩ | ⟨i2, j2⟩ <;> dsimp [LBwP] <;> try exact le_rfl
  . unfold LBwBase; split_ifs <;> linarith
  . cases is8 <;> simp [LBwBI] <;> split_ifs <;> positivity
  . split_ifs <;> positivity
  . split_ifs <;> positivity
  . cases is8 <;> simp [LBwBI] <;> split_ifs <;> positivity
  . by_cases h : is8 = true /\ i1.1 ≠ i2.1
    . rw [if_pos h]; norm_num
    . rw [if_neg h]
  . split_ifs <;> positivity
  . split_ifs
    . norm_num
    . exact le_rfl
    . fin_cases r1 <;> simp <;> positivity
    . exact le_rfl
  . split_ifs <;> linarith
  . split_ifs <;> positivity
  . split_ifs
    . norm_num
    . exact le_rfl
    . fin_cases r1 <;> simp <;> positivity
    . exact le_rfl
  . split_ifs <;> linarith
  . split_ifs <;> linarith
  . split_ifs <;> linarith
  . split_ifs <;> linarith
private lemma LB_wPs {is8 : Bool} {a : ℕ} (u v : LBV is8 a) : LBwP u v = LBwP v u := by
  rcases u with b1 | i1 | ⟨i1, r1⟩ | ⟨j1, r1⟩ | ⟨i1, j1⟩ <;>
    rcases v with b2 | i2 | ⟨i2, r2⟩ | ⟨j2, r2⟩ | ⟨i2, j2⟩ <;> dsimp [LBwP] <;> try rfl
  . unfold LBwBase
    have h1 : ((b1.1 = 3 /\ b2.1 = 4) \/ (b1.1 = 4 /\ b2.1 = 3)) <-> ((b2.1 = 3 /\ b1.1 = 4) \/ (b2.1 = 4 /\ b1.1 = 3)) := ⟨by omega, by omega⟩
    have h2 : ((b1.1 = 3 /\ b2.1 = 5) \/ (b1.1 = 5 /\ b2.1 = 3) \/ (b1.1 = 4 /\ b2.1 = 5) \/ (b1.1 = 5 /\ b2.1 = 4)) <->
        ((b2.1 = 3 /\ b1.1 = 5) \/ (b2.1 = 5 /\ b1.1 = 3) \/ (b2.1 = 4 /\ b1.1 = 5) \/ (b2.1 = 5 /\ b1.1 = 4)) := ⟨by omega, by omega⟩
    have h3 : ((b1.1 = 1 /\ b2.1 = 3) \/ (b1.1 = 3 /\ b2.1 = 1) \/ (b1.1 = 2 /\ b2.1 = 4) \/ (b1.1 = 4 /\ b2.1 = 2)) <->
        ((b2.1 = 1 /\ b1.1 = 3) \/ (b2.1 = 3 /\ b1.1 = 1) \/ (b2.1 = 2 /\ b1.1 = 4) \/ (b2.1 = 4 /\ b1.1 = 2)) := ⟨by omega, by omega⟩
    simp only [h1, h2, h3]
  . have h1 : (is8 /\ i1.1 ≠ i2.1) <-> (is8 /\ i2.1 ≠ i1.1) := ⟨fun ⟨a, b⟩ => ⟨a, b.symm⟩, fun ⟨a, b⟩ => ⟨a, b.symm⟩⟩
    simp only [h1]
  . by_cases hi : i1 = i2
    . subst hi; rw [if_pos rfl, if_pos rfl]
      have h1 : ((r1.1 = 1 /\ (r2.1 = 0 \/ r2.1 = 2)) \/ (r2.1 = 1 /\ (r1.1 = 0 \/ r1.1 = 2))) <->
          ((r2.1 = 1 /\ (r1.1 = 0 \/ r1.1 = 2)) \/ (r1.1 = 1 /\ (r2.1 = 0 \/ r2.1 = 2))) := or_comm
      simp only [h1]
    . rw [if_neg hi, if_neg (Ne.symm hi)]
      by_cases hc : r1 = r2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1)
      . rcases hc with ⟨rfl, h1⟩
        rw [if_pos ⟨rfl, h1⟩, if_pos ⟨rfl, h1.symm⟩, Nat.max_comm]
      . rw [if_neg hc, if_neg (fun h => hc ⟨h.1.symm, h.2.symm⟩)]
  . by_cases hj : j1 = j2
    . subst hj; rw [if_pos rfl, if_pos rfl]
      have h1 : ((r1.1 = 1 /\ (r2.1 = 0 \/ r2.1 = 2)) \/ (r2.1 = 1 /\ (r1.1 = 0 \/ r1.1 = 2))) <->
          ((r2.1 = 1 /\ (r1.1 = 0 \/ r1.1 = 2)) \/ (r1.1 = 1 /\ (r2.1 = 0 \/ r2.1 = 2))) := or_comm
      simp only [h1]
    . rw [if_neg hj, if_neg (Ne.symm hj)]
      by_cases hc : r1 = r2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1)
      . rcases hc with ⟨rfl, h1⟩
        rw [if_pos ⟨rfl, h1⟩, if_pos ⟨rfl, h1.symm⟩, Nat.max_comm]
      . rw [if_neg hc, if_neg (fun h => hc ⟨h.1.symm, h.2.symm⟩)]
  . have h1 : (j1 = j2 /\ (i1.1 + 1 = i2.1 \/ i2.1 + 1 = i1.1)) <-> (j2 = j1 /\ (i2.1 + 1 = i1.1 \/ i1.1 + 1 = i2.1)) :=
      ⟨fun ⟨x, y⟩ => ⟨x.symm, y.symm⟩, fun ⟨x, y⟩ => ⟨x.symm, y.symm⟩⟩
    have h2 : (i1 = i2 /\ (j1.1 + 1 = j2.1 \/ j2.1 + 1 = j1.1)) <-> (i2 = i1 /\ (j2.1 + 1 = j1.1 \/ j1.1 + 1 = j2.1)) :=
      ⟨fun ⟨x, y⟩ => ⟨x.symm, y.symm⟩, fun ⟨x, y⟩ => ⟨x.symm, y.symm⟩⟩
    simp only [h1, h2]
theorem rigid_LBorder (is8 : Bool) (a : ℕ) :
    HasRigid ((a + 3) * (a + 3) - if is8 then 1 else 2) := by
  have hcard : Fintype.card (LBV is8 a) = (a + 3) * (a + 3) - if is8 then 1 else 2 := by
    have hsq : (a + 3) * (a + 3) = a * a + 6 * a + 9 := by ring
    cases is8 <;> simp only [LBV, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ↓reduceIte, Bool.false_eq_true] <;> omega
  apply rigid_of_card_eq hcard
  have hc := lbC_pos; have hs := lbS_pos; have ha0 : (0 : ℝ) <= a := Nat.cast_nonneg _
  have hbr := lbWR_BR_pos is8 a; have htr := lbWR_TR_pos is8; have hut := lbUtop_pos is8; have hub := lbUbot_pos is8 a
  have hr3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hL : 2 <= 2 + 2 * lbC + 2 * (a : ℝ) := by linarith
  refine rigid_of_sfocOn hL LB_pack {
    wL := LBwL, wR := LBwR, wB := LBwB, wT := LBwT, wP := LBwP
    wL_nn := fun u => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwL] <;> try exact le_rfl
      . fin_cases b <;> simp <;> try exact le_rfl
        all_goals cases is8 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith
      . split_ifs <;> linarith
    wR_nn := fun u => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwR] <;> try exact le_rfl
      . split_ifs with ha
        . subst ha; fin_cases b <;> simp <;> try exact le_rfl
          . exact (lbWR_BR_pos is8 0).le
          . exact htr.le
        . exact le_rfl
      . split_ifs
        . fin_cases r <;> simp <;> nlinarith
        . exact le_rfl
      . split_ifs <;> linarith
    wB_nn := fun u => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwB] <;> try exact le_rfl
      . fin_cases b <;> simp <;> try exact le_rfl
        all_goals cases is8 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> nlinarith
      . split_ifs <;> linarith
    wT_nn := fun u => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwT] <;> try exact le_rfl
      . split_ifs with ha
        . subst ha; fin_cases b <;> simp <;> try exact le_rfl
          . exact (lbWR_BR_pos is8 0).le
          . exact htr.le
        . exact le_rfl
      . split_ifs
        . fin_cases r <;> simp <;> nlinarith
        . exact le_rfl
      . split_ifs <;> linarith
    wP_nn := LB_wP_nn
    wPs := LB_wPs
    wPd := fun u => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwP]
      . unfold LBwBase; split_ifs <;> first | omega | rfl
      . rw [if_neg (by simp)]
      . rw [if_pos rfl, if_neg (by omega)]
      . rw [if_pos rfl, if_neg (by omega)]
      . rw [if_neg (by omega), if_neg (by omega)]; ring
    actL := fun u hu => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwL] at hu <;> (try linarith)
      . fin_cases b <;> simp at hu <;> rfl
      . by_cases hr0 : r.1 = 0
        . fin_cases r <;> first | (dsimp at hr0; omega) | rfl
        . rw [if_neg hr0] at hu; linarith
    actR := fun u hu => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwR] at hu <;> (try linarith)
      . by_cases ha : a = 0; swap; rw [if_neg ha] at hu; linarith
        subst ha; fin_cases b <;> simp at hu <;> (simp [LBpos]; try ring)
      . by_cases hia : i.1 + 1 = a; swap; rw [if_neg hia] at hu; linarith
        rw [if_pos hia] at hu; have hr : (i.1 : ℝ) + 1 = a := (by exact_mod_cast hia)
        fin_cases r <;> simp at hu <;> (simp [LBpos, hr]; try ring)
      . by_cases hia : i.1 + 1 = a; swap; rw [if_neg hia] at hu; linarith
        have hr : (i.1 : ℝ) + 1 = a := (by exact_mod_cast hia); dsimp [LBpos]; rw [hr]; ring
    actB := fun u hu => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwB] at hu <;> (try linarith)
      . fin_cases b <;> simp at hu <;> rfl
      . by_cases hr0 : r.1 = 0
        . fin_cases r <;> first | (dsimp at hr0; omega) | rfl
        . rw [if_neg hr0] at hu; linarith
    actT := fun u hu => by
      rcases u with b | i | ⟨i, r⟩ | ⟨j, r⟩ | ⟨i, j⟩ <;> dsimp [LBwT] at hu <;> (try linarith)
      . by_cases ha : a = 0; swap; rw [if_neg ha] at hu; linarith
        subst ha; fin_cases b <;> simp at hu <;> (simp [LBpos]; try ring)
      . by_cases hja : j.1 + 1 = a; swap; rw [if_neg hja] at hu; linarith
        rw [if_pos hja] at hu; have hr : (j.1 : ℝ) + 1 = a := (by exact_mod_cast hja)
        fin_cases r <;> simp at hu <;> (simp [LBpos, hr]; try ring)
      . by_cases hja : j.1 + 1 = a; swap; rw [if_neg hja] at hu; linarith
        have hr : (j.1 : ℝ) + 1 = a := (by exact_mod_cast hja); dsimp [LBpos]; rw [hr]; ring
    actP := LB_actP
    eqX := LB_eqX
    eqY := eqY_of_equiv LBswap
      (fun u => (LBpos_swap u).1)
      (fun u => by rcases u with b | i | p | p | p <;> first | rfl | (fin_cases b <;> rfl))
      (fun u => by rcases u with b | i | p | p | p <;> first | rfl | (fin_cases b <;> rfl))
      LBwP_swap LB_eqX
    ker := LB_ker
  }
abbrev Z23 := ℤ × ℤ × ℤ × ℤ
def zeroZ : Z23 := (0, 0, 0, 0)
private abbrev z0 : Z23 := (0,0,0,0)
private abbrev z1 : Z23 := (1,0,0,0)
private abbrev zI (a : ℤ) : Z23 := (a,0,0,0)
private abbrev z2 (a b : ℤ) : Z23 := (a,b,0,0)
private abbrev z6 (b d : ℤ) : Z23 := (0,b,0,d)
def oneZ : Z23 := (1, 0, 0, 0)
def addZ (x y : Z23) : Z23 := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)
def subZ (x y : Z23) : Z23 := (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)
def negZ (x : Z23) : Z23 := (-x.1, -x.2.1, -x.2.2.1, -x.2.2.2)
def mulZ (x y : Z23) : Z23 :=
  (x.1*y.1 + 2*x.2.1*y.2.1 + 3*x.2.2.1*y.2.2.1 + 6*x.2.2.2*y.2.2.2,
   x.1*y.2.1 + x.2.1*y.1 + 3*x.2.2.1*y.2.2.2 + 3*x.2.2.2*y.2.2.1,
   x.1*y.2.2.1 + x.2.2.1*y.1 + 2*x.2.1*y.2.2.2 + 2*x.2.2.2*y.2.1,
   x.1*y.2.2.2 + x.2.2.2*y.1 + x.2.1*y.2.2.1 + x.2.2.1*y.2.1)
def lbZ (x : Z23) : ℤ :=
  x.1 * 100000 + x.2.1 * (if 0 <= x.2.1 then 141421 else 141422) +
  x.2.2.1 * (if 0 <= x.2.2.1 then 173205 else 173206) +
  x.2.2.2 * (if 0 <= x.2.2.2 then 244948 else 244949)
noncomputable def evalZ (x : Z23) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * Real.sqrt 2 + (x.2.2.1 : ℝ) * Real.sqrt 3 + (x.2.2.2 : ℝ) * (Real.sqrt 2 * Real.sqrt 3)
private lemma evalZ_zero : evalZ zeroZ = 0 := by simp [evalZ, zeroZ]
private lemma evalZ_one : evalZ oneZ = 1 := by simp [evalZ, oneZ]
private lemma evalZ_add (x y : Z23) : evalZ (addZ x y) = evalZ x + evalZ y := by
  simp only [evalZ, addZ]; push_cast; ring
private lemma evalZ_sub (x y : Z23) : evalZ (subZ x y) = evalZ x - evalZ y := by
  simp only [evalZ, subZ]; push_cast; ring
private lemma evalZ_neg (x : Z23) : evalZ (negZ x) = -evalZ x := by
  simp only [evalZ, negZ]; push_cast; ring
private lemma evalZ_mul (x y : Z23) : evalZ (mulZ x y) = evalZ x * evalZ y := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [evalZ, mulZ]; push_cast
  linear_combination
    (-(x.2.1 : ℝ) * y.2.1 - 3 * x.2.2.2 * y.2.2.2 - (x.2.1 * y.2.2.2 + x.2.2.2 * y.2.1) * Real.sqrt 3) * h2 +
    (-(x.2.2.1 : ℝ) * y.2.2.1 - (x.2.2.1 * y.2.2.2 + x.2.2.2 * y.2.2.1) * Real.sqrt 2 - x.2.2.2 * y.2.2.2 * Real.sqrt 2 ^ 2) * h3
private lemma r2_bounds : (141421 : ℝ) / 100000 < Real.sqrt 2 /\ Real.sqrt 2 < (141422 : ℝ) / 100000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
private lemma r3_bounds : (173205 : ℝ) / 100000 < Real.sqrt 3 /\ Real.sqrt 3 < (173206 : ℝ) / 100000 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
private lemma r6_bounds : (244948 : ℝ) / 100000 < Real.sqrt 2 * Real.sqrt 3 /\ Real.sqrt 2 * Real.sqrt 3 < (244949 : ℝ) / 100000 := by
  rw [r2_mul_r3]; exact ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
private lemma evalZ_ge_lbZ (x : Z23) : (lbZ x : ℝ) / 100000 <= evalZ x := by
  have h2 := r2_bounds; have h3 := r3_bounds; have h6 := r6_bounds
  simp only [lbZ, evalZ]
  have hb : (x.2.1 : ℝ) * ((if 0 <= x.2.1 then (141421 : ℤ) else 141422) : ℝ) / 100000 <= (x.2.1 : ℝ) * Real.sqrt 2 := by
    split_ifs with h
    . have : (0 : ℝ) <= x.2.1 := by exact_mod_cast h
      nlinarith only [h2.1, this]
    . have : (x.2.1 : ℝ) <= 0 := by exact_mod_cast le_of_not_ge h
      nlinarith only [h2.2, this]
  have hc : (x.2.2.1 : ℝ) * ((if 0 <= x.2.2.1 then (173205 : ℤ) else 173206) : ℝ) / 100000 <= (x.2.2.1 : ℝ) * Real.sqrt 3 := by
    split_ifs with h
    . have : (0 : ℝ) <= x.2.2.1 := by exact_mod_cast h
      nlinarith only [h3.1, this]
    . have : (x.2.2.1 : ℝ) <= 0 := by exact_mod_cast le_of_not_ge h
      nlinarith only [h3.2, this]
  have hd : (x.2.2.2 : ℝ) * ((if 0 <= x.2.2.2 then (244948 : ℤ) else 244949) : ℝ) / 100000 <= (x.2.2.2 : ℝ) * (Real.sqrt 2 * Real.sqrt 3) := by
    split_ifs with h
    . have : (0 : ℝ) <= x.2.2.2 := by exact_mod_cast h
      nlinarith only [h6.1, this]
    . have : (x.2.2.2 : ℝ) <= 0 := by exact_mod_cast le_of_not_ge h
      nlinarith only [h6.2, this]
  push_cast; linarith
private lemma evalZ_pos_of_lbZ {x : Z23} (h : 0 < lbZ x) : 0 < evalZ x := by
  have h1 := evalZ_ge_lbZ x; have h2 : (0 : ℝ) < (lbZ x : ℝ) := by exact_mod_cast h
  linarith
private lemma evalZ_nonneg_of_lbZ {x : Z23} (h : 0 <= lbZ x) : 0 <= evalZ x := by
  have h1 := evalZ_ge_lbZ x; have h2 : (0 : ℝ) <= (lbZ x : ℝ) := by exact_mod_cast h
  linarith
private lemma evalZ_ne_zero_of_lbZ {x : Z23} (h : 0 < lbZ x \/ 0 < lbZ (negZ x)) : evalZ x ≠ 0 := by
  rcases h with h | h
  . exact ne_of_gt (evalZ_pos_of_lbZ h)
  . have h1 := evalZ_pos_of_lbZ h; rw [evalZ_neg] at h1; linarith
structure Z23Cert where
  n : ℕ
  D2 : ℕ
  S : Z23
  pts : List (Z23 × Z23)
  wL : List (ℕ × Z23)
  wR : List (ℕ × Z23)
  wB : List (ℕ × Z23)
  wT : List (ℕ × Z23)
  wE : List (ℕ × ℕ × Z23)
  wit : List (ℕ × List (ℕ × Z23))
namespace Z23Cert
def pt (C : Z23Cert) (i : ℕ) : Z23 × Z23 := C.pts.getD i (zeroZ, zeroZ)
def sumWall (wl : List (ℕ × Z23)) (i : ℕ) : Z23 :=
  wl.foldl (fun acc p => if p.1 == i then addZ acc p.2 else acc) zeroZ
def sumEdge (we : List (ℕ × ℕ × Z23)) (i j : ℕ) : Z23 :=
  we.foldl (fun acc p => if (p.1 == i && p.2.1 == j) || (p.1 == j && p.2.1 == i) then addZ acc p.2.2 else acc) zeroZ
def eqXz (C : Z23Cert) (i : ℕ) : Z23 :=
  let base := mulZ (C.D2, 0, 0, 0) (subZ (sumWall C.wL i) (sumWall C.wR i))
  C.wE.foldl (fun acc e =>
    if e.1 == i then addZ acc (mulZ e.2.2 (subZ (C.pt e.1).1 (C.pt e.2.1).1))
    else if e.2.1 == i then addZ acc (mulZ e.2.2 (subZ (C.pt e.2.1).1 (C.pt e.1).1))
    else acc) base
def eqYz (C : Z23Cert) (i : ℕ) : Z23 :=
  let base := mulZ (C.D2, 0, 0, 0) (subZ (sumWall C.wB i) (sumWall C.wT i))
  C.wE.foldl (fun acc e =>
    if e.1 == i then addZ acc (mulZ e.2.2 (subZ (C.pt e.1).2 (C.pt e.2.1).2))
    else if e.2.1 == i then addZ acc (mulZ e.2.2 (subZ (C.pt e.2.1).2 (C.pt e.1).2))
    else acc) base
def kerRows (C : Z23Cert) : List (List (ℕ × Z23)) :=
  (C.wL.map fun p => [(2 * p.1, oneZ)]) ++
  (C.wR.map fun p => [(2 * p.1, oneZ)]) ++
  (C.wB.map fun p => [(2 * p.1 + 1, oneZ)]) ++
  (C.wT.map fun p => [(2 * p.1 + 1, oneZ)]) ++
  (C.wE.map fun e =>
    let dx := subZ (C.pt e.1).1 (C.pt e.2.1).1
    let dy := subZ (C.pt e.1).2 (C.pt e.2.1).2
    [(2 * e.1, dx), (2 * e.2.1, negZ dx), (2 * e.1 + 1, dy), (2 * e.2.1 + 1, negZ dy)])
def selCoeff (sel : List (Z23 × List (ℕ × Z23))) (u : ℕ) : Z23 :=
  sel.foldl (fun acc p => addZ acc (mulZ p.1 (sumWall p.2 u))) zeroZ
def checkWit (n : ℕ) (rows : List (List (ℕ × Z23))) : List ℕ -> List (ℕ × List (ℕ × Z23)) -> Bool
  | seen, [] => (List.range (2 * n)).all (fun u => seen.any (· == u))
  | seen, (t, comb) :: rest =>
      let sel := comb.map (fun p => (p.2, rows.getD p.1 []))
      decide (t < 2 * n) &&
      comb.all (fun p => decide (p.1 < rows.length)) &&
      (List.range (2 * n)).all (fun u =>
        if seen.any (· == u) then true
        else
          let v := selCoeff sel u
          if u == t then decide (0 < lbZ v) || decide (0 < lbZ (negZ v))
          else v == zeroZ) &&
      checkWit n rows (t :: seen) rest
def check (C : Z23Cert) : Bool :=
  decide (0 < C.D2) && (C.pts.length == C.n) && decide (0 <= lbZ C.S) &&
  (List.range C.n).all (fun i =>
    let p := C.pt i
    decide (0 <= lbZ p.1) && decide (0 <= lbZ (subZ C.S p.1)) &&
    decide (0 <= lbZ p.2) && decide (0 <= lbZ (subZ C.S p.2))) &&
  (List.range C.n).all (fun i =>
    (List.range C.n).all (fun j =>
      if i < j then
        let dx := subZ (C.pt i).1 (C.pt j).1
        let dy := subZ (C.pt i).2 (C.pt j).2
        let d2 := addZ (mulZ dx dx) (mulZ dy dy)
        decide (0 <= lbZ (subZ d2 (4 * (C.D2 : ℤ), 0, 0, 0)))
      else true)) &&
  C.wL.all (fun p => decide (p.1 < C.n) && decide (0 < lbZ p.2) && ((C.pt p.1).1 == zeroZ)) &&
  C.wR.all (fun p => decide (p.1 < C.n) && decide (0 < lbZ p.2) && ((C.pt p.1).1 == C.S)) &&
  C.wB.all (fun p => decide (p.1 < C.n) && decide (0 < lbZ p.2) && ((C.pt p.1).2 == zeroZ)) &&
  C.wT.all (fun p => decide (p.1 < C.n) && decide (0 < lbZ p.2) && ((C.pt p.1).2 == C.S)) &&
  C.wE.all (fun p =>
    decide (p.1 < p.2.1) && decide (p.2.1 < C.n) && decide (0 < lbZ p.2.2) &&
    let dx := subZ (C.pt p.1).1 (C.pt p.2.1).1
    let dy := subZ (C.pt p.1).2 (C.pt p.2.1).2
    addZ (mulZ dx dx) (mulZ dy dy) == (4 * (C.D2 : ℤ), 0, 0, 0)) &&
  (List.range C.n).all (fun i => (C.eqXz i == zeroZ) && (C.eqYz i == zeroZ)) &&
  checkWit C.n C.kerRows [] C.wit
private lemma foldl_addZ_eval {α : Type*} (f : α -> Z23) (l : List α) (acc : Z23) :
    evalZ (l.foldl (fun a x => addZ a (f x)) acc) = evalZ acc + (l.map (fun x => evalZ (f x))).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalZ_add]; ring
private lemma sumWall_eval (wl : List (ℕ × Z23)) (i : ℕ) :
    evalZ (sumWall wl i) = (wl.map fun p => if p.1 == i then evalZ p.2 else 0).sum := by
  unfold sumWall
  have hstep : ∀ acc, wl.foldl (fun acc p => if p.1 == i then addZ acc p.2 else acc) acc =
      wl.foldl (fun acc p => addZ acc (if p.1 == i then p.2 else zeroZ)) acc := by
    induction wl with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro acc; simp only [List.foldl_cons]; split_ifs
      . exact ih _
      . have : addZ acc zeroZ = acc := by cases acc; simp [addZ, zeroZ]
        rw [this]; exact ih _
  rw [hstep, foldl_addZ_eval, evalZ_zero, zero_add]
  congr 1; apply List.map_congr_left; intro p _; split_ifs <;> simp [evalZ_zero]
private lemma sumWall_nonneg (wl : List (ℕ × Z23)) (hall : ∀ p ∈ wl, 0 < lbZ p.2) (i : ℕ) :
    0 <= evalZ (sumWall wl i) := by
  rw [sumWall_eval]
  apply List.sum_nonneg; intro x hx; rw [List.mem_map] at hx
  rcases hx with ⟨p, hp, rfl⟩; split_ifs
  . exact le_of_lt (evalZ_pos_of_lbZ (hall p hp))
  . exact le_rfl
private lemma sumWall_pos_of_mem (wl : List (ℕ × Z23)) (hall : ∀ p ∈ wl, 0 < lbZ p.2)
    {p : ℕ × Z23} (hp : p ∈ wl) : 0 < evalZ (sumWall wl p.1) := by
  rw [sumWall_eval]
  have hmem : evalZ p.2 ∈ wl.map (fun q => if q.1 == p.1 then evalZ q.2 else 0) := by
    rw [List.mem_map]; exact ⟨p, hp, by simp⟩
  have hle : evalZ p.2 <= (wl.map fun q => if q.1 == p.1 then evalZ q.2 else 0).sum :=
    List.single_le_sum (fun x hx => by
      rw [List.mem_map] at hx; rcases hx with ⟨q, hq, rfl⟩; split_ifs
      . exact le_of_lt (evalZ_pos_of_lbZ (hall q hq))
      . exact le_rfl) _ hmem
  exact lt_of_lt_of_le (evalZ_pos_of_lbZ (hall p hp)) hle
private lemma sumWall_exists_of_pos (wl : List (ℕ × Z23)) {i : ℕ} (h : 0 < evalZ (sumWall wl i)) :
    ∃ p ∈ wl, p.1 = i := by
  by_contra hno; push Not at hno
  rw [sumWall_eval] at h
  have hz : (wl.map fun p => if p.1 == i then evalZ p.2 else 0).sum = 0 := by
    apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩; simp [hno p hp]
  linarith
private lemma sumEdge_eval (we : List (ℕ × ℕ × Z23)) (i j : ℕ) :
    evalZ (sumEdge we i j) =
      (we.map fun p => if (p.1 == i && p.2.1 == j) || (p.1 == j && p.2.1 == i) then evalZ p.2.2 else 0).sum := by
  unfold sumEdge
  have hstep : ∀ acc, we.foldl (fun acc p => if (p.1 == i && p.2.1 == j) || (p.1 == j && p.2.1 == i) then addZ acc p.2.2 else acc) acc =
      we.foldl (fun acc p => addZ acc (if (p.1 == i && p.2.1 == j) || (p.1 == j && p.2.1 == i) then p.2.2 else zeroZ)) acc := by
    induction we with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro acc; simp only [List.foldl_cons]; split_ifs
      . exact ih _
      . have : addZ acc zeroZ = acc := by cases acc; simp [addZ, zeroZ]
        rw [this]; exact ih _
  rw [hstep, foldl_addZ_eval, evalZ_zero, zero_add]
  congr 1; apply List.map_congr_left; intro p _; split_ifs <;> simp [evalZ_zero]
private lemma sumEdge_symm (we : List (ℕ × ℕ × Z23)) (i j : ℕ) :
    sumEdge we i j = sumEdge we j i := by
  unfold sumEdge
  have hstep : ∀ acc, we.foldl (fun acc p => if (p.1 == i && p.2.1 == j) || (p.1 == j && p.2.1 == i) then addZ acc p.2.2 else acc) acc =
      we.foldl (fun acc p => if (p.1 == j && p.2.1 == i) || (p.1 == i && p.2.1 == j) then addZ acc p.2.2 else acc) acc := by
    induction we with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro acc; simp only [List.foldl_cons, Bool.or_comm]
  exact hstep zeroZ
private lemma sumEdge_nonneg (we : List (ℕ × ℕ × Z23)) (hall : ∀ p ∈ we, 0 < lbZ p.2.2) (i j : ℕ) :
    0 <= evalZ (sumEdge we i j) := by
  rw [sumEdge_eval]
  apply List.sum_nonneg; intro x hx; rw [List.mem_map] at hx
  rcases hx with ⟨p, hp, rfl⟩; split_ifs
  . exact le_of_lt (evalZ_pos_of_lbZ (hall p hp))
  . exact le_rfl
private lemma sumEdge_pos_of_mem (we : List (ℕ × ℕ × Z23)) (hall : ∀ p ∈ we, 0 < lbZ p.2.2)
    {p : ℕ × ℕ × Z23} (hp : p ∈ we) : 0 < evalZ (sumEdge we p.1 p.2.1) := by
  rw [sumEdge_eval]
  have hmem : evalZ p.2.2 ∈ we.map (fun q => if (q.1 == p.1 && q.2.1 == p.2.1) || (q.1 == p.2.1 && q.2.1 == p.1) then evalZ q.2.2 else 0) := by
    rw [List.mem_map]; exact ⟨p, hp, by simp⟩
  have hle : evalZ p.2.2 <= (we.map fun q => if (q.1 == p.1 && q.2.1 == p.2.1) || (q.1 == p.2.1 && q.2.1 == p.1) then evalZ q.2.2 else 0).sum :=
    List.single_le_sum (fun x hx => by
      rw [List.mem_map] at hx; rcases hx with ⟨q, hq, rfl⟩; split_ifs
      . exact le_of_lt (evalZ_pos_of_lbZ (hall q hq))
      . exact le_rfl) _ hmem
  exact lt_of_lt_of_le (evalZ_pos_of_lbZ (hall p hp)) hle
private lemma sumEdge_exists_of_pos (we : List (ℕ × ℕ × Z23)) {i j : ℕ} (h : 0 < evalZ (sumEdge we i j)) :
    ∃ p ∈ we, (p.1 = i /\ p.2.1 = j) \/ (p.1 = j /\ p.2.1 = i) := by
  by_contra hno; push Not at hno
  rw [sumEdge_eval] at h
  have hz : (we.map fun p => if (p.1 == i && p.2.1 == j) || (p.1 == j && p.2.1 == i) then evalZ p.2.2 else 0).sum = 0 := by
    apply List.sum_eq_zero; intro x hx; rw [List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    have hc : ((p.1 == i && p.2.1 == j) || (p.1 == j && p.2.1 == i)) = false := by
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      have hnp := hno p hp
      constructor
      . by_cases h1 : p.1 = i; right; exact hnp.1 h1; left; exact h1
      . by_cases h1 : p.1 = j; right; exact hnp.2 h1; left; exact h1
    simp [hc]
  linarith
private lemma foldl_edge_eval (we : List (ℕ × ℕ × Z23)) (i : ℕ) (coord : ℕ -> Z23) (base : Z23) :
    evalZ (we.foldl (fun acc e =>
      if e.1 == i then addZ acc (mulZ e.2.2 (subZ (coord e.1) (coord e.2.1)))
      else if e.2.1 == i then addZ acc (mulZ e.2.2 (subZ (coord e.2.1) (coord e.1)))
      else acc) base) =
    evalZ base + (we.map fun e =>
      if e.1 == i then evalZ e.2.2 * (evalZ (coord e.1) - evalZ (coord e.2.1))
      else if e.2.1 == i then evalZ e.2.2 * (evalZ (coord e.2.1) - evalZ (coord e.1))
      else 0).sum := by
  induction we generalizing base with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs <;> rw [ih] <;> (try simp only [evalZ_add, evalZ_mul, evalZ_sub]) <;> ring

private lemma sumEdge_weighted_sum {n : ℕ} (we : List (ℕ × ℕ × Z23))
    (hb : ∀ e ∈ we, e.1 < e.2.1 /\ e.2.1 < n) (f : ℕ -> ℝ) (i : Fin n) :
    ∑ j : Fin n, evalZ (sumEdge we i.1 j.1) * (f i.1 - f j.1) =
      (we.map fun e =>
        if e.1 == i.1 then evalZ e.2.2 * (f e.1 - f e.2.1)
        else if e.2.1 == i.1 then evalZ e.2.2 * (f e.2.1 - f e.1)
        else 0).sum := by
  simp_rw [sumEdge_eval]
  induction we with
  | nil => simp
  | cons e es ih =>
    have ⟨he1, he2⟩ := hb e (List.mem_cons_self ..)
    simp_rw [List.map_cons, List.sum_cons, add_mul]
    rw [Finset.sum_add_distrib, ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
    congr 1
    by_cases h1 : e.1 = i.1
    . have hne : e.2.1 ≠ i.1 := by omega
      simp only [h1, beq_self_eq_true, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨e.2.1, he2⟩]
      . simp
      . intro j _ hj
        have hjn : j.1 ≠ e.2.1 := fun he => hj (Fin.ext he)
        simp [Ne.symm hjn, hne]
      . intro h; exact mem_u h
    . by_cases h2 : e.2.1 = i.1
      . simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte, h2, beq_self_eq_true]
        rw [Finset.sum_eq_single ⟨e.1, by omega⟩]
        . simp
        . intro j _ hj
          have hjn : j.1 ≠ e.1 := fun he => hj (Fin.ext he)
          simp [Ne.symm hjn]
        . intro h; exact mem_u h
      . simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        apply Finset.sum_eq_zero; intro j _
        simp
private lemma sumWall_range_dot (N : ℕ) (g : ℕ -> ℝ) (row : List (ℕ × Z23))
    (hb : ∀ p ∈ row, p.1 < N) :
    ∑ u ∈ Finset.range N, evalZ (sumWall row u) * g u = (row.map fun p => evalZ p.2 * g p.1).sum := by
  simp_rw [sumWall_eval]
  induction row with
  | nil => simp
  | cons p ps ih =>
    simp_rw [List.map_cons, List.sum_cons, add_mul]
    rw [Finset.sum_add_distrib, ih (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
    congr 1
    rw [Finset.sum_eq_single p.1]
    . simp
    . intro u _ hu; simp [Ne.symm hu]
    . intro h; exact absurd (Finset.mem_range.mpr (hb p (List.mem_cons_self ..))) h
private lemma selCoeff_range_dot (N : ℕ) (g : ℕ -> ℝ) (sel : List (Z23 × List (ℕ × Z23)))
    (h0 : ∀ x ∈ sel, ∑ u ∈ Finset.range N, evalZ (sumWall x.2 u) * g u = 0) :
    ∑ u ∈ Finset.range N, evalZ (selCoeff sel u) * g u = 0 := by
  have hev : ∀ u, evalZ (selCoeff sel u) = (sel.map fun p => evalZ p.1 * evalZ (sumWall p.2 u)).sum := fun u => by
    unfold selCoeff; rw [foldl_addZ_eval, evalZ_zero, zero_add]
    congr 1; apply List.map_congr_left; intro p _; exact evalZ_mul _ _
  simp_rw [hev]; clear hev
  induction sel with
  | nil => simp
  | cons x xs ih =>
    simp_rw [List.map_cons, List.sum_cons, add_mul]
    rw [Finset.sum_add_distrib, ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy)), add_zero]
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, h0 x (List.mem_cons_self ..), mul_zero]
private lemma checkWit_sound (n : ℕ) (rows : List (List (ℕ × Z23))) (g : ℕ -> ℝ)
    (hrows : ∀ row ∈ rows, ∑ u ∈ Finset.range (2 * n), evalZ (sumWall row u) * g u = 0)
    (wit : List (ℕ × List (ℕ × Z23))) (seen : List ℕ)
    (hseen : ∀ u ∈ seen, g u = 0)
    (hchk : checkWit n rows seen wit = true) :
    ∀ u < 2 * n, g u = 0 := by
  induction wit generalizing seen with
  | nil =>
    intro u hu
    simp only [checkWit, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq] at hchk
    rcases hchk u hu with ⟨_, hx, rfl⟩; exact hseen _ hx
  | cons step rest ih =>
    rcases step with ⟨t, comb⟩
    simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hchk
    rcases hchk with ⟨⟨⟨ht, hcomb⟩, hu_chk⟩, hrest⟩
    have hgt : g t = 0 := by
      by_cases hmem : seen.any (· == t)
      . simp only [List.any_eq_true, beq_iff_eq] at hmem; rcases hmem with ⟨_, hx, rfl⟩; exact hseen _ hx
      . let sel := comb.map (fun p => (p.2, rows.getD p.1 []))
        have hsel0 : ∀ x ∈ sel, ∑ u ∈ Finset.range (2 * n), evalZ (sumWall x.2 u) * g u = 0 := by
          intro x hx; simp only [sel, List.mem_map] at hx
          rcases hx with ⟨p, hp, rfl⟩
          have hlt := hcomb p hp
          have hget : rows.getD p.1 [] = rows[p.1] := by simp [List.getD, hlt]
          rw [hget]; exact hrows _ (List.getElem_mem hlt)
        have hsum := selCoeff_range_dot (2 * n) g sel hsel0
        rw [Finset.sum_eq_single t] at hsum
        . have htu := hu_chk t ht
          have hmf : seen.any (· == t) = false := Bool.eq_false_iff.mpr hmem
          simp only [hmf, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htu
          have hne := evalZ_ne_zero_of_lbZ htu
          exact (mul_eq_zero.mp hsum).resolve_left hne
        . intro u hu hut
          have hu' : u < 2 * n := Finset.mem_range.mp hu
          by_cases hmu : seen.any (· == u)
          . simp only [List.any_eq_true, beq_iff_eq] at hmu; rcases hmu with ⟨_, hx, rfl⟩; rw [hseen _ hx, mul_zero]
          . have htu := hu_chk u hu'
            have hmf : seen.any (· == u) = false := Bool.eq_false_iff.mpr hmu
            have hnf : (u == t) = false := beq_false_of_ne hut
            simp only [hmf, Bool.false_eq_true, ↓reduceIte, hnf, beq_iff_eq] at htu
            change evalZ (selCoeff sel u) * g u = 0
            rw [htu, evalZ_zero, zero_mul]
        . intro h; exact absurd (Finset.mem_range.mpr ht) h
    exact ih (t :: seen) (fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hmem
      . exact hgt
      . exact hseen u hmem) hrest
theorem sound (C : Z23Cert) (hchk : C.check = true) : HasRigid C.n := by
  unfold check at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, _⟩, hSnn⟩, hbox⟩, hdist⟩, hwL⟩, hwR⟩, hwB⟩, hwT⟩, hwE⟩, heq⟩, hker⟩
  let D : ℝ := Real.sqrt (C.D2 : ℝ)
  have hDr : 0 < D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)
  have hDsq : D ^ 2 = (C.D2 : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  let L : ℝ := 2 + evalZ C.S / D
  let p : Centers C.n := fun i k =>
    if k = 0 then 1 + evalZ (C.pt i.1).1 / D else 1 + evalZ (C.pt i.1).2 / D
  have hL2 : 2 <= L := by dsimp [L]; linarith [div_nonneg (evalZ_nonneg_of_lbZ hSnn) hDr.le]
  have hpack : Packing L p := by
    constructor
    . intro i k
      have hb := hbox i.1 i.2
      fin_cases k
      . simp only [p, L, Fin.zero_eta, Fin.isValue, ↓reduceIte, Set.mem_Icc]
        have hx1 := evalZ_nonneg_of_lbZ hb.1.1.1
        have hx2 := evalZ_nonneg_of_lbZ hb.1.1.2; rw [evalZ_sub] at hx2
        exact ⟨by linarith [div_nonneg hx1 hDr.le], by linarith [div_le_div_of_nonneg_right (show evalZ (C.pt i.1).1 <= evalZ C.S by linarith) hDr.le]⟩
      . simp only [p, L, Fin.mk_one, Fin.isValue, fin2_ne, ↓reduceIte, Set.mem_Icc]
        have hy1 := evalZ_nonneg_of_lbZ hb.1.2
        have hy2 := evalZ_nonneg_of_lbZ hb.2; rw [evalZ_sub] at hy2
        exact ⟨by linarith [div_nonneg hy1 hDr.le], by linarith [div_le_div_of_nonneg_right (show evalZ (C.pt i.1).2 <= evalZ C.S by linarith) hDr.le]⟩
    . intro i j hij
      rw [Fin.sum_univ_two]
      have hsub_pair : ∀ a b : Fin C.n, a.1 < b.1 -> 4 <= (p a 0 - p b 0) ^ 2 + (p a 1 - p b 1) ^ 2 := by
        intro a b hab
        have hd := hdist a.1 a.2 b.1 b.2; rw [if_pos hab, decide_eq_true_eq] at hd
        have hnn := evalZ_nonneg_of_lbZ hd
        rw [evalZ_sub, evalZ_add, evalZ_mul, evalZ_mul, evalZ_sub, evalZ_sub] at hnn
        have h4 : evalZ (4 * (C.D2 : ℤ), 0, 0, 0) = 4 * D ^ 2 := by simp only [evalZ]; push_cast; linarith
        rw [h4] at hnn
        simp only [p, Fin.isValue, ↓reduceIte, fin2_ne]
        rw [show (1 + evalZ (C.pt a.1).1 / D - (1 + evalZ (C.pt b.1).1 / D)) ^ 2 +
            (1 + evalZ (C.pt a.1).2 / D - (1 + evalZ (C.pt b.1).2 / D)) ^ 2 =
            ((evalZ (C.pt a.1).1 - evalZ (C.pt b.1).1) ^ 2 + (evalZ (C.pt a.1).2 - evalZ (C.pt b.1).2) ^ 2) / D ^ 2 by
          field_simp [hDr.ne']; ring]
        rw [le_div_iff₀ (sq_pos_of_pos hDr)]; linarith
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      . exact hsub_pair i j hlt
      . have := hsub_pair j i hgt; nlinarith
  refine ⟨L, p, hL2, hpack, sfo_rigid hpack ?_⟩
  refine {
    wL := fun i => D * evalZ (sumWall C.wL i.1)
    wR := fun i => D * evalZ (sumWall C.wR i.1)
    wB := fun i => D * evalZ (sumWall C.wB i.1)
    wT := fun i => D * evalZ (sumWall C.wT i.1)
    wP := fun i j => evalZ (sumEdge C.wE i.1 j.1)
    wL_nn := fun i => mul_nonneg hDr.le (sumWall_nonneg C.wL (fun q hq => (hwL q hq).1.2) i.1)
    wR_nn := fun i => mul_nonneg hDr.le (sumWall_nonneg C.wR (fun q hq => (hwR q hq).1.2) i.1)
    wB_nn := fun i => mul_nonneg hDr.le (sumWall_nonneg C.wB (fun q hq => (hwB q hq).1.2) i.1)
    wT_nn := fun i => mul_nonneg hDr.le (sumWall_nonneg C.wT (fun q hq => (hwT q hq).1.2) i.1)
    wP_nn := fun i j => sumEdge_nonneg C.wE (fun q hq => (hwE q hq).1.2) i.1 j.1
    wPs := fun i j => by rw [sumEdge_symm]
    wPd := fun i => by
      by_contra hne
      have hpos : 0 < evalZ (sumEdge C.wE i.1 i.1) :=
        lt_of_le_of_ne (sumEdge_nonneg C.wE (fun q hq => (hwE q hq).1.2) i.1 i.1) (Ne.symm hne)
      rcases sumEdge_exists_of_pos C.wE hpos with ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      . have := (hwE q hq).1.1.1; omega
      . have := (hwE q hq).1.1.1; omega
    actL := fun i hpos => by
      rcases sumWall_exists_of_pos C.wL (pos_of_mul_pos_right hpos hDr.le) with ⟨q, hq, hqi⟩
      have h0 := (hwL q hq).2; rw [hqi] at h0; simp [p, h0, evalZ_zero]
    actR := fun i hpos => by
      rcases sumWall_exists_of_pos C.wR (pos_of_mul_pos_right hpos hDr.le) with ⟨q, hq, hqi⟩
      have h0 := (hwR q hq).2; rw [hqi] at h0; simp only [p, L, Fin.isValue, ↓reduceIte, h0]; ring
    actB := fun i hpos => by
      rcases sumWall_exists_of_pos C.wB (pos_of_mul_pos_right hpos hDr.le) with ⟨q, hq, hqi⟩
      have h0 := (hwB q hq).2; rw [hqi] at h0; simp [p, h0, evalZ_zero]
    actT := fun i hpos => by
      rcases sumWall_exists_of_pos C.wT (pos_of_mul_pos_right hpos hDr.le) with ⟨q, hq, hqi⟩
      have h0 := (hwT q hq).2; rw [hqi] at h0; simp only [p, L, Fin.isValue, fin2_ne, ↓reduceIte, h0]; ring
    actP := fun i j hpos => by
      rcases sumEdge_exists_of_pos C.wE hpos with ⟨q, hq, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;>
      · have hd := (hwE q hq).2; rw [h1, h2] at hd
        have hev := congr_arg evalZ hd
        rw [evalZ_add, evalZ_mul, evalZ_mul, evalZ_sub, evalZ_sub] at hev
        have h4 : evalZ (4 * (C.D2 : ℤ), 0, 0, 0) = 4 * D ^ 2 := by simp only [evalZ]; push_cast; linarith
        rw [h4] at hev
        simp only [p, Fin.isValue, ↓reduceIte, fin2_ne]
        rw [show (1 + evalZ (C.pt i.1).1 / D - (1 + evalZ (C.pt j.1).1 / D)) ^ 2 +
            (1 + evalZ (C.pt i.1).2 / D - (1 + evalZ (C.pt j.1).2 / D)) ^ 2 =
            ((evalZ (C.pt i.1).1 - evalZ (C.pt j.1).1) ^ 2 + (evalZ (C.pt i.1).2 - evalZ (C.pt j.1).2) ^ 2) / D ^ 2 by
          field_simp [hDr.ne']; ring]
        rw [div_eq_iff (sq_pos_of_pos hDr).ne', ← hev]; ring
    eqX := fun i => by
      have h0 := congr_arg evalZ (heq i.1 i.2).1
      rw [evalZ_zero] at h0; unfold eqXz at h0
      rw [foldl_edge_eval C.wE i.1 (fun k => (C.pt k).1), evalZ_mul, evalZ_sub] at h0
      have hD_ev : evalZ ((C.D2 : ℤ), 0, 0, 0) = D ^ 2 := by simp only [evalZ]; push_cast; linarith
      rw [hD_ev, ← sumEdge_weighted_sum C.wE (fun e he => ⟨(hwE e he).1.1.1, (hwE e he).1.1.2⟩) (fun k => evalZ (C.pt k).1) i] at h0
      have hsum : ∑ j : Fin C.n, evalZ (sumEdge C.wE i.1 j.1) * (evalZ (C.pt i.1).1 - evalZ (C.pt j.1).1) =
          D * ∑ j : Fin C.n, evalZ (sumEdge C.wE i.1 j.1) * (p i 0 - p j 0) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        simp only [p, Fin.isValue, ↓reduceIte]; field_simp [hDr.ne']; ring
      rw [hsum] at h0
      have : D * (D * evalZ (sumWall C.wL i.1) - D * evalZ (sumWall C.wR i.1) +
          ∑ j : Fin C.n, evalZ (sumEdge C.wE i.1 j.1) * (p i 0 - p j 0)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hDr.ne'
    eqY := fun i => by
      have h0 := congr_arg evalZ (heq i.1 i.2).2
      rw [evalZ_zero] at h0; unfold eqYz at h0
      rw [foldl_edge_eval C.wE i.1 (fun k => (C.pt k).2), evalZ_mul, evalZ_sub] at h0
      have hD_ev : evalZ ((C.D2 : ℤ), 0, 0, 0) = D ^ 2 := by simp only [evalZ]; push_cast; linarith
      rw [hD_ev, ← sumEdge_weighted_sum C.wE (fun e he => ⟨(hwE e he).1.1.1, (hwE e he).1.1.2⟩) (fun k => evalZ (C.pt k).2) i] at h0
      have hsum : ∑ j : Fin C.n, evalZ (sumEdge C.wE i.1 j.1) * (evalZ (C.pt i.1).2 - evalZ (C.pt j.1).2) =
          D * ∑ j : Fin C.n, evalZ (sumEdge C.wE i.1 j.1) * (p i 1 - p j 1) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        simp only [p, Fin.isValue, fin2_ne, ↓reduceIte]; field_simp [hDr.ne']; ring
      rw [hsum] at h0
      have : D * (D * evalZ (sumWall C.wB i.1) - D * evalZ (sumWall C.wT i.1) +
          ∑ j : Fin C.n, evalZ (sumEdge C.wE i.1 j.1) * (p i 1 - p j 1)) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hDr.ne'
    ker := fun v hvL hvR hvB hvT hvP => by
      let g : ℕ -> ℝ := fun u => if h : u / 2 < C.n then v ⟨u / 2, h⟩ (if u % 2 = 0 then 0 else 1) else 0
      have hg0 : ∀ (i : ℕ) (hi : i < C.n), g (2 * i) = v ⟨i, hi⟩ 0 := fun i hi => by
        dsimp only [g]; rw [dif_pos (by omega)]
        have hdiv : (2 * i) / 2 = i := by omega
        have hmod : (2 * i) % 2 = 0 := by omega
        simp only [hdiv, hmod, ↓reduceIte]
      have hg1 : ∀ (i : ℕ) (hi : i < C.n), g (2 * i + 1) = v ⟨i, hi⟩ 1 := fun i hi => by
        dsimp only [g]; rw [dif_pos (by omega)]
        have hdiv : (2 * i + 1) / 2 = i := by omega
        have hmod : (2 * i + 1) % 2 = 1 := by omega
        simp only [hdiv, hmod, Nat.one_ne_zero, ↓reduceIte]
      have hrows : ∀ row ∈ C.kerRows, ∑ u ∈ Finset.range (2 * C.n), evalZ (sumWall row u) * g u = 0 := by
        intro row hrow
        simp only [kerRows, List.mem_append, List.mem_map] at hrow
        rcases hrow with ((((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩) | ⟨e, he, rfl⟩)
        . have hqn := (hwL q hq).1.1
          rw [sumWall_range_dot (2 * C.n) g _ (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega)]
          simp only [List.map_singleton, List.sum_singleton, evalZ_one, one_mul, hg0 q.1 hqn]
          exact hvL ⟨q.1, hqn⟩ (mul_pos hDr (sumWall_pos_of_mem C.wL (fun r hr => (hwL r hr).1.2) hq))
        . have hqn := (hwR q hq).1.1
          rw [sumWall_range_dot (2 * C.n) g _ (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega)]
          simp only [List.map_singleton, List.sum_singleton, evalZ_one, one_mul, hg0 q.1 hqn]
          exact hvR ⟨q.1, hqn⟩ (mul_pos hDr (sumWall_pos_of_mem C.wR (fun r hr => (hwR r hr).1.2) hq))
        . have hqn := (hwB q hq).1.1
          rw [sumWall_range_dot (2 * C.n) g _ (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega)]
          simp only [List.map_singleton, List.sum_singleton, evalZ_one, one_mul, hg1 q.1 hqn]
          exact hvB ⟨q.1, hqn⟩ (mul_pos hDr (sumWall_pos_of_mem C.wB (fun r hr => (hwB r hr).1.2) hq))
        . have hqn := (hwT q hq).1.1
          rw [sumWall_range_dot (2 * C.n) g _ (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; omega)]
          simp only [List.map_singleton, List.sum_singleton, evalZ_one, one_mul, hg1 q.1 hqn]
          exact hvT ⟨q.1, hqn⟩ (mul_pos hDr (sumWall_pos_of_mem C.wT (fun r hr => (hwT r hr).1.2) hq))
        . have h1 := (hwE e he).1.1.1; have h2 := (hwE e he).1.1.2
          have h1n : e.1 < C.n := by omega
          rw [sumWall_range_dot (2 * C.n) g _ (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> dsimp <;> omega)]
          have hp := hvP ⟨e.1, h1n⟩ ⟨e.2.1, h2⟩ (sumEdge_pos_of_mem C.wE (fun r hr => (hwE r hr).1.2) he)
          simp only [p, Fin.isValue, ↓reduceIte, fin2_ne] at hp
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalZ_neg, evalZ_sub, hg0 e.1 h1n, hg0 e.2.1 h2, hg1 e.1 h1n, hg1 e.2.1 h2]
          have h0 := congr_arg (D * ·) hp; rw [mul_zero] at h0
          rw [← h0]; field_simp [hDr.ne']; ring
      have hall := checkWit_sound C.n C.kerRows g hrows C.wit [] (fun _ h => nomatch h) hker
      ext i k; fin_cases k
      . change v i 0 = 0; rw [← hg0 i.1 i.2]; exact hall (2 * i.1) (by omega)
      . change v i 1 = 0; rw [← hg1 i.1 i.2]; exact hall (2 * i.1 + 1) (by omega)
  }
end Z23Cert
private def cert2 : Z23Cert := ⟨2,1,(z2 0 1),[((z2 0 1),z0),(z0,(z2 0 1))],[(1,(z2 0 1))],[(0,(z2 0 1))],[(0,(z2 0 1))],[(1,(z2 0 1))],[(0,1,z1)],[(2,[(0,z1)]),(0,[(1,z1)]),(1,[(2,z1)]),(3,[(3,z1)])]⟩
theorem rigid_2 : HasRigid 2 := cert2.sound (by decide)
private def cert3 : Z23Cert := ⟨3,4,(z6 1 1),[(z0,z0),((z6 1 1),(z6 (-1) 1)),((z6 (-1) 1),(z6 1 1))],[(0,(z6 0 2))],[(1,(z6 0 2))],[(0,(z6 0 2))],[(2,(z6 0 2))],[(0,1,(zI 4)),(0,2,(zI 4)),(1,2,(-2,0,2,0))],[(0,[(0,z1)]),(2,[(1,z1)]),(1,[(2,z1)]),(5,[(3,z1)]),(3,[(4,z1)]),(4,[(5,z1)])]⟩
theorem rigid_3 : HasRigid 3 := cert3.sound (by decide)
private def cert5 : Z23Cert := ⟨5,1,(z2 0 2),[(z0,z0),(z0,(z2 0 2)),((z2 0 1),(z2 0 1)),((z2 0 2),z0),((z2 0 2),(z2 0 2))],[(0,(z2 0 1)),(1,(z2 0 1))],[(3,(z2 0 1)),(4,(z2 0 1))],[(0,(z2 0 1)),(3,(z2 0 1))],[(1,(z2 0 1)),(4,(z2 0 1))],[(0,2,z1),(1,2,z1),(2,3,z1),(2,4,z1)],[(0,[(0,z1)]),(2,[(1,z1)]),(6,[(2,z1)]),(8,[(3,z1)]),(1,[(4,z1)]),(7,[(5,z1)]),(3,[(6,z1)]),(9,[(7,z1)]),(5,[(8,(zI (-1))),(9,z1)]),(4,[(8,z1)])]⟩
theorem rigid_5 : HasRigid 5 := cert5.sound (by decide)
private def cert10 : Z23Cert := ⟨10,25,(zI 24),[(z0,z0),((zI 12),z0),((zI 24),z0),((zI 6),(zI 8)),((zI 18),(zI 8)),(z0,(zI 16)),((zI 12),(zI 16)),((zI 24),(zI 16)),((zI 6),(zI 24)),((zI 18),(zI 24))],[(0,(zI 6)),(5,(zI 12))],[(2,(zI 6)),(7,(zI 12))],[(0,(zI 8)),(1,(zI 16)),(2,(zI 8))],[(8,(zI 16)),(9,(zI 16))],[(0,3,(zI 25)),(1,3,(zI 25)),(1,4,(zI 25)),(2,4,(zI 25)),(3,5,(zI 25)),(3,6,(zI 25)),(4,6,(zI 25)),(4,7,(zI 25)),(5,8,(zI 25)),(6,8,(zI 25)),(6,9,(zI 25)),(7,9,(zI 25))],[(0,[(0,z1)]),(10,[(1,z1)]),(4,[(2,z1)]),(14,[(3,z1)]),(1,[(4,z1)]),(3,[(5,z1)]),(5,[(6,z1)]),(17,[(7,z1)]),(19,[(8,z1)]),(13,[(9,z1),(12,z1),(14,z1),(15,z1)]),(12,[(9,z1),(14,z1)]),(11,[(9,(zI (-1))),(14,(zI (-1))),(17,z1),(18,z1)]),(16,[(17,z1)]),(7,[(9,(zI (-1))),(13,z1)]),(6,[(9,z1)]),(2,[(9,z1),(10,z1)]),(9,[(10,z1),(11,z1),(12,z1),(13,z1)]),(8,[(12,z1)]),(15,[(12,(zI (-1))),(16,z1)]),(18,[(20,z1)])]⟩
theorem rigid_10 : HasRigid 10 := cert10.sound (by decide)
private def cert11 : Z23Cert := ⟨11,4,(z6 3 3),[((z2 0 2),z0),((z6 4 2),z0),((z6 3 1),(z6 (-1) 1)),(z0,(z2 0 2)),((z6 1 1),(z6 1 1)),((z6 3 3),(z6 1 1)),((z6 2 2),(z6 0 2)),((z6 (-1) 1),(z6 3 1)),((z6 0 2),(z6 2 2)),(z0,(z6 4 2)),((z6 1 1),(z6 3 3))],[(3,(z2 0 156)),(9,(z6 (-78) 78))],[(5,(z6 78 78))],[(0,(z2 0 156)),(1,(z6 (-78) 78))],[(10,(z6 78 78))],[(0,2,(-72,0,52,0)),(0,3,(zI 84)),(0,4,(72,0,52,0)),(1,2,(156,0,-78,0)),(1,5,(zI 78)),(2,4,(-84,0,52,0)),(2,6,(zI 6)),(3,4,(72,0,52,0)),(3,7,(-72,0,52,0)),(4,6,(72,0,52,0)),(4,7,(-84,0,52,0)),(4,8,(72,0,52,0)),(5,6,(156,0,78,0)),(6,8,(84,0,52,0)),(7,8,(zI 6)),(7,9,(156,0,-78,0)),(8,10,(156,0,78,0)),(9,10,(zI 78))],[(6,[(0,z1)]),(18,[(1,z1)]),(10,[(2,z1)]),(1,[(3,z1)]),(3,[(4,z1)]),(21,[(5,z1)]),(0,[(6,(z2 0 (-6))),(7,(z6 9 (-1))),(8,(z6 0 (-4))),(9,(z6 6 (-3))),(10,(z2 0 3)),(11,(z6 0 4)),(12,(z6 (-3) (-2))),(13,(z6 6 8)),(15,(z6 6 4)),(18,(z6 6 3))]),(7,[(7,z1)]),(8,[(8,(z6 (-1) 1)),(13,(z6 (-1) (-1)))]),(9,[(8,z1)]),(4,[(6,(z2 0 (-2))),(11,(z6 1 (-1)))]),(5,[(6,z1)]),(2,[(9,z1)]),(11,[(10,z1)]),(12,[(12,(z6 (-1) 1)),(15,(z6 (-1) (-1)))]),(13,[(12,z1)]),(14,[(14,(z2 0 2)),(16,(z6 (-1) (-1)))]),(15,[(14,z1)]),(19,[(21,z1)]),(20,[(23,z1)]),(16,[(17,(z2 0 2)),(19,(z6 (-1) (-1)))]),(17,[(17,z1)])]⟩
theorem rigid_11 : HasRigid 11 := cert11.sound (by decide)
private def cert12 : Z23Cert := ⟨12,1,(z2 4 1),[((z2 0 1),z0),((z2 2 1),z0),((z2 2 1),(zI 2)),((z2 4 1),z0),((z2 4 1),(zI 2)),((z2 4 1),(zI 4)),(z0,(z2 0 1)),(z0,(z2 2 1)),(z0,(z2 4 1)),((zI 2),(z2 2 1)),((zI 2),(z2 4 1)),((zI 4),(z2 4 1))],[(6,(zI 2)),(7,(zI 2)),(8,(zI 2))],[(3,(zI 2)),(4,(zI 2)),(5,(zI 2))],[(0,(zI 2)),(1,(zI 2)),(3,(zI 2))],[(8,(zI 2)),(10,(zI 2)),(11,(zI 2))],[(0,1,z1),(0,6,(z2 0 1)),(1,2,z1),(1,3,z1),(2,4,z1),(2,9,(z2 0 1)),(3,4,z1),(4,5,z1),(5,11,(z2 0 1)),(6,7,z1),(7,8,z1),(7,9,z1),(8,10,z1),(9,10,z1),(10,11,z1)],[(12,[(0,z1)]),(14,[(1,z1)]),(16,[(2,z1)]),(6,[(3,z1)]),(8,[(4,z1)]),(10,[(5,z1)]),(1,[(6,z1)]),(3,[(7,z1)]),(7,[(8,z1)]),(17,[(9,z1)]),(21,[(10,z1)]),(23,[(11,z1)]),(5,[(14,z1)]),(2,[(15,z1)]),(0,[(12,z1)]),(13,[(13,z1)]),(4,[(16,z1)]),(9,[(18,z1)]),(11,[(19,z1)]),(22,[(20,z1)]),(15,[(21,z1)]),(18,[(23,z1)]),(19,[(17,z1)]),(20,[(24,z1)])]⟩
theorem rigid_12 : HasRigid 12 := cert12.sound (by decide)
private def cert18 : Z23Cert := ⟨18,13,(zI 24),[(z0,z0),((zI 8),z0),((zI 16),z0),((zI 24),z0),((zI 4),(zI 6)),((zI 12),(zI 6)),((zI 20),(zI 6)),(z0,(zI 12)),((zI 8),(zI 12)),((zI 16),(zI 12)),((zI 24),(zI 12)),((zI 4),(zI 18)),((zI 12),(zI 18)),((zI 20),(zI 18)),(z0,(zI 24)),((zI 8),(zI 24)),((zI 16),(zI 24)),((zI 24),(zI 24))],[(0,(zI 4)),(7,(zI 8)),(14,(zI 4))],[(3,(zI 4)),(10,(zI 8)),(17,(zI 4))],[(0,(zI 6)),(1,(zI 12)),(2,(zI 12)),(3,(zI 6))],[(14,(zI 6)),(15,(zI 12)),(16,(zI 12)),(17,(zI 6))],[(0,4,(zI 13)),(1,4,(zI 13)),(1,5,(zI 13)),(2,5,(zI 13)),(2,6,(zI 13)),(3,6,(zI 13)),(4,7,(zI 13)),(4,8,(zI 13)),(5,8,(zI 13)),(5,9,(zI 13)),(6,9,(zI 13)),(6,10,(zI 13)),(7,11,(zI 13)),(8,11,(zI 13)),(8,12,(zI 13)),(9,12,(zI 13)),(9,13,(zI 13)),(10,13,(zI 13)),(11,14,(zI 13)),(11,15,(zI 13)),(12,15,(zI 13)),(12,16,(zI 13)),(13,16,(zI 13)),(13,17,(zI 13))],[(0,[(0,z1)]),(14,[(1,z1)]),(28,[(2,z1)]),(6,[(3,z1)]),(20,[(4,z1)]),(34,[(5,z1)]),(1,[(6,z1)]),(3,[(7,z1)]),(5,[(8,z1)]),(7,[(9,z1)]),(29,[(10,z1)]),(31,[(11,z1)]),(33,[(12,z1)]),(35,[(13,z1)]),(17,[(14,(zI (-1))),(21,(zI (-1))),(27,z1),(32,z1)]),(16,[(14,z1),(21,z1)]),(19,[(19,(zI (-1))),(24,(zI (-1))),(30,z1),(37,z1)]),(18,[(19,z1),(24,z1)]),(11,[(14,z1),(19,z1),(21,z1),(22,z1),(23,z1),(24,z1)]),(10,[(14,z1),(21,z1),(22,z1)]),(23,[(14,(zI (-1))),(15,z1),(16,z1),(20,z1),(21,(zI (-1))),(22,(zI (-1))),(26,z1),(32,(zI (-1)))]),(22,[(32,z1)]),(15,[(26,z1),(32,(zI (-1)))]),(9,[(14,(zI (-1))),(20,z1)]),(8,[(14,z1)]),(2,[(14,z1),(15,z1)]),(30,[(32,z1),(33,z1)]),(27,[(14,z1),(17,z1),(18,z1),(21,z1),(22,z1),(25,z1),(31,z1),(37,(zI (-1)))]),(26,[(37,z1)]),(21,[(31,z1),(37,(zI (-1)))]),(13,[(19,(zI (-1))),(25,z1)]),(12,[(19,z1)]),(4,[(18,z1),(19,z1)]),(32,[(36,z1),(37,z1)]),(25,[(14,z1),(19,z1),(21,z1),(24,z1),(28,z1),(29,z1)]),(24,[(14,z1),(21,z1),(28,z1)])]⟩
theorem rigid_18 : HasRigid 18 := cert18.sound (by decide)
private def cert19 : Z23Cert := ⟨19,4,(4,4,0,2),[((z2 0 2),z0),((z6 4 2),z0),((4,4,0,2),z0),((z6 3 1),(z6 (-1) 1)),(z0,(z2 0 2)),((z6 1 1),(z6 1 1)),((4,5,0,1),(z6 1 1)),((z6 (-1) 1),(z6 3 1)),((z6 3 1),(z6 3 1)),((4,3,0,1),(z6 3 1)),((4,4,0,2),(z6 2 2)),(z0,(z6 4 2)),((z6 3 1),(4,3,0,1)),((4,3,0,1),(4,3,0,1)),((4,4,0,2),(4,2,0,2)),((z6 1 1),(4,5,0,1)),(z0,(4,4,0,2)),((z6 2 2),(4,4,0,2)),((4,2,0,2),(4,4,0,2))],[(4,(24,-18,48,-18)),(11,(48,0,-24,0)),(16,(z6 18 6))],[(2,(24,18,0,-6)),(10,(48,-36,24,-12)),(14,(z6 18 6))],[(0,(24,-18,48,-18)),(1,(48,0,-24,0)),(2,(z6 18 6))],[(16,(24,18,0,-6)),(17,(48,-36,24,-12)),(18,(z6 18 6))],[(0,3,(z6 24 (-8))),(0,4,(0,12,-12,12)),(0,5,(-36,24,-12,16)),(1,2,(zI 24)),(1,3,(z6 (-24) 24)),(2,6,(0,0,24,0)),(3,5,(z6 24 (-8))),(4,5,(-36,24,-12,16)),(4,7,(z6 24 (-8))),(5,7,(z6 24 (-8))),(5,8,(-36,48,-36,24)),(6,9,(zI 24)),(6,10,(zI 24)),(7,11,(z6 (-24) 24)),(8,9,(48,-18,24,-18)),(8,12,(48,-18,24,-18)),(9,10,(-48,24,-24,24)),(9,13,(-24,18,0,6)),(10,14,(zI 24)),(11,16,(zI 24)),(12,13,(-24,18,0,6)),(12,15,(zI 24)),(12,17,(-48,24,-24,24)),(13,14,(12,0,12,-8)),(13,18,(12,0,12,-8)),(14,18,(12,12,0,4)),(15,16,(0,0,24,0)),(15,17,(zI 24)),(17,18,(zI 24))],[(8,[(0,z1)]),(22,[(1,z1)]),(32,[(2,z1)]),(4,[(3,z1)]),(20,[(4,z1)]),(28,[(5,z1)]),(1,[(6,z1)]),(3,[(7,z1)]),(5,[(8,z1)]),(33,[(9,z1)]),(35,[(10,z1)]),(37,[(11,z1)]),(2,[(15,z1)]),(23,[(31,z1)]),(0,[(12,(z6 (-3) (-1))),(13,(z6 0 (-1))),(14,(z6 3 1)),(16,(z6 (-3) (-3))),(18,(z6 (-3) (-1))),(19,(z6 (-3) (-1)))]),(9,[(13,z1)]),(6,[(12,(z6 (-1) 1)),(16,(z6 1 (-1)))]),(7,[(12,z1)]),(10,[(14,(z2 0 2)),(18,(z6 (-1) (-1)))]),(11,[(14,z1)]),(14,[(20,(z2 0 2)),(21,(z6 (-1) (-1)))]),(15,[(20,z1)]),(12,[(17,(z6 12 6)),(23,(z6 9 5)),(24,(z6 6 2)),(28,(z6 (-6) (-4))),(29,(12,0,6,0)),(30,(3,0,3,0)),(35,(z6 (-3) (-1))),(36,(z6 9 5)),(37,(z6 3 2))]),(13,[(17,z1)]),(21,[(24,z1)]),(29,[(30,z1)]),(36,[(37,z1)]),(34,[(40,z1)]),(18,[(23,(z6 1 (-1))),(28,(z2 0 (-2)))]),(19,[(23,z1)]),(16,[(26,z1)]),(17,[(22,z1)]),(25,[(27,z1)]),(27,[(29,z1)]),(24,[(34,z1)]),(26,[(32,z1)]),(30,[(33,(z6 1 (-1))),(38,(z2 0 (-2)))]),(31,[(33,z1)])]⟩
theorem rigid_19 : HasRigid 19 := cert19.sound (by decide)
private def cert29 : Z23Cert := ⟨29,4,(8,4,0,2),[((z2 0 2),z0),((z6 4 2),z0),((4,4,0,2),z0),((z6 3 1),(z6 (-1) 1)),(z0,(z2 0 2)),((z6 1 1),(z6 1 1)),((4,5,0,1),(z6 1 1)),((z6 (-1) 1),(z6 3 1)),((z6 3 1),(z6 3 1)),((4,3,0,1),(z6 3 1)),((4,4,0,2),(z6 2 2)),(z0,(z6 4 2)),((z6 3 1),(4,3,0,1)),((4,3,0,1),(4,3,0,1)),((4,4,0,2),(4,2,0,2)),((z6 1 1),(4,5,0,1)),(z0,(4,4,0,2)),((z6 2 2),(4,4,0,2)),((4,2,0,2),(4,4,0,2)),((8,4,0,2),z0),((8,5,0,1),(z6 1 1)),((8,4,0,2),(z6 2 2)),((8,4,0,2),(4,2,0,2)),(z0,(8,4,0,2)),((z6 1 1),(8,5,0,1)),((z6 2 2),(8,4,0,2)),((4,2,0,2),(8,4,0,2)),((8,4,0,2),(8,2,0,2)),((8,2,0,2),(8,4,0,2))],[(4,(228,72,-108,-36)),(11,(-180,0,108,0)),(16,(zI 36)),(23,(z2 0 18))],[(19,(36,36,0,-18)),(21,(12,36,0,-18)),(22,(zI 36)),(27,(z2 0 18))],[(0,(228,72,-108,-36)),(1,(-180,0,108,0)),(2,(zI 36)),(19,(z2 0 18))],[(23,(36,36,0,-18)),(25,(12,36,0,-18)),(26,(zI 36)),(28,(z2 0 18))],[(0,3,(z6 (-72) 48)),(0,4,(108,96,-60,-44)),(0,5,(-72,-36,48,28)),(1,2,(-36,0,36,0)),(1,3,(z6 144 (-72))),(2,6,(z6 (-36) 36)),(2,19,(zI 36)),(3,5,(z6 (-72) 48)),(4,5,(-72,-36,48,28)),(4,7,(z6 (-72) 48)),(5,7,(z6 (-72) 48)),(5,8,(144,84,-72,-36)),(6,9,(36,36,-12,-12)),(6,10,(72,36,-48,-12)),(6,20,(z6 72 (-36))),(7,11,(z6 144 (-72))),(8,9,(84,72,-36,-36)),(8,12,(84,72,-36,-36)),(9,10,(-288,-120,168,72)),(9,13,(-132,-180,84,108)),(10,14,(168,180,-84,-108)),(10,21,(zI 12)),(11,16,(-36,0,36,0)),(12,13,(-132,-180,84,108)),(12,15,(36,36,-12,-12)),(12,17,(-288,-120,168,72)),(13,14,(216,84,-120,-44)),(13,18,(216,84,-120,-44)),(14,18,(72,60,-48,-20)),(14,22,(zI 36)),(15,16,(z6 (-36) 36)),(15,17,(72,36,-48,-12)),(15,24,(z6 72 (-36))),(16,23,(zI 36)),(17,18,(168,180,-84,-108)),(17,25,(zI 12)),(18,26,(zI 36)),(19,20,(-36,0,36,0)),(20,21,(-36,0,36,0)),(21,22,(z2 0 18)),(22,27,(z2 0 18)),(23,24,(-36,0,36,0)),(24,25,(-36,0,36,0)),(25,26,(z2 0 18)),(26,28,(z2 0 18)),(27,28,(zI 36))],[(8,[(0,z1)]),(22,[(1,z1)]),(32,[(2,z1)]),(46,[(3,z1)]),(38,[(4,z1)]),(42,[(5,z1)]),(44,[(6,z1)]),(54,[(7,z1)]),(1,[(8,z1)]),(3,[(9,z1)]),(5,[(10,z1)]),(39,[(11,z1)]),(47,[(12,z1)]),(51,[(13,z1)]),(53,[(14,z1)]),(57,[(15,z1)]),(4,[(22,z1)]),(2,[(19,z1)]),(20,[(37,z1)]),(28,[(45,z1)]),(33,[(49,z1)]),(23,[(38,z1)]),(35,[(51,z1)]),(37,[(52,z1)]),(0,[(16,(z6 (-3) (-1))),(17,(z6 0 (-1))),(18,(z6 3 1)),(20,(z6 (-3) (-3))),(23,(z6 (-3) (-1))),(24,(z6 (-3) (-1)))]),(9,[(17,z1)]),(6,[(16,(z6 (-1) 1)),(20,(z6 1 (-1)))]),(7,[(16,z1)]),(10,[(18,(z2 0 2)),(23,(z6 (-1) (-1)))]),(11,[(18,z1)]),(14,[(25,(z2 0 2)),(26,(z6 (-1) (-1)))]),(15,[(25,z1)]),(12,[(21,(z6 12 6)),(28,(z6 9 5)),(29,(z6 6 2)),(34,(z6 (-6) (-4))),(35,(12,0,6,0)),(36,(3,0,3,0)),(42,(z6 (-3) (-1))),(43,(z6 9 5)),(44,(z6 3 2))]),(13,[(21,z1)]),(21,[(29,z1)]),(40,[(30,z1)]),(29,[(36,z1)]),(36,[(44,z1)]),(34,[(50,z1)]),(41,[(53,z1)]),(43,[(54,z1)]),(45,[(55,z1)]),(55,[(56,z1)]),(56,[(61,z1)]),(52,[(60,z1)]),(50,[(59,z1)]),(18,[(28,(z6 1 (-1))),(34,(z2 0 (-2)))]),(19,[(28,z1)]),(16,[(32,z1)]),(17,[(27,z1)]),(25,[(33,z1)]),(27,[(35,z1)]),(24,[(41,z1)]),(26,[(39,z1)]),(30,[(40,(z6 1 (-1))),(46,(z2 0 (-2)))]),(31,[(40,z1)]),(49,[(48,z1)]),(48,[(57,z1)])]⟩
theorem rigid_29 : HasRigid 29 := cert29.sound (by decide)
private def cert30 : Z23Cert := ⟨30,1,(z2 8 1),[((z2 0 1),z0),((z2 2 1),z0),((z2 2 1),(zI 2)),((z2 4 1),z0),((z2 4 1),(zI 2)),((z2 4 1),(zI 4)),((z2 6 1),z0),((z2 6 1),(zI 2)),((z2 6 1),(zI 4)),((z2 6 1),(zI 6)),((z2 8 1),z0),((z2 8 1),(zI 2)),((z2 8 1),(zI 4)),((z2 8 1),(zI 6)),((z2 8 1),(zI 8)),(z0,(z2 0 1)),(z0,(z2 2 1)),(z0,(z2 4 1)),(z0,(z2 6 1)),(z0,(z2 8 1)),((zI 2),(z2 2 1)),((zI 2),(z2 4 1)),((zI 2),(z2 6 1)),((zI 2),(z2 8 1)),((zI 4),(z2 4 1)),((zI 4),(z2 6 1)),((zI 4),(z2 8 1)),((zI 6),(z2 6 1)),((zI 6),(z2 8 1)),((zI 8),(z2 8 1))],[(15,(zI 2)),(16,(zI 2)),(17,(zI 2)),(18,(zI 2)),(19,(zI 2))],[(10,(zI 2)),(11,(zI 2)),(12,(zI 2)),(13,(zI 2)),(14,(zI 2))],[(0,(zI 2)),(1,(zI 2)),(3,(zI 2)),(6,(zI 2)),(10,(zI 2))],[(19,(zI 2)),(23,(zI 2)),(26,(zI 2)),(28,(zI 2)),(29,(zI 2))],[(0,1,z1),(0,15,(z2 0 1)),(1,2,z1),(1,3,z1),(2,4,z1),(2,20,(z2 0 1)),(3,4,z1),(3,6,z1),(4,5,z1),(4,7,z1),(5,8,z1),(5,24,(z2 0 1)),(6,7,z1),(6,10,z1),(7,8,z1),(7,11,z1),(8,9,z1),(8,12,z1),(9,13,z1),(9,27,(z2 0 1)),(10,11,z1),(11,12,z1),(12,13,z1),(13,14,z1),(14,29,(z2 0 1)),(15,16,z1),(16,17,z1),(16,20,z1),(17,18,z1),(17,21,z1),(18,19,z1),(18,22,z1),(19,23,z1),(20,21,z1),(21,22,z1),(21,24,z1),(22,23,z1),(22,25,z1),(23,26,z1),(24,25,z1),(25,26,z1),(25,27,z1),(26,28,z1),(27,28,z1),(28,29,z1)],[(30,[(0,z1)]),(32,[(1,z1)]),(34,[(2,z1)]),(36,[(3,z1)]),(38,[(4,z1)]),(20,[(5,z1)]),(22,[(6,z1)]),(24,[(7,z1)]),(26,[(8,z1)]),(28,[(9,z1)]),(1,[(10,z1)]),(3,[(11,z1)]),(7,[(12,z1)]),(13,[(13,z1)]),(21,[(14,z1)]),(39,[(15,z1)]),(47,[(16,z1)]),(53,[(17,z1)]),(57,[(18,z1)]),(59,[(19,z1)]),(5,[(22,z1)]),(9,[(26,z1)]),(11,[(28,z1)]),(15,[(32,z1)]),(12,[(33,z1)]),(6,[(27,z1)]),(2,[(23,z1)]),(0,[(20,z1)]),(31,[(21,z1)]),(17,[(34,z1)]),(14,[(35,z1)]),(8,[(29,z1)]),(4,[(24,z1)]),(19,[(36,z1)]),(16,[(37,z1)]),(10,[(30,z1)]),(18,[(38,z1)]),(23,[(40,z1)]),(25,[(41,z1)]),(27,[(42,z1)]),(29,[(43,z1)]),(58,[(44,z1)]),(33,[(45,z1)]),(35,[(46,z1)]),(40,[(47,z1)]),(41,[(25,z1)]),(37,[(48,z1)]),(42,[(49,z1)]),(44,[(51,z1)]),(46,[(52,z1)]),(43,[(53,z1)]),(45,[(54,z1)]),(48,[(55,z1)]),(49,[(31,z1)]),(50,[(57,z1)]),(52,[(58,z1)]),(51,[(59,z1)]),(54,[(61,z1)]),(55,[(39,z1)]),(56,[(62,z1)])]⟩
theorem rigid_30 : HasRigid 30 := cert30.sound (by decide)
theorem rigid_all (n : ℕ) (hn : 0 < n) : HasRigid n := by
  by_cases h37 : 37 <= n
  . let k := Nat.sqrt (n - 1) + 1
    have hsq1 : (k - 1) * (k - 1) <= n - 1 := by simpa [k] using Nat.sqrt_le (n - 1)
    have hsq2 : n - 1 < k * k := by simpa [k] using Nat.lt_succ_sqrt (n - 1)
    have hk7 : 7 <= k := by
      by_contra hlt; push Not at hlt
      have hk6 : k <= 6 := by omega
      have : k * k <= 6 * 6 := Nat.mul_le_mul hk6 hk6
      omega
    have hlb : (k - 3 + 3) * (k - 3 + 3) = k * k := by congr 1 <;> omega
    by_cases h0 : n = k * k
    . exact rigid_of_card_eq h0.symm (rigid_sq k (by omega))
    . by_cases h1 : n = k * k - 1
      . exact rigid_of_card_eq (by simp only [↓reduceIte]; omega) (rigid_LBorder true (k - 3))
      . by_cases h2 : n = k * k - 2
        . exact rigid_of_card_eq (by simp only [Bool.false_eq_true, ↓reduceIte]; omega) (rigid_LBorder false (k - 3))
        . by_cases h3 : k * k - 7 <= n
          . let a := k - 2
            let d := k * k - 3 - n
            have hf2 : (a + 1) * (a + 1) + 2 * a + 3 = k * k := by
              have h : a + 2 = k := by omega
              rw [← h]; ring
            exact rigid_of_card_eq (by omega) (rigid_frame2_range a (d / 2) (d - d / 2) (by omega) (by omega) (by omega))
          . let a := k - 3
            let d := k * k - 8 - n
            let d1 := min d ((a - 1) / 2)
            let d2 := min (d - d1) ((a - 2) / 2)
            let d3 := min (d - d1 - d2) ((a - 1) / 2)
            let d4 := d - d1 - d2 - d3
            have hf4 : (a + 1) * (a + 1) + 4 * a + 8 = k * k := by
              have h : a + 3 = k := by omega
              rw [← h]; ring
            have hlow : (k - 1) * (k - 1) + 2 * (k - 1) + 1 = k * k := by
              have h : k = k - 1 + 1 := by omega
              generalize k - 1 = m at h ⊢; rw [h]; ring
            exact rigid_of_card_eq (by omega) (rigid_frame4_range a d1 d2 d3 d4 (by omega) (by omega) (by omega) (by omega) (by omega))
  . interval_cases n
    . exact rigid_of_card_eq rfl (rigid_sq 1 (by omega))
    . exact rigid_2
    . exact rigid_3
    . exact rigid_of_card_eq rfl (rigid_sq 2 (by omega))
    . exact rigid_5
    . exact rigid_of_card_eq rfl (rigid_frame2_range 1 0 0 (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_LBorder false 0)
    . exact rigid_of_card_eq rfl (rigid_LBorder true 0)
    . exact rigid_of_card_eq rfl (rigid_sq 3 (by omega))
    . exact rigid_10
    . exact rigid_11
    . exact rigid_12
    . exact rigid_of_card_eq rfl (rigid_frame2_range 2 0 0 (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_LBorder false 1)
    . exact rigid_of_card_eq rfl (rigid_LBorder true 1)
    . exact rigid_of_card_eq rfl (rigid_sq 4 (by omega))
    . exact rigid_of_card_eq rfl (rigid_frame4_range 2 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))
    . exact rigid_18
    . exact rigid_19
    . exact rigid_of_card_eq rfl (rigid_frame2_range 3 1 1 (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_frame2_range 3 1 0 (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_frame2_range 3 0 0 (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_LBorder false 2)
    . exact rigid_of_card_eq rfl (rigid_LBorder true 2)
    . exact rigid_of_card_eq rfl (rigid_sq 5 (by omega))
    . exact rigid_of_card_eq rfl (rigid_frame4_range 3 1 0 1 0 (by omega) (by omega) (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_frame4_range 3 1 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_frame4_range 3 0 0 0 0 (by omega) (by omega) (by omega) (by omega) (by omega))
    . exact rigid_29
    . exact rigid_30
    . exact rigid_of_card_eq rfl (rigid_frame2_range 4 1 1 (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_frame2_range 4 1 0 (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_frame2_range 4 0 0 (by omega) (by omega) (by omega))
    . exact rigid_of_card_eq rfl (rigid_LBorder false 3)
    . exact rigid_of_card_eq rfl (rigid_LBorder true 3)
    . exact rigid_of_card_eq rfl (rigid_sq 6 (by omega))
end BilRack
theorem OMA.solution : type_of% @OMA.S_mo_437980.main := BilRack.rigid_all
