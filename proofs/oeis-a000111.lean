import OMAStatements.S_oeis_a000111

open Filter OMA.S_oeis_a000111

/-! At `π / 2`, every positive-depth truncation at level `k` is bounded
below by `4 * k - 1`. The same bound guarantees positivity of every
inner tail used in comparing consecutive truncations. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000111.main) := by
  intro h
  let x := Real.pi / 2
  have hx : 1 < x := by dsimp [x]; linarith [Real.pi_gt_three]
  have hx₂ : x ≤ 2 := by dsimp [x]; linarith [Real.pi_lt_four]
  have hx₀ : 0 ≤ x := by linarith
  let M (u : ℝ) := x / (2 + x / u)
  let D (k : ℕ) (v : ℝ) := 2 - x / (4 * (k : ℝ) + 3 + v)
  let S (k : ℕ) (v : ℝ) := 4 * (k : ℝ) + 1 - x / D k v
  let T (n k : ℕ) := Utrunc (n + 1) k x
  have hT (n k : ℕ) : T (n + 1) k = S k (M (T n (k + 1))) := rfl
  have hzero (k : ℕ) : T 0 k = S k (M 0) := rfl
  have hM {u : ℝ} (hu : 0 ≤ u) : 0 ≤ M u := by dsimp [M]; positivity
  have hD (k : ℕ) {v : ℝ} (hv : 0 ≤ v) : 1 ≤ D k v := by
    have hk : 0 ≤ (k : ℝ) := by positivity
    have e : x / (4 * (k : ℝ) + 3 + v) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    dsimp [D]
    linarith
  have lower (k : ℕ) {v : ℝ} (hv : 0 ≤ v) : 4 * (k : ℝ) - 1 ≤ S k v := by
    have hd := hD k hv
    have : x / D k v ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    dsimp [S]
    linarith
  have bound (n k : ℕ) : 4 * (k : ℝ) - 1 ≤ T n k := by
    induction n generalizing k with
    | zero => rw [hzero]; exact lower k (hM le_rfl)
    | succ n ih =>
      rw [hT]
      have e := ih (k + 1)
      push_cast at e
      exact lower k (hM (by linarith [show 0 ≤ (k : ℝ) by positivity]))
  have tail_pos (n k : ℕ) : 0 < T n (k + 1) := by
    have e := bound n (k + 1)
    push_cast at e
    linarith [show 0 ≤ (k : ℝ) by positivity]
  have compare (k : ℕ) {u v : ℝ} (hu : 0 < u) (hv : v = 0 ∨ u ≤ v) :
      S k (M u) ≤ S k (M v) := by
    have hm : M u ≤ M v := by
      have order : 0 ≤ x / v ∧ x / v ≤ x / u := by
        rcases hv with rfl | huv
        · simpa using div_nonneg hx₀ hu.le
        · exact ⟨div_nonneg hx₀ (hu.le.trans huv), div_le_div_of_nonneg_left hx₀ hu huv⟩
      dsimp [M]
      exact div_le_div_of_nonneg_left hx₀ (by linarith [order.1]) (by linarith [order.2])
    have hmu := hM hu.le
    have hd : D k (M u) ≤ D k (M v) := by
      dsimp [D]
      exact sub_le_sub_left (div_le_div_of_nonneg_left hx₀ (by positivity) (by linarith)) _
    dsimp [S]
    exact sub_le_sub_left (div_le_div_of_nonneg_left hx₀ (by linarith [hD k hmu]) hd) _
  have decreasing (n k : ℕ) : T (n + 1) k ≤ T n k := by
    induction n generalizing k with
    | zero => rw [hT, hzero]; exact compare k (tail_pos 0 k) (Or.inl rfl)
    | succ n ih =>
      rw [hT (n + 1), hT n]
      exact compare k (tail_pos (n + 1) k) (Or.inr (ih (k + 1)))
  let f (n : ℕ) := T n 0
  have hb (n : ℕ) : -1 ≤ f n := by simpa [f] using bound n 0
  have lim : Tendsto f atTop (nhds (iInf f)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => decreasing n 0)
      ⟨-1, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  have lim' : Tendsto (fun n => Utrunc n 0 x) atTop (nhds (iInf f)) :=
    (tendsto_add_atTop_iff_nat 1).mp lim
  have he := h x (iInf f) lim'
  have hlow : -1 ≤ iInf f := le_ciInf hb
  rw [Real.tan_eq_sin_div_cos, show Real.cos x = 0 from Real.cos_pi_div_two] at he
  simp only [div_zero, add_zero] at he
  by_cases hz : iInf f = 0
  · simp [hz] at he
  · field_simp [hz] at he
    linarith
