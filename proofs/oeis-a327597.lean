import OMAStatements.S_oeis_a327597

open Filter OMA.S_oeis_a327597

private theorem ratioStep {n : ℕ} (h : 32 < ratio n) :
    term n < term (n + 1) ∧ (31 : ℝ) * term (n + 1) < 33 * term n := by
  unfold ratio at h
  have hd : 0 < (term (n + 1) : ℝ) - term n := by
    by_contra! hc
    have hn : 0 ≤ (term (n + 1) : ℝ) + term n := by positivity
    have := div_nonpos_of_nonneg_of_nonpos hn hc
    linarith
  constructor
  · exact_mod_cast (sub_pos.mp hd)
  · have hi := (lt_div_iff₀ hd).mp h
    linarith

private theorem increaseUnreduced {n : ℕ}
    (h₁ : term n < term (n + 1)) (h₂ : term (n + 1) < term (n + 2)) :
    term (n + 2) = term (n + 1) + term n + 1 := by
  let u := term (n + 1) + term n + 1
  let d := Nat.gcd u (term (n + 1))
  have he : term (n + 2) = u / d := by rw [term]
  have hdvd : d ∣ u := Nat.gcd_dvd_left _ _
  have hpos : 0 < d := by
    by_contra! hz
    have hzero : d = 0 := by omega
    rw [hzero, zero_dvd_iff] at hdvd
    dsimp [u] at hdvd
    omega
  have hmul : term (n + 2) * d = u := by
    rw [he, Nat.div_mul_cancel hdvd]
  have hd : d = 1 := by
    by_contra hn
    have htwo : 2 ≤ d := by omega
    have hle := Nat.mul_le_mul_left (term (n + 2)) htwo
    dsimp [u] at hmul
    omega
  simpa [hd] using he

private theorem failsInConsecutivePair (n : ℕ) :
    ¬ (32 < ratio n ∧ 32 < ratio (n + 1)) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨g₁, b₁⟩ := ratioStep h₁
  obtain ⟨g₂, b₂⟩ := ratioStep h₂
  have hrec : (term (n + 2) : ℝ) = term (n + 1) + term n + 1 := by
    exact_mod_cast increaseUnreduced g₁ g₂
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327597.main) := by
  intro h
  obtain ⟨n, hn⟩ := eventually_atTop.mp h.1
  exact failsInConsecutivePair n ⟨(hn n le_rfl).1, (hn (n + 1) (by omega)).1⟩
