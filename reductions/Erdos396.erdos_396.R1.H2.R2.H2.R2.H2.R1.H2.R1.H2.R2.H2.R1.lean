import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2

-- Reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2.R1 of step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1

open scoped Classical

private noncomputable def carries (p m : ℕ) : ℕ :=
  ((Finset.Ico 1 (Nat.log p (m + m) + 1)).filter (fun j => p ^ j ≤ m % p ^ j + m % p ^ j)).card

private lemma centralBinom_factorization_eq_carries {p m : ℕ} (hp : p.Prime) :
    (m.centralBinom).factorization p = carries p m := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  simpa [carries] using
    (Nat.factorization_choose' (n := m) (k := m) (b := Nat.log p (m + m) + 1) hp (by omega))

private lemma mod_eq_sub_of_dvd_add {d m u : ℕ} (hu : 1 ≤ u) (hud : u < d) (hd : d ∣ m + u) :
    m % d = d - u := by
  rcases hd with ⟨q, hq⟩
  have hqpos : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hm : m = d * (q - 1) + (d - u) := by
    have : d * q = d * (q - 1) + d := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega]
      rw [mul_add, mul_one]
    omega
  rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma small_prime_le_carries {r m u p : ℕ} (hr : 2 ≤ r) (hp : p.Prime)
    (hu1 : 1 ≤ u) (hur : u ≤ r) (hdvd : p ^ (2 * r) ∣ m + u) :
    m.factorization p ≤ carries p m := by
  have h2r : r < 2 ^ r := Nat.lt_two_pow_self
  have hpr : 2 ^ r ≤ p ^ r := Nat.pow_le_pow_left hp.two_le r
  have h2u_lt : 2 * u < p ^ (r + 1) := by
    have h1 : 2 * r < 2 ^ (r + 1) := by rw [pow_succ]; omega
    have h2 : 2 ^ (r + 1) ≤ p ^ (r + 1) := Nat.pow_le_pow_left hp.two_le (r + 1)
    omega
  have hp2r_ge : p ^ (r + 1) ≤ p ^ (2 * r) := Nat.pow_le_pow_right hp.pos (by omega)
  have hm_pos : 0 < m := by
    have hle : p ^ (2 * r) ≤ m + u := Nat.le_of_dvd (by omega) hdvd
    omega
  have hlt : m.factorization p < r := by
    by_contra hge
    have hle : r ≤ m.factorization p := by omega
    have hpow_dvd : p ^ r ∣ m :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle
    have hpow_dvd2 : p ^ r ∣ m + u := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
    have hdvd_u : p ^ r ∣ u := (Nat.dvd_add_right hpow_dvd).mp hpow_dvd2
    have hle_u : p ^ r ≤ u := Nat.le_of_dvd (by omega) hdvd_u
    omega
  have hcarries : r ≤ carries p m := by
    have hpow_le : p ^ (2 * r) ≤ m + m := by
      have hle_mu : p ^ (2 * r) ≤ m + u := Nat.le_of_dvd (by omega) hdvd
      omega
    have hlog : 2 * r ≤ Nat.log p (m + m) :=
      Nat.le_log_of_pow_le hp.one_lt hpow_le
    have hsub : Finset.Ico (r + 1) (2 * r + 1) ⊆
        (Finset.Ico 1 (Nat.log p (m + m) + 1)).filter (fun j => p ^ j ≤ m % p ^ j + m % p ^ j) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hjdvd : p ^ j ∣ m + u := dvd_trans (Nat.pow_dvd_pow p (by omega)) hdvd
      have hpj_ge : p ^ (r + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
      have hmod : m % p ^ j = p ^ j - u := mod_eq_sub_of_dvd_add hu1 (by omega) hjdvd
      rw [hmod]
      omega
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at hcard
    dsimp [carries]
    omega
  omega

/-- Density bound for simple large primes (`v_p(m) = 1`, `p > r`) along `m = t * M - (r + 1) + j + 1`: for all large `N`, fewer than `N / 2` values of `t ∈ [1, N]` fail the Kummer carry condition. -/
def H1 : Prop :=
  ∀ r M : ℕ, 2 ≤ r → 0 < M → (∀ p : ℕ, p.Prime → p ≤ r → p ^ (2 * r) ∣ M) →
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      2 * ((Finset.Icc 1 N).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ r < p ∧ ∃ j < r,
          (t * M - (r + 1) + j + 1).factorization p = 1 ∧
          carries p (t * M - (r + 1) + j + 1) = 0)).card < N

/-- Density bound for repeated large primes (`2 ≤ v_p(m)`, `p > r`) along `m = t * M - (r + 1) + j + 1`: for all large `N`, fewer than `N / 2` values of `t ∈ [1, N]` fail the Kummer carry condition. -/
def H2 : Prop :=
  ∀ r M : ℕ, 2 ≤ r → 0 < M → (∀ p : ℕ, p.Prime → p ≤ r → p ^ (2 * r) ∣ M) →
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N →
      2 * ((Finset.Icc 1 N).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ r < p ∧ ∃ j < r,
          2 ≤ (t * M - (r + 1) + j + 1).factorization p ∧
          carries p (t * M - (r + 1) + j + 1) <
            (t * M - (r + 1) + j + 1).factorization p)).card < N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 r
  let r₀ := r + 2
  let M := ∏ p ∈ (Finset.range (r₀ + 1)).filter Nat.Prime, p ^ (2 * r₀)
  have hr₀ : 2 ≤ r₀ := by omega
  have hM_pos : 0 < M :=
    Finset.prod_pos (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _)
  have hM_pow : ∀ p : ℕ, p.Prime → p ≤ r₀ → p ^ (2 * r₀) ∣ M := by
    intro p hp hple
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hM_gt : r₀ + 1 < M := by
    have h2dvd : 2 ^ (2 * r₀) ∣ M := hM_pow 2 Nat.prime_two (by omega)
    have h2le : 2 ^ (2 * r₀) ≤ M := Nat.le_of_dvd hM_pos h2dvd
    have hlt : 2 * r₀ < 2 ^ (2 * r₀) := Nat.lt_two_pow_self
    omega
  obtain ⟨N₁, hN₁⟩ := h1 r₀ M hr₀ hM_pos hM_pow
  obtain ⟨N₂, hN₂⟩ := h2 r₀ M hr₀ hM_pos hM_pow
  let N := max (max N₁ N₂) 1
  let bad₁ := (Finset.Icc 1 N).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ r₀ < p ∧ ∃ j < r₀,
      (t * M - (r₀ + 1) + j + 1).factorization p = 1 ∧
      carries p (t * M - (r₀ + 1) + j + 1) = 0)
  let bad₂ := (Finset.Icc 1 N).filter (fun t =>
    ∃ p : ℕ, p.Prime ∧ r₀ < p ∧ ∃ j < r₀,
      2 ≤ (t * M - (r₀ + 1) + j + 1).factorization p ∧
      carries p (t * M - (r₀ + 1) + j + 1) <
        (t * M - (r₀ + 1) + j + 1).factorization p)
  have hb1 : 2 * bad₁.card < N := hN₁ N (le_trans (le_max_left N₁ N₂) (le_max_left _ _))
  have hb2 : 2 * bad₂.card < N := hN₂ N (le_trans (le_max_right N₁ N₂) (le_max_left _ _))
  have hcard_lt : (bad₁ ∪ bad₂).card < (Finset.Icc 1 N).card := by
    have h1' : (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le bad₁ bad₂
    have h2' : (Finset.Icc 1 N).card = N := by simp
    omega
  have hnot_sub : ¬ Finset.Icc 1 N ⊆ bad₁ ∪ bad₂ := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨t, htIcc, ht_not⟩ := Finset.not_subset.mp hnot_sub
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp htIcc).1
  have ht_not1 : t ∉ bad₁ := fun h => ht_not (Finset.mem_union_left _ h)
  have ht_not2 : t ∉ bad₂ := fun h => ht_not (Finset.mem_union_right _ h)
  let a := t * M - (r₀ + 1)
  have htM_ge : r₀ + 1 < t * M := by
    have : M ≤ t * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  refine ⟨a, 1, by omega, ?_⟩
  intro j hj
  rw [one_mul]
  have hj₀ : j < r₀ := by omega
  let m := a + j + 1
  have hm_ne : m ≠ 0 := by omega
  have hcb_ne : m.centralBinom ≠ 0 := Nat.ne_of_gt (Nat.centralBinom_pos m)
  rw [← Nat.factorization_le_iff_dvd hm_ne hcb_ne]
  intro p
  by_cases hp : p.Prime
  · rw [centralBinom_factorization_eq_carries hp]
    by_cases hple : p ≤ r₀
    · apply small_prime_le_carries hr₀ hp (u := r₀ - j) (by omega) (by omega)
      have hsum : m + (r₀ - j) = t * M := by dsimp [m, a]; omega
      rw [hsum]
      exact dvd_mul_of_dvd_right (hM_pow p hp hple) t
    · have hpgt : r₀ < p := by omega
      by_cases hv0 : m.factorization p = 0
      · omega
      · by_cases hv1 : m.factorization p = 1
        · have hcar : carries p m ≠ 0 := by
            intro hc0
            exact ht_not1 (Finset.mem_filter.mpr ⟨htIcc, p, hp, hpgt, j, hj₀, hv1, hc0⟩)
          omega
        · have hv2 : 2 ≤ m.factorization p := by omega
          by_contra hlt
          have hlt' : carries p m < m.factorization p := by omega
          exact ht_not2 (Finset.mem_filter.mpr ⟨htIcc, p, hp, hpgt, j, hj₀, hv2, hlt'⟩)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1
