import OMAStatements.S_opg_saturated_k_sperner_systems_of_minimum_size

-- Reduction opg-saturated-k-sperner-systems-of-minimum-size.R1 (Morrison, Noel and Scott, c > 1/2)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- * H1: the single-layer extraction of Morrison, Noel and Scott (On saturated k-Sperner systems,
--   Electron. J. Combin. 21(3) 2014, arXiv:1402.5646, Claim 8 and Lemmas 11, 13, 17). If the ground
--   set has more than `2 ^ |𝓕|` points, two points are not separated by `𝓕`; the middle layer
--   `A_i`, `i = (k - 1) / 2`, of the canonical decomposition of `𝓕` is a saturated antichain, and
--   its members avoiding the pair (`𝓟`) together with the complements of the members containing it
--   (`𝓠`) form a cross-intersecting dual pair: every set contains a member of `𝓟` or misses a
--   member of `𝓠`, and all members have size at least `i`.
-- * H2: the open core, in dual-pair form (the MNS Section 3.2 question on saturated antichains): a
--   cross-intersecting dual pair whose members all have size at least `r` has at least `2 ^ (d r)`
--   members, for some `d > 1` and all large `r`. The Fredman-Khachiyan union bound gives `d = 1`.
--
-- The glue takes `c = d / 2`. When `n ≤ 2 ^ |𝓕|`, the choice of `n₀` already forces `|𝓕|` to be
-- large; otherwise H1 and H2 give `|𝓕| ≥ 2 ^ (d (k - 1) / 2)`.

namespace OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1

lemma f_tendsto (R : ℕ) :
    Filter.Tendsto (fun k : ℕ => if 2 * R + 2 ≤ k then -2 / (k : ℝ) else -1) Filter.atTop (nhds 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat (-2 : ℝ)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * R + 2)] with k hk
  simp [hk]

lemma caseA (c : ℝ) (hc : 0 < c) (k N : ℕ) (x : ℝ) (hx : x ≤ 1)
    (hN : 2 ^ (⌈c⌉₊ * k) ≤ N) : (2 : ℝ) ^ (x * c * k) ≤ N := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : x * c * k ≤ ((⌈c⌉₊ * k : ℕ) : ℝ) := by
    push_cast
    have h2 := Nat.le_ceil c
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 hx) hc.le) hk
    have h4 := mul_nonneg (sub_nonneg.2 h2) hk
    nlinarith
  calc (2 : ℝ) ^ (x * c * k) ≤ (2 : ℝ) ^ (((⌈c⌉₊ * k : ℕ)) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = ((2 ^ (⌈c⌉₊ * k) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ N := by exact_mod_cast hN

lemma caseB (d : ℝ) (hd : 1 < d) (k r : ℕ) (hk : 2 ≤ k) (hr : k ≤ 2 * r + 2) (M : ℝ)
    (hM : (2 : ℝ) ^ (d * r) ≤ M) : (2 : ℝ) ^ ((1 + -2 / (k : ℝ)) * (d / 2) * k) ≤ M := by
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hM
  have hk0 : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have h2 : (-2 / (k : ℝ)) * k = -2 := div_mul_cancel₀ (-2) hk0.ne'
  have h3 : (1 + -2 / (k : ℝ)) * (d / 2) * k = d * ((k : ℝ) - 2) / 2 := by
    linear_combination (d / 2) * h2
  rw [h3]
  have h4 : (k : ℝ) ≤ 2 * r + 2 := by exact_mod_cast hr
  have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ d) (by linarith : (0 : ℝ) ≤ 2 * r + 2 - k)
  nlinarith

/-- The Morrison-Noel-Scott extraction of a cross-intersecting dual pair of width `(k - 1) / 2`
from a middle layer, when the ground set has more than `2 ^ |𝓕|` points. -/
def H1 : Prop :=
  ∀ (k n : ℕ), 1 ≤ k → ∀ 𝓕 : Finset (Finset (Fin n)),
    OMA.S_opg_saturated_k_sperner_systems_of_minimum_size.IsSaturatedSperner k 𝓕 → 2 ^ 𝓕.card < n →
    ∃ 𝓟 𝓠 : Finset (Finset (Fin n)), 𝓟.card + 𝓠.card ≤ 𝓕.card ∧
      (∀ P ∈ 𝓟, ∀ Q ∈ 𝓠, (P ∩ Q).Nonempty) ∧
      (∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) ∧
      (∀ P ∈ 𝓟, (k - 1) / 2 ≤ P.card) ∧ (∀ Q ∈ 𝓠, (k - 1) / 2 ≤ Q.card)

/-- The open core: wide cross-intersecting dual pairs are exponentially large with rate `d > 1`. -/
def H2 : Prop :=
  ∃ d : ℝ, 1 < d ∧ ∃ R : ℕ, ∀ r n : ℕ, R ≤ r → ∀ 𝓟 𝓠 : Finset (Finset (Fin n)),
    (∀ P ∈ 𝓟, ∀ Q ∈ 𝓠, (P ∩ Q).Nonempty) →
    (∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) →
    (∀ P ∈ 𝓟, r ≤ P.card) → (∀ Q ∈ 𝓠, r ≤ Q.card) → (2 : ℝ) ^ (d * r) ≤ 𝓟.card + 𝓠.card

theorem main : H1 → H2 → type_of% @OMA.S_opg_saturated_k_sperner_systems_of_minimum_size.main := by
  intro h1 h2
  obtain ⟨d, hd, R, hR⟩ := h2
  refine ⟨d / 2, by linarith, fun k => 2 ^ (2 ^ (⌈d / 2⌉₊ * k)),
    fun k => if 2 * R + 2 ≤ k then -2 / (k : ℝ) else -1, f_tendsto R, ?_⟩
  intro k n hk hn F hF
  beta_reduce at hn ⊢
  by_cases hA : n ≤ 2 ^ F.card
  · apply caseA (d / 2) (by linarith) k F.card
    · split_ifs with h
      · have : (0 : ℝ) ≤ 2 / k := by positivity
        have h' : -2 / (k : ℝ) = -(2 / k) := neg_div _ _
        linarith
      · norm_num
    · exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (le_trans hn hA)
  · have hA' : 2 ^ F.card < n := by omega
    obtain ⟨P, Q, hcard, hcross, hcov, hP, hQ⟩ := h1 k n hk F hF hA'
    have hcardR : ((P.card + Q.card : ℕ) : ℝ) ≤ F.card := by exact_mod_cast hcard
    push_cast at hcardR
    split_ifs with h
    · have hr : R ≤ (k - 1) / 2 := by omega
      have h5 := hR ((k - 1) / 2) n hr P Q hcross hcov hP hQ
      exact caseB d hd k ((k - 1) / 2) (by omega) (by omega) _ (le_trans h5 hcardR)
    · have hne : 1 ≤ P.card + Q.card := by
        rcases hcov ∅ with ⟨p, hp, -⟩ | ⟨q, hq, -⟩
        · have := Finset.card_pos.2 ⟨p, hp⟩
          omega
        · have := Finset.card_pos.2 ⟨q, hq⟩
          omega
      rw [show (1 + -1 : ℝ) * (d / 2) * k = 0 by ring, Real.rpow_zero]
      exact_mod_cast le_trans hne hcard

end OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1
