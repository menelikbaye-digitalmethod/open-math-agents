import OMAReductions.R_Erdos143_erdos_143_parts_i_R1

-- Reduction Erdos143.erdos_143.parts.i.R1.H2.R1 of step Erdos143.erdos_143.parts.i.R1.H2
-- Credit: @Narden91

/-!
# Dyadic-scale multiple-shadow and denominator-regime reduction for Erdős Problem 143

This reduction decomposes `Erdos143.erdos_143.parts.i.R1.H2` (the non-integer rational
reciprocal-sum bound of Koukoulopoulos-Lamzouri-Lichtman, arXiv:2502.09539) into its
small-denominator Diophantine regime (`q.den ≤ q`) and its large-denominator generic
regime (`q < q.den`), expressed via dense dyadic scales carrying the integer multiple-shadow
exclusion constraint.

Inside `main` we prove unconditionally:
1. Exact floor injectivity (`rat_floor_injOn`) and integer multiple-shadow exclusion
   (`rat_floor_mul_ne`): for distinct elements `p ≠ q` of a well-separated rational set `Q`
   and any `k ≥ 1`, the integer floors `⌊k * p⌋` and `⌊q⌋` are distinct, and any multiple
   `k * p` falling inside `[2^j, 2^(j+1))` has `k ∈ [1, 2^(j+1)]`.
2. Exact multiple-shadow covering obstruction (`shadow_disjoint_from_floors`): on every
   dyadic block `Q_j = Q ∩ [2^j, 2^(j+1))`, the integer floors of `Q_j` are disjoint from
   the multiple shadow `S_j` of earlier elements `p ∈ Q ∩ [2, 2^j)`, yielding the exact
   counting inequality `|S_j| + |Q_j| ≤ 2^j` (and in particular `|Q_j| ≤ 2^j`).
3. Dyadic partition and sparse/dense threshold splitting (`recip_sum_le_sparse_plus_dense`):
   for every threshold `η > 0`, partitioning `Q` over dyadic blocks `j ∈ [1, Nat.log 2 M]`
   bounds the total reciprocal sum by `η * Nat.log 2 M` (from `η`-sparse scales) plus the
   number of `η`-dense scales witnessing the shadow-obstruction inequality, where
   `Nat.log 2 M ≤ Real.log M / Real.log 2`.
4. Exact denominator-regime partition `Q = Q_≤ ∪ Q_>` (`(q.den : ℚ) ≤ q` vs `q < (q.den : ℚ)`),
   reducing `R1.H2` cleanly to `H1` (moderate-denominator dense-scale sparsity) and `H2`
   (large-denominator dense-scale sparsity).
-/

namespace OMA.R_Erdos143_erdos_143_parts_i_R1_H2_R1

open Finset Real
open scoped Classical

/-- Moderate-denominator dyadic-scale sparsity (`1 < q.den ≤ q`): for every density threshold
`η > 0` and proportion `δ > 0`, any well-separated set `Q` of non-integer rationals in `[2, M]`
satisfying `q.den ≤ q` has at most `δ * Nat.log 2 M` dyadic scales `j ∈ [1, Nat.log 2 M]` that
are `η`-dense and satisfy the earlier-scale multiple-shadow exclusion bound. -/
def H1 : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ Q : Finset ℚ,
      (∀ q ∈ Q, (2 : ℚ) ≤ q ∧ q ≤ (M : ℚ) ∧ 1 < q.den ∧ (q.den : ℚ) ≤ q) →
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∀ k : ℕ, 1 ≤ k → (1 : ℚ) ≤ |(k : ℚ) * p - q|) →
      (((Finset.Icc 1 (Nat.log 2 M)).filter fun j =>
        η * ((2 ^ j : ℕ) : ℝ) <
          ((Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)).card : ℝ) ∧
        ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter fun m : ℕ =>
          ∃ p ∈ Q, p < ((2 ^ j : ℕ) : ℚ) ∧
            ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ (j + 1) ∧
              (m : ℚ) ≤ (k : ℚ) * p ∧ (k : ℚ) * p < (m : ℚ) + 1).card +
          (Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)).card ≤
          2 ^ j).card : ℝ) ≤ δ * (Nat.log 2 M : ℝ)

/-- Large-denominator dyadic-scale sparsity (`q < q.den`): for every density threshold
`η > 0` and proportion `δ > 0`, any well-separated set `Q` of non-integer rationals in `[2, M]`
satisfying `q < q.den` has at most `δ * Nat.log 2 M` dyadic scales `j ∈ [1, Nat.log 2 M]` that
are `η`-dense and satisfy the earlier-scale multiple-shadow exclusion bound. -/
def H2 : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ Q : Finset ℚ,
      (∀ q ∈ Q, (2 : ℚ) ≤ q ∧ q ≤ (M : ℚ) ∧ 1 < q.den ∧ q < (q.den : ℚ)) →
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∀ k : ℕ, 1 ≤ k → (1 : ℚ) ≤ |(k : ℚ) * p - q|) →
      (((Finset.Icc 1 (Nat.log 2 M)).filter fun j =>
        η * ((2 ^ j : ℕ) : ℝ) <
          ((Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)).card : ℝ) ∧
        ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter fun m : ℕ =>
          ∃ p ∈ Q, p < ((2 ^ j : ℕ) : ℚ) ∧
            ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ (j + 1) ∧
              (m : ℚ) ≤ (k : ℚ) * p ∧ (k : ℚ) * p < (m : ℚ) + 1).card +
          (Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)).card ≤
          2 ^ j).card : ℝ) ≤ δ * (Nat.log 2 M : ℝ)

section Helpers

/-- Distinct elements of a well-separated rational set have distinct natural floors. -/
lemma rat_floor_injOn {Q : Finset ℚ}
    (hQ_ge : ∀ q ∈ Q, (2 : ℚ) ≤ q)
    (hQ_sep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∀ k : ℕ, 1 ≤ k → (1 : ℚ) ≤ |(k : ℚ) * p - q|) :
    Set.InjOn (fun q : ℚ => ⌊q⌋₊) (Q : Set ℚ) := by
  intro p hp q hq hfl
  by_contra hpq
  have h1 := hQ_sep p hp q hq hpq 1 le_rfl
  simp only [Nat.cast_one, one_mul] at h1
  have hp0 : (0 : ℚ) ≤ p := by linarith [hQ_ge p hp]
  have hq0 : (0 : ℚ) ≤ q := by linarith [hQ_ge q hq]
  have hp_lo : (⌊p⌋₊ : ℚ) ≤ p := Nat.floor_le hp0
  have hp_hi : p < (⌊p⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one p
  have hq_lo : (⌊q⌋₊ : ℚ) ≤ q := Nat.floor_le hq0
  have hq_hi : q < (⌊q⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one q
  dsimp only at hfl
  rw [hfl] at hp_lo hp_hi
  have hlt : |p - q| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Integer multiple-shadow exclusion: if `p ≠ q` belong to a well-separated rational set `Q`,
then no positive integer multiple `k * p` can share the unit interval `[m, m + 1)` with `q`. -/
lemma rat_floor_mul_disjoint {Q : Finset ℚ}
    (hQ_sep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∀ k : ℕ, 1 ≤ k → (1 : ℚ) ≤ |(k : ℚ) * p - q|)
    {p q : ℚ} (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) {k m : ℕ} (hk : 1 ≤ k)
    (hkp_lo : (m : ℚ) ≤ (k : ℚ) * p) (hkp_hi : (k : ℚ) * p < (m : ℚ) + 1)
    (hq_lo : (m : ℚ) ≤ q) (hq_hi : q < (m : ℚ) + 1) : False := by
  have hsep := hQ_sep p hp q hq hpq k hk
  have hlt : |(k : ℚ) * p - q| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith

/-- Exact multiple-shadow covering obstruction on every dyadic block `[2^j, 2^(j+1))`:
the integer floors of `Q_j = Q ∩ [2^j, 2^(j+1))` are disjoint from the multiple shadow `S_j`
of earlier elements `p ∈ Q ∩ [2, 2^j)`, so `|S_j| + |Q_j| ≤ 2^j`. -/
lemma shadow_disjoint_from_floors {Q : Finset ℚ}
    (hQ_ge : ∀ q ∈ Q, (2 : ℚ) ≤ q)
    (hQ_sep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∀ k : ℕ, 1 ≤ k → (1 : ℚ) ≤ |(k : ℚ) * p - q|)
    (j : ℕ) :
    ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter fun m : ℕ =>
      ∃ p ∈ Q, p < ((2 ^ j : ℕ) : ℚ) ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ (j + 1) ∧
          (m : ℚ) ≤ (k : ℚ) * p ∧ (k : ℚ) * p < (m : ℚ) + 1).card +
      (Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)).card ≤
      2 ^ j := by
  let I : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))
  let S := I.filter fun m : ℕ =>
    ∃ p ∈ Q, p < ((2 ^ j : ℕ) : ℚ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ (j + 1) ∧
        (m : ℚ) ≤ (k : ℚ) * p ∧ (k : ℚ) * p < (m : ℚ) + 1
  let Qj := Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)
  let F := Qj.image (fun q : ℚ => ⌊q⌋₊)
  have hF_card : F.card = Qj.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq hfl
    exact rat_floor_injOn hQ_ge hQ_sep
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hfl
  have hF_sub : F ⊆ I := by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hqQ, hq_lo, hq_hi⟩ := Finset.mem_filter.mp hq
    have hq0 : (0 : ℚ) ≤ q := by linarith [hQ_ge q hqQ]
    rw [Finset.mem_Ico]
    constructor
    · exact Nat.le_floor hq_lo
    · have hfl : (⌊q⌋₊ : ℚ) ≤ q := Nat.floor_le hq0
      have hlt : (⌊q⌋₊ : ℚ) < ((2 ^ (j + 1) : ℕ) : ℚ) := hfl.trans_lt hq_hi
      exact_mod_cast hlt
  have hS_sub : S ⊆ I := Finset.filter_subset _ _
  have hdisj : Disjoint S F := by
    rw [Finset.disjoint_left]
    intro m hmS hmF
    obtain ⟨_, p, hpQ, hp_lt, k, hk1, _, hkp_lo, hkp_hi⟩ := Finset.mem_filter.mp hmS
    obtain ⟨q, hqQj, hq_fl⟩ := Finset.mem_image.mp hmF
    obtain ⟨hqQ, hq_lo_j, _⟩ := Finset.mem_filter.mp hqQj
    have hpq : p ≠ q := by
      intro h
      rw [h] at hp_lt
      linarith
    have hq0 : (0 : ℚ) ≤ q := by linarith [hQ_ge q hqQ]
    have hq_lo : (m : ℚ) ≤ q := hq_fl ▸ Nat.floor_le hq0
    have hq_hi : q < (m : ℚ) + 1 := hq_fl ▸ Nat.lt_floor_add_one q
    exact rat_floor_mul_disjoint hQ_sep hpQ hqQ hpq hk1 hkp_lo hkp_hi hq_lo hq_hi
  have hunion : S ∪ F ⊆ I := Finset.union_subset hS_sub hF_sub
  have hcard_le : (S ∪ F).card ≤ I.card := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, hF_card] at hcard_le
  have hI_card : I.card = 2 ^ j := by
    simp only [I, Nat.card_Ico, pow_succ]
    omega
  exact hcard_le.trans_eq hI_card

/-- Every rational `q ∈ [2, M]` lies in the unique dyadic block `[2^j, 2^(j+1))` with
`j = Nat.log 2 ⌊q⌋₊ ∈ [1, Nat.log 2 M]`. -/
lemma mem_dyadic_block_of_Icc {M : ℕ} {q : ℚ} (hq2 : (2 : ℚ) ≤ q) (hqM : q ≤ (M : ℚ)) :
    Nat.log 2 ⌊q⌋₊ ∈ Finset.Icc 1 (Nat.log 2 M) ∧
    ((2 ^ (Nat.log 2 ⌊q⌋₊) : ℕ) : ℚ) ≤ q ∧
    q < ((2 ^ (Nat.log 2 ⌊q⌋₊ + 1) : ℕ) : ℚ) := by
  have hq0 : (0 : ℚ) ≤ q := by linarith
  have hfl_ge2 : 2 ≤ ⌊q⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl_leM : ⌊q⌋₊ ≤ M := Nat.floor_le_of_le hqM
  have hlog_ge1 : 1 ≤ Nat.log 2 ⌊q⌋₊ := by
    have h1 : Nat.log 2 2 ≤ Nat.log 2 ⌊q⌋₊ := Nat.log_mono_right hfl_ge2
    have h2 : Nat.log 2 2 = 1 := by decide
    omega
  have hlog_le : Nat.log 2 ⌊q⌋₊ ≤ Nat.log 2 M := Nat.log_mono_right hfl_leM
  refine ⟨Finset.mem_Icc.mpr ⟨hlog_ge1, hlog_le⟩, ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 ⌊q⌋₊ ≤ ⌊q⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h1' : ((2 ^ Nat.log 2 ⌊q⌋₊ : ℕ) : ℚ) ≤ (⌊q⌋₊ : ℚ) := by exact_mod_cast h1
    exact h1'.trans (Nat.floor_le hq0)
  · have h2 : ⌊q⌋₊ < 2 ^ (Nat.log 2 ⌊q⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊q⌋₊
    have h2' : (⌊q⌋₊ : ℚ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊q⌋₊ + 1) : ℕ) : ℚ) := by
      exact_mod_cast (show ⌊q⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊q⌋₊ + 1) by omega)
    exact (Nat.lt_floor_add_one q).trans_le h2'

/-- Reciprocal sum over a dyadic block `Q_j ⊆ [2^j, 2^(j+1))` is bounded by `|Q_j| / 2^j`. -/
lemma dyadic_block_recip_sum_le (Q : Finset ℚ) (j : ℕ) :
    ∑ q ∈ Q.filter (fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)),
      (1 : ℝ) / (q : ℝ) ≤
    ((Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)).card : ℝ) /
      ((2 ^ j : ℕ) : ℝ) := by
  let Qj := Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)
  have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  calc ∑ q ∈ Qj, (1 : ℝ) / (q : ℝ)
      ≤ ∑ _q ∈ Qj, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro q hq
        have hlo : ((2 ^ j : ℕ) : ℚ) ≤ q := (Finset.mem_filter.mp hq).2.1
        have hloR : ((2 ^ j : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlo
        exact one_div_le_one_div_of_le h2j_pos hloR
    _ = (Qj.card : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Dyadic sparse/dense decomposition: for any well-separated rational set `Q ⊆ [2, M]` and any
density threshold `η > 0`, the reciprocal sum of `Q` is bounded by `η * Nat.log 2 M` plus the
number of `η`-dense dyadic scales satisfying the earlier-scale multiple-shadow exclusion bound. -/
lemma recip_sum_le_sparse_plus_dense {M : ℕ} {Q : Finset ℚ} {η : ℝ} (hη : 0 < η)
    (hQ_mem : ∀ q ∈ Q, (2 : ℚ) ≤ q ∧ q ≤ (M : ℚ))
    (hQ_sep : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → ∀ k : ℕ, 1 ≤ k → (1 : ℚ) ≤ |(k : ℚ) * p - q|) :
    ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤
      η * (Nat.log 2 M : ℝ) +
      (((Finset.Icc 1 (Nat.log 2 M)).filter fun j =>
        η * ((2 ^ j : ℕ) : ℝ) <
          ((Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)).card : ℝ) ∧
        ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter fun m : ℕ =>
          ∃ p ∈ Q, p < ((2 ^ j : ℕ) : ℚ) ∧
            ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ (j + 1) ∧
              (m : ℚ) ≤ (k : ℚ) * p ∧ (k : ℚ) * p < (m : ℚ) + 1).card +
          (Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)).card ≤
          2 ^ j).card : ℝ) := by
  let J := Nat.log 2 M
  let scales := Finset.Icc 1 J
  let Qblock : ℕ → Finset ℚ := fun j =>
    Q.filter fun q => ((2 ^ j : ℕ) : ℚ) ≤ q ∧ q < ((2 ^ (j + 1) : ℕ) : ℚ)
  have hQ_ge : ∀ q ∈ Q, (2 : ℚ) ≤ q := fun q hq => (hQ_mem q hq).1
  have hmap : ∀ q ∈ Q, Nat.log 2 ⌊q⌋₊ ∈ scales := fun q hq =>
    (mem_dyadic_block_of_Icc (hQ_mem q hq).1 (hQ_mem q hq).2).1
  have hpart : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) =
      ∑ j ∈ scales, ∑ q ∈ Qblock j, (1 : ℝ) / (q : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun q : ℚ => (1 : ℝ) / (q : ℝ))]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext q
    simp only [Qblock, Finset.mem_filter]
    constructor
    · rintro ⟨hqQ, rfl⟩
      have hm := mem_dyadic_block_of_Icc (hQ_mem q hqQ).1 (hQ_mem q hqQ).2
      exact ⟨hqQ, hm.2.1, hm.2.2⟩
    · rintro ⟨hqQ, hlo, hhi⟩
      refine ⟨hqQ, ?_⟩
      have hq0 : (0 : ℚ) ≤ q := by linarith [hQ_ge q hqQ]
      have hfl_ge : 2 ^ j ≤ ⌊q⌋₊ := Nat.le_floor hlo
      have hfl_lt : ⌊q⌋₊ < 2 ^ (j + 1) := by
        have hfl_le : (⌊q⌋₊ : ℚ) ≤ q := Nat.floor_le hq0
        exact_mod_cast hfl_le.trans_lt hhi
      exact Nat.log_eq_of_pow_le_of_lt_pow hfl_ge hfl_lt
  let dense := scales.filter fun j =>
    η * ((2 ^ j : ℕ) : ℝ) < ((Qblock j).card : ℝ) ∧
    ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter fun m : ℕ =>
      ∃ p ∈ Q, p < ((2 ^ j : ℕ) : ℚ) ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ (j + 1) ∧
          (m : ℚ) ≤ (k : ℚ) * p ∧ (k : ℚ) * p < (m : ℚ) + 1).card +
      (Qblock j).card ≤ 2 ^ j
  let sparse := scales.filter fun j =>
    ¬ (η * ((2 ^ j : ℕ) : ℝ) < ((Qblock j).card : ℝ) ∧
      ((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter fun m : ℕ =>
        ∃ p ∈ Q, p < ((2 ^ j : ℕ) : ℚ) ∧
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ^ (j + 1) ∧
            (m : ℚ) ≤ (k : ℚ) * p ∧ (k : ℚ) * p < (m : ℚ) + 1).card +
        (Qblock j).card ≤ 2 ^ j)
  have hsplit : ∑ j ∈ scales, ∑ q ∈ Qblock j, (1 : ℝ) / (q : ℝ) =
      (∑ j ∈ dense, ∑ q ∈ Qblock j, (1 : ℝ) / (q : ℝ)) +
      (∑ j ∈ sparse, ∑ q ∈ Qblock j, (1 : ℝ) / (q : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hdense_le : ∑ j ∈ dense, ∑ q ∈ Qblock j, (1 : ℝ) / (q : ℝ) ≤ (dense.card : ℝ) := by
    calc ∑ j ∈ dense, ∑ q ∈ Qblock j, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _j ∈ dense, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          have hblk := dyadic_block_recip_sum_le Q j
          have hshad := shadow_disjoint_from_floors hQ_ge hQ_sep j
          have hcard_nat : (Qblock j).card ≤ 2 ^ j := Nat.le_of_add_left_le hshad
          have hcard_le : ((Qblock j).card : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hcard_nat
          have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
          exact hblk.trans ((div_le_one h2j_pos).mpr hcard_le)
      _ = (dense.card : ℝ) := by simp
  have hsparse_le : ∑ j ∈ sparse, ∑ q ∈ Qblock j, (1 : ℝ) / (q : ℝ) ≤ η * (J : ℝ) := by
    calc ∑ j ∈ sparse, ∑ q ∈ Qblock j, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _j ∈ sparse, η := by
          apply Finset.sum_le_sum
          intro j hj
          have hnot := (Finset.mem_filter.mp hj).2
          have hshad := shadow_disjoint_from_floors hQ_ge hQ_sep j
          have hle_eta : ((Qblock j).card : ℝ) ≤ η * ((2 ^ j : ℕ) : ℝ) := by
            by_contra hgt
            push Not at hgt
            exact hnot ⟨hgt, hshad⟩
          have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
          exact (dyadic_block_recip_sum_le Q j).trans ((div_le_iff₀ h2j_pos).mpr hle_eta)
      _ = (sparse.card : ℝ) * η := by simp
      _ ≤ (scales.card : ℝ) * η := by
          apply mul_le_mul_of_nonneg_right _ hη.le
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ = η * (J : ℝ) := by
          have hsc : scales.card = J := by simp [scales, Nat.card_Icc]
          rw [hsc, mul_comm]
  change ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ η * (J : ℝ) + (dense.card : ℝ)
  rw [hpart, hsplit]
  linarith

/-- Binary logarithm bound: for every `M ≥ 1`, `Nat.log 2 M ≤ Real.log M / Real.log 2`. -/
lemma nat_log2_le_div_log2 {M : ℕ} (hM : 1 ≤ M) :
    (Nat.log 2 M : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpow : (2 : ℕ) ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 M) ≤ (M : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 M := by positivity
  have hlog := Real.log_le_log hpos hpowR
  rw [Real.log_pow] at hlog
  exact hlog

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos143_erdos_143_parts_i_R1.H2 := by
  intro hSmall hLarge ε hε
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let η : ℝ := (ε * Real.log 2) / 4
  have hη : 0 < η := by positivity
  obtain ⟨M₁, hM₁⟩ := hSmall η η hη hη
  obtain ⟨M₂, hM₂⟩ := hLarge η η hη hη
  refine ⟨max 2 (max M₁ M₂), fun M hM Q hQ_mem hQ_sep => ?_⟩
  have hM2 : 2 ≤ M := (le_max_left 2 _).trans hM
  have hM_1 : M₁ ≤ M := ((le_max_left M₁ M₂).trans (le_max_right 2 _)).trans hM
  have hM_2 : M₂ ≤ M := ((le_max_right M₁ M₂).trans (le_max_right 2 _)).trans hM
  let Q₁ := Q.filter (fun q : ℚ => (q.den : ℚ) ≤ q)
  let Q₂ := Q.filter (fun q : ℚ => q < (q.den : ℚ))
  have hsplit : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) =
      (∑ q ∈ Q₁, (1 : ℝ) / (q : ℝ)) + (∑ q ∈ Q₂, (1 : ℝ) / (q : ℝ)) := by
    have hnot : Q.filter (fun q : ℚ => ¬ (q.den : ℚ) ≤ q) = Q₂ := by
      ext q
      simp [Q₂, not_le]
    rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  have hQ₁_mem : ∀ q ∈ Q₁, (2 : ℚ) ≤ q ∧ q ≤ (M : ℚ) ∧ 1 < q.den ∧ (q.den : ℚ) ≤ q := by
    intro q hq
    obtain ⟨hqQ, hden⟩ := Finset.mem_filter.mp hq
    exact ⟨(hQ_mem q hqQ).1, (hQ_mem q hqQ).2.1, (hQ_mem q hqQ).2.2, hden⟩
  have hQ₁_sep : ∀ p ∈ Q₁, ∀ q ∈ Q₁, p ≠ q → ∀ k : ℕ, 1 ≤ k → (1 : ℚ) ≤ |(k : ℚ) * p - q| := by
    intro p hp q hq hpq k hk
    exact hQ_sep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq k hk
  have hQ₂_mem : ∀ q ∈ Q₂, (2 : ℚ) ≤ q ∧ q ≤ (M : ℚ) ∧ 1 < q.den ∧ q < (q.den : ℚ) := by
    intro q hq
    obtain ⟨hqQ, hden⟩ := Finset.mem_filter.mp hq
    exact ⟨(hQ_mem q hqQ).1, (hQ_mem q hqQ).2.1, (hQ_mem q hqQ).2.2, hden⟩
  have hQ₂_sep : ∀ p ∈ Q₂, ∀ q ∈ Q₂, p ≠ q → ∀ k : ℕ, 1 ≤ k → (1 : ℚ) ≤ |(k : ℚ) * p - q| := by
    intro p hp q hq hpq k hk
    exact hQ_sep p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq k hk
  have hsum1 : ∑ q ∈ Q₁, (1 : ℝ) / (q : ℝ) ≤ (2 * η) * (Nat.log 2 M : ℝ) := by
    have hsp := recip_sum_le_sparse_plus_dense hη
      (fun q hq => ⟨(hQ₁_mem q hq).1, (hQ₁_mem q hq).2.1⟩) hQ₁_sep
    have hd := hM₁ M hM_1 Q₁ hQ₁_mem hQ₁_sep
    linarith
  have hsum2 : ∑ q ∈ Q₂, (1 : ℝ) / (q : ℝ) ≤ (2 * η) * (Nat.log 2 M : ℝ) := by
    have hsp := recip_sum_le_sparse_plus_dense hη
      (fun q hq => ⟨(hQ₂_mem q hq).1, (hQ₂_mem q hq).2.1⟩) hQ₂_sep
    have hd := hM₂ M hM_2 Q₂ hQ₂_mem hQ₂_sep
    linarith
  have hlog_bound := nat_log2_le_div_log2 (show 1 ≤ M by omega)
  have hmul : (4 * η) * (Nat.log 2 M : ℝ) ≤ ε * Real.log (M : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_bound (show 0 ≤ 4 * η by positivity)
    have h2 : 4 * η * (Real.log (M : ℝ) / Real.log 2) = ε * Real.log (M : ℝ) := by
      dsimp only [η]
      field_simp
    linarith
  rw [hsplit]
  linarith

end OMA.R_Erdos143_erdos_143_parts_i_R1_H2_R1
