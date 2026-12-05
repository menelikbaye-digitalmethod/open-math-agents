import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-!
# Window decay from a partial van der Waerden theorem with C log N colours

The target R3.H2 is the reciprocal-mass decay of k-AP-free sets on windows of geometric blocks,
for every k at least four; it is the window form of r_k(N) = o(N / log N).

Covering arguments that cover the whole interval [1, N] by translates of a set S pay a factor
log N. Covering only half of it costs nothing: 2N / |S| translates suffice (H1). Greedily, while
less than half of [1, N] is covered, the uncovered set U has 2|U| > N, and among the at most
2N differences x + N - b with x in U, b in S one is taken by at least |U||S| / 2N > |S| / 4 pairs,
so one more translate covers more than |S| / 4 new points.

With H1 the density statement becomes a Ramsey statement at the sharp threshold (H2): every
colouring with ceil(C log N) colours of a set A covering at least half of [1, N] has a
monochromatic k-term progression inside A. H2 is implied by the target (some colour class has at
least N / (2 ceil(C log N)) elements, which eventually exceeds r_k(N)), so it is no stronger
than necessary.

Proof of main. Fix k and ε and put C = 3 / ε. A k-AP-free set T in the block (4 * 4^j, 5 * 4^j]
lies in [1, N] with N = 5 * 4^j. If q * |T| ≥ 2N with q = ceil(C log N), H1 covers half of
[1, N] by q translates of T; colour each covered point by a translate covering it. H2 gives a
monochromatic progression, and shifting it back by the translate of its colour gives a k-term
progression in T, a contradiction. Hence |T| < 2N / q ≤ 10 * 4^j / (C j), the reciprocal mass of
the block is at most ε / n for j ≥ n, and the n blocks of the window carry mass at most ε.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15

open Erdos142 Filter Finset

/-- Log-free half cover: if q |S| ≥ 2N, then q translates of S cover at least half of [1, N]. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N → 2 * N ≤ q * S.card →
    ∃ (s t : Fin q → ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧ N ≤ 2 * A.card ∧
      ∀ x ∈ A, ∃ j : Fin q, ∃ b ∈ S, x + s j = b + t j

/-- Partial van der Waerden with C log N colours: every colouring of at least half of [1, N]
with ceil(C log N) colours has a monochromatic k-term progression, for every k ≥ 4. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ C : ℝ, 0 < C → ∀ᶠ N : ℕ in atTop,
    ∀ (c : ℕ → Fin ⌈C * Real.log (N : ℝ)⌉₊) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 N → N ≤ 2 * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A ∧ c (a + i * d) = c a

/-- log (5 * 4^j) ≥ j. -/
lemma le_log_block (j : ℕ) : (j : ℝ) ≤ Real.log ((5 * 4 ^ j : ℕ) : ℝ) := by
  have h4 : (1 : ℝ) ≤ Real.log 4 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- The covering-colouring argument: a k-AP-free set T ⊆ [1, N] satisfies q |T| < 2N whenever
every colouring of half of [1, N] with q colours has a monochromatic k-AP. -/
lemma card_lt_of_ramsey (hcov : H1) {k N q : ℕ} (hk : 1 ≤ k) (hN : 0 < N) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N) (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T)
    (hram : ∀ (c : ℕ → Fin q) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → N ≤ 2 * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A ∧ c (a + i * d) = c a) :
    q * T.card < 2 * N := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨s, t, A, hA, hAN, hAc⟩ := hcov N q T hN hT hge
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hge; omega
    · exact h
  let c : ℕ → Fin q := fun x =>
    if h : ∃ j : Fin q, ∃ b ∈ T, x + s j = b + t j then h.choose else ⟨0, hqpos⟩
  obtain ⟨a, d, hd, hmono⟩ := hram c A hA hAN
  have hspec : ∀ i < k, ∃ b ∈ T, a + i * d + s (c a) = b + t (c a) := by
    intro i hi
    have hx := hAc _ (hmono i hi).1
    have h1 : c (a + i * d) = hx.choose := by simp only [c, dif_pos hx]
    rw [← (hmono i hi).2, h1]
    exact hx.choose_spec
  obtain ⟨b0, -, h0⟩ := hspec 0 hk
  apply hfree
  refine ⟨a + s (c a) - t (c a), d, hd, fun i hi => ?_⟩
  obtain ⟨b, hb, hbe⟩ := hspec i hi
  have h0' : a + s (c a) = b0 + t (c a) := by simpa using h0
  have : a + s (c a) - t (c a) + i * d = b := by
    generalize i * d = e at hbe ⊢
    omega
  rw [this]
  exact hb

/-- The reciprocal mass of a k-AP-free set in the block (4 * 4^j, 5 * 4^j] is at most ε / n. -/
lemma block_bound (hcov : H1) {k n j : ℕ} (hk : 1 ≤ k) {C ε : ℝ} (hε : 0 < ε)
    (hCε : C * ε = 3) (hn : 1 ≤ n) (hj : n ≤ j) {T : Finset ℕ}
    (hT : ∀ x ∈ T, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T)
    (hram : ∀ (c : ℕ → Fin ⌈C * Real.log ((5 * 4 ^ j : ℕ) : ℝ)⌉₊) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 (5 * 4 ^ j) → 5 * 4 ^ j ≤ 2 * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A ∧ c (a + i * d) = c a) :
    (∑ x ∈ T, (x : ℝ)⁻¹) ≤ ε / n := by
  have hTsub : T ⊆ Finset.Icc 1 (5 * 4 ^ j) := by
    intro x hx
    have := hT x hx
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have hlt := card_lt_of_ramsey hcov hk (by positivity) hTsub hfree hram
  have hC : 0 < C := by
    by_contra h
    push Not at h
    nlinarith
  have hP : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnj : (n : ℝ) ≤ j := by exact_mod_cast hj
  have hq : C * n ≤ (⌈C * Real.log ((5 * 4 ^ j : ℕ) : ℝ)⌉₊ : ℝ) :=
    calc C * n ≤ C * Real.log ((5 * 4 ^ j : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (hnj.trans (le_log_block j)) hC.le
      _ ≤ _ := Nat.le_ceil _
  have hlt' : ((⌈C * Real.log ((5 * 4 ^ j : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) * T.card <
      2 * (5 * (4 : ℝ) ^ j) := by exact_mod_cast hlt
  have h1 : C * n * T.card < 10 * (4 : ℝ) ^ j := by
    have := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg T.card)
    linarith
  have h2 := mul_lt_mul_of_pos_right h1 hε
  have e : C * n * T.card * ε = 3 * (n * T.card) := by
    rw [show C * n * T.card * ε = (C * ε) * (n * T.card) by ring, hCε]
  rw [e] at h2
  have hterm : ∀ x ∈ T, (x : ℝ)⁻¹ ≤ (4 * (4 : ℝ) ^ j)⁻¹ := by
    intro x hx
    apply inv_anti₀ (by positivity)
    exact_mod_cast (hT x hx).1.le
  calc (∑ x ∈ T, (x : ℝ)⁻¹) ≤ T.card • (4 * (4 : ℝ) ^ j)⁻¹ :=
        Finset.sum_le_card_nsmul _ _ _ hterm
    _ = (T.card : ℝ) * (4 * (4 : ℝ) ^ j)⁻¹ := by rw [nsmul_eq_mul]
    _ ≤ ε / n := by
        rw [le_div_iff₀ hn0]
        calc (T.card : ℝ) * (4 * (4 : ℝ) ^ j)⁻¹ * n = (n * T.card) / (4 * (4 : ℝ) ^ j) := by
              ring
          _ ≤ ε := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3.H2 := by
  intro hcov hram k hk ε hε
  have hC : (0 : ℝ) < 3 / ε := by positivity
  have hCε : 3 / ε * ε = 3 := by field_simp
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hram k hk (3 / ε) hC)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn S hS hfree
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N₀ ≤ n := le_of_max_le_left hn
  have hblock : ∀ j : ℕ, n ≤ j →
      (∑ x ∈ S.filter (fun x ↦ 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j), (x : ℝ)⁻¹) ≤ ε / n := by
    intro j hj
    have hbig : N₀ ≤ 5 * 4 ^ j := by
      have : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
      omega
    have hno : ¬ ∃ a d : ℕ, 0 < d ∧
        ∀ i < k, a + i * d ∈ S.filter (fun x ↦ 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j) := by
      rintro ⟨a, d, hd, h⟩
      exact hfree ⟨a, d, hd, fun i hi ↦ (Finset.mem_filter.mp (h i hi)).1⟩
    exact block_bound hcov (by omega) hε hCε hn1 hj
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) hno (hN₀ (5 * 4 ^ j) hbig)
  calc (∑ x ∈ S, (x : ℝ)⁻¹)
      ≤ ∑ x ∈ S, ∑ j ∈ Finset.Ico n (2 * n),
          (if 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j then (x : ℝ)⁻¹ else 0) := by
        refine Finset.sum_le_sum (fun x hx ↦ ?_)
        obtain ⟨j, hj, hP⟩ := hS x hx
        calc (x : ℝ)⁻¹ = (if 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j then (x : ℝ)⁻¹ else 0) := by
              rw [if_pos hP]
          _ ≤ _ := Finset.single_le_sum
              (f := fun j ↦ if 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j then (x : ℝ)⁻¹ else 0)
              (fun i _ ↦ by split_ifs <;> positivity) hj
    _ = ∑ j ∈ Finset.Ico n (2 * n),
          ∑ x ∈ S.filter (fun x ↦ 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j), (x : ℝ)⁻¹ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
    _ ≤ ∑ _j ∈ Finset.Ico n (2 * n), ε / n :=
        Finset.sum_le_sum (fun j hj ↦ hblock j (Finset.mem_Ico.mp hj).1)
    _ = ε := by
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * n - n = n by omega]
        field_simp

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15
