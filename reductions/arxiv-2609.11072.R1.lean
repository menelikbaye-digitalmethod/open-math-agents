import OMAStatements.S_arxiv_2609_11072
import Mathlib

/-!
# Reduction of arxiv-2609.11072 (Xu, Zhao: Conjecture 1.3) to the sign at `j = 0`

Write `f = Li_{k, ks}(x) / x ^ d` (`normalizedPolylog`, `d` the depth) and
`C_n^{j} = [x ^ n] (1 - x) ^ (-j) * f ^ (-ell)` (`cauchyCoeff j (k :: ks) ell n`).
Conjecture 1.3 has three claims, each for all large `n`:

* `C_n^{0} < 0`;
* `C_n^{j} > 0` for every `j ≥ 1`;
* `C_n^{j} > binom (n + j - 1) n / zeta (k, ks) ^ ell` for every `j ≥ 1`, when `k > 1`.

This file proves, with no hypothesis, that the second and the third claim follow from the first
one (`all_of_neg`). So the conjecture is reduced to the sign of `C_n^{0}`, which is split by the
convergence of the multiple zeta value:

* `H1`: `C_n^{0} < 0` for all large `n` when `k > 1` (admissible composition).
* `H2`: `C_n^{0} < 0` for all large `n` when `k = 1`.

Proved here, with no hypothesis:

* `cauchyCoeff_succ`: `C_n^{j + 1} = ∑ m ≤ n, C_m^{j}`.
* `conv_coeff`: `∑ m ≤ M, C_m^{j} * Phi (M - m) = binom (j + M) j`, where `Phi M` is the sum of
  the first `M + 1` coefficients of `f ^ ell`.
* `nestedSum_le_harmonic`, `cc_coeff_le_log`: `Phi M ≤ (1 + log (d + M + 1)) ^ (d * ell)`.
* `not_eventually_nonpos`, `eventually_pos_of_neg`: the second claim from the first one. The
  identity above with `binom (j + M) j ≥ M + 1` and `Phi M = o(M)` shows that `C^{j}` is not
  nonpositive from some point on. `C^{j}` is monotone from some point on, so it is positive from
  some point on.
* `zeta_bound_of_neg`: the third claim from the first one. `Phi` increases to a limit
  `P ≤ zeta ^ ell`, and `C_n^{j} > binom (n + j - 1) n / P` by induction on `j`.
* `all_of_neg`: the two claims together, for one composition and one `ell`.
* `hyps_of_conjecture`: the conjecture gives `H1` and `H2` back, so nothing is lost.
-/

namespace OMA.R_arxiv_2609_11072_R1

open OMA.S_arxiv_2609_11072 PowerSeries Filter

/-- The sign at `j = 0` for an admissible composition (`k > 1`, convergent multiple zeta value). -/
def H1 : Prop :=
  ∀ (k : ℕ) (ks : List ℕ) (ell : ℕ), 1 < k → (∀ e ∈ ks, 0 < e) → 0 < ell →
    ∃ N : ℕ, ∀ n ≥ N, cauchyCoeff 0 (k :: ks) ell n < 0

/-- The sign at `j = 0` for a composition with first entry `1` (divergent case). -/
def H2 : Prop :=
  ∀ (ks : List ℕ) (ell : ℕ), (∀ e ∈ ks, 0 < e) → 0 < ell →
    ∃ N : ℕ, ∀ n ≥ N, cauchyCoeff 0 (1 :: ks) ell n < 0

/-! ### Nested sums and polylogarithm coefficients -/

theorem nestedSum_cons (k : ℕ) (ks : List ℕ) (n : ℕ) :
    nestedSum (k :: ks) n = ∑ t ∈ (Finset.range n).erase 0, nestedSum ks t / (t : ℚ) ^ k := rfl

theorem polylogCoeff_cons (k : ℕ) (ks : List ℕ) (n : ℕ) :
    polylogCoeff (k :: ks) n = if n = 0 then 0 else nestedSum ks n / (n : ℚ) ^ k := rfl

theorem nestedSum_nonneg (ks : List ℕ) (n : ℕ) : 0 ≤ nestedSum ks n := by
  induction ks generalizing n with
  | nil => simp [nestedSum]
  | cons k ks ih =>
    rw [nestedSum_cons]
    exact Finset.sum_nonneg fun t _ => div_nonneg (ih t) (by positivity)

theorem nestedSum_pos (ks : List ℕ) (n : ℕ) (hn : ks.length < n) : 0 < nestedSum ks n := by
  induction ks generalizing n with
  | nil => simp [nestedSum]
  | cons k ks ih =>
    rw [nestedSum_cons]
    simp only [List.length_cons] at hn
    have hmem : n - 1 ∈ (Finset.range n).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun t => nestedSum ks t / (t : ℚ) ^ k)
      (fun t _ => div_nonneg (nestedSum_nonneg ks t) (by positivity)) hmem)
    have hpos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by
      have h : 0 < n - 1 := by omega
      exact_mod_cast h
    exact div_pos (ih (n - 1) (by omega)) (pow_pos hpos k)

theorem polylogCoeff_nonneg (k : ℕ) (ks : List ℕ) (n : ℕ) : 0 ≤ polylogCoeff (k :: ks) n := by
  rw [polylogCoeff_cons]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (nestedSum_nonneg ks n) (by positivity)

theorem polylogCoeff_pos (k : ℕ) (ks : List ℕ) (n : ℕ) (hn : ks.length < n) :
    0 < polylogCoeff (k :: ks) n := by
  rw [polylogCoeff_cons, if_neg (by omega)]
  have h : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  exact div_pos (nestedSum_pos ks n hn) (pow_pos h k)

/-- The nested sum of a composition is the sum of the polylogarithm coefficients below the
bound. -/
theorem nestedSum_eq_sum_polylogCoeff (k : ℕ) (ks : List ℕ) (n : ℕ) :
    nestedSum (k :: ks) n = ∑ t ∈ Finset.range n, polylogCoeff (k :: ks) t := by
  rw [nestedSum_cons]
  have h0 : polylogCoeff (k :: ks) 0 = 0 := by simp [polylogCoeff_cons]
  rw [← Finset.sum_erase (Finset.range n) h0]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [polylogCoeff_cons, if_neg (Finset.ne_of_mem_erase ht)]

theorem cc_harmonic_nonneg (n : ℕ) : 0 ≤ harmonic n := by
  unfold harmonic
  exact Finset.sum_nonneg fun i _ => by positivity

theorem cc_harmonic_le {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  unfold harmonic
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun i _ _ => by positivity)

theorem cc_sum_inv_le_harmonic (n : ℕ) :
    ∑ t ∈ (Finset.range n).erase 0, ((t : ℚ))⁻¹ ≤ harmonic n := by
  rw [Finset.sum_erase _ (by simp)]
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, inv_zero, add_zero]
    have h : ∑ t ∈ Finset.range m, (((t + 1 : ℕ) : ℚ))⁻¹ = harmonic m := rfl
    rw [h]
    exact cc_harmonic_le (Nat.le_succ m)

/-- A nested sum of depth `r` with positive weights is at most the `r`-th power of the harmonic
number. -/
theorem nestedSum_le_harmonic (ws : List ℕ) (hws : ∀ e ∈ ws, 0 < e) (n : ℕ) :
    nestedSum ws n ≤ harmonic n ^ ws.length := by
  induction ws generalizing n with
  | nil => simp [nestedSum]
  | cons k ks ih =>
    have hk : 0 < k := hws k (by simp)
    have hks : ∀ e ∈ ks, 0 < e := fun e he => hws e (List.mem_cons_of_mem _ he)
    rw [nestedSum_cons, List.length_cons, pow_succ]
    have hH : 0 ≤ harmonic n := cc_harmonic_nonneg n
    have step : ∀ t ∈ (Finset.range n).erase 0,
        nestedSum ks t / (t : ℚ) ^ k ≤ harmonic n ^ ks.length * ((t : ℚ))⁻¹ := by
      intro t ht
      have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
      have htn : t < n := Finset.mem_range.mp (Finset.mem_of_mem_erase ht)
      have htpos : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht0
      have h1 : nestedSum ks t ≤ harmonic n ^ ks.length :=
        (ih hks t).trans (pow_le_pow_left₀ (cc_harmonic_nonneg t) (cc_harmonic_le htn.le) _)
      have h2 : ((t : ℚ) ^ k)⁻¹ ≤ ((t : ℚ))⁻¹ :=
        inv_anti₀ (by positivity) (le_self_pow₀ htpos hk.ne')
      rw [div_eq_mul_inv]
      exact mul_le_mul h1 h2 (by positivity) (pow_nonneg hH _)
    calc ∑ t ∈ (Finset.range n).erase 0, nestedSum ks t / (t : ℚ) ^ k
        ≤ ∑ t ∈ (Finset.range n).erase 0, harmonic n ^ ks.length * ((t : ℚ))⁻¹ :=
          Finset.sum_le_sum step
      _ = harmonic n ^ ks.length * ∑ t ∈ (Finset.range n).erase 0, ((t : ℚ))⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ harmonic n ^ ks.length * harmonic n :=
          mul_le_mul_of_nonneg_left (cc_sum_inv_le_harmonic n) (pow_nonneg hH _)

/-! ### Power series: coefficients of products and of `φ * (1 - X)⁻¹` -/

theorem cc_coeff_mul_range (φ ψ : ℚ⟦X⟧) (n : ℕ) :
    coeff n (φ * ψ) = ∑ m ∈ Finset.range (n + 1), coeff m φ * coeff (n - m) ψ := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => coeff p.1 φ * coeff p.2 ψ) n

/-- The coefficients of `φ * (1 + X + X ^ 2 + ⋯)` are the sums of the first coefficients
of `φ`. -/
theorem cc_coeff_mul_one (φ : ℚ⟦X⟧) (n : ℕ) :
    coeff n (φ * mk 1) = ∑ m ∈ Finset.range (n + 1), coeff m φ := by
  rw [cc_coeff_mul_range]
  simp [coeff_mk]

theorem cc_coeff_mul_nonneg {φ ψ : ℚ⟦X⟧} (hφ : ∀ n, 0 ≤ coeff n φ) (hψ : ∀ n, 0 ≤ coeff n ψ)
    (n : ℕ) : 0 ≤ coeff n (φ * ψ) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hφ p.1) (hψ p.2)

theorem cc_coeff_mul_pos {φ ψ : ℚ⟦X⟧} (hφ : ∀ n, 0 < coeff n φ) (hψ : ∀ n, 0 < coeff n ψ)
    (n : ℕ) : 0 < coeff n (φ * ψ) := by
  rw [coeff_mul]
  exact Finset.sum_pos (fun p _ => mul_pos (hφ p.1) (hψ p.2)) ⟨(0, n), by simp⟩

theorem cc_coeff_pow_nonneg {φ : ℚ⟦X⟧} (hφ : ∀ n, 0 ≤ coeff n φ) (ell n : ℕ) :
    0 ≤ coeff n (φ ^ ell) := by
  induction ell generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ]
    exact cc_coeff_mul_nonneg ih hφ n

theorem cc_coeff_pow_pos {φ : ℚ⟦X⟧} (hφ : ∀ n, 0 < coeff n φ) {ell : ℕ} (hell : 0 < ell)
    (n : ℕ) : 0 < coeff n (φ ^ ell) := by
  induction ell generalizing n with
  | zero => exact absurd hell (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hφ n
    · rw [pow_succ]
      exact cc_coeff_mul_pos (fun i => ih hm i) hφ n

theorem cc_coeff_mul_one_nonneg {φ : ℚ⟦X⟧} (hφ : ∀ n, 0 ≤ coeff n φ) (n : ℕ) :
    0 ≤ coeff n (φ * mk 1) := by
  rw [cc_coeff_mul_one]
  exact Finset.sum_nonneg fun i _ => hφ i

theorem cc_coeff_mul_one_pos {φ : ℚ⟦X⟧} (hφ : ∀ n, 0 < coeff n φ) (n : ℕ) :
    0 < coeff n (φ * mk 1) := by
  rw [cc_coeff_mul_one]
  exact Finset.sum_pos (fun i _ => hφ i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩

theorem cc_coeff_mul_one_mono {φ : ℚ⟦X⟧} (hφ : ∀ n, 0 ≤ coeff n φ) {m n : ℕ} (h : m ≤ n) :
    coeff m (φ * mk 1) ≤ coeff n (φ * mk 1) := by
  rw [cc_coeff_mul_one, cc_coeff_mul_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hφ i)

theorem cc_coeff_mul_one_lt_succ {φ : ℚ⟦X⟧} (hφ : ∀ n, 0 < coeff n φ) (n : ℕ) :
    coeff n (φ * mk 1) < coeff (n + 1) (φ * mk 1) := by
  rw [cc_coeff_mul_one φ (n + 1), Finset.sum_range_succ, ← cc_coeff_mul_one]
  linarith [hφ (n + 1)]

/-- For series with nonnegative coefficients, the sum of the first coefficients of a product is
at most the product of the sums. -/
theorem cc_coeff_mul_mul_one_le {φ ψ : ℚ⟦X⟧} (hφ : ∀ n, 0 ≤ coeff n φ)
    (hψ : ∀ n, 0 ≤ coeff n ψ) (M : ℕ) :
    coeff M (φ * ψ * mk 1) ≤ coeff M (φ * mk 1) * coeff M (ψ * mk 1) := by
  have h : φ * ψ * mk 1 = ψ * (φ * mk 1) := by ring
  rw [h, cc_coeff_mul_range]
  calc ∑ m ∈ Finset.range (M + 1), coeff m ψ * coeff (M - m) (φ * mk 1)
      ≤ ∑ m ∈ Finset.range (M + 1), coeff m ψ * coeff M (φ * mk 1) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          (cc_coeff_mul_one_mono hφ (Nat.sub_le M m)) (hψ m)
    _ = coeff M (φ * mk 1) * coeff M (ψ * mk 1) := by
        rw [← Finset.sum_mul, cc_coeff_mul_one ψ, mul_comm]

theorem cc_coeff_pow_mul_one_le {φ : ℚ⟦X⟧} (hφ : ∀ n, 0 ≤ coeff n φ) (ell M : ℕ) :
    coeff M (φ ^ ell * mk 1) ≤ coeff M (φ * mk 1) ^ ell := by
  induction ell with
  | zero => simp [coeff_mk]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (cc_coeff_mul_mul_one_le (cc_coeff_pow_nonneg hφ m) hφ M).trans
      (mul_le_mul_of_nonneg_right ih (cc_coeff_mul_one_nonneg hφ M))

theorem cc_succ_le_choose (i M : ℕ) : M + 1 ≤ (i + 1 + M).choose (i + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h : i + 1 + (M + 1) = (i + 1 + M) + 1 := by omega
    rw [h, Nat.choose_succ_succ']
    have hp := Nat.choose_pos (show i ≤ i + 1 + M by omega)
    omega

/-! ### The Cauchy numbers as coefficients -/

theorem cc_inv_one_sub_pow (j : ℕ) : ((1 - X : ℚ⟦X⟧) ^ j)⁻¹ = (mk 1 : ℚ⟦X⟧) ^ j := by
  have h : constantCoeff ((1 - X : ℚ⟦X⟧) ^ j) ≠ 0 := by simp
  exact ((PowerSeries.eq_inv_iff_mul_eq_one h).mpr
    (by rw [← mul_pow, mk_one_mul_one_sub_eq_one, one_pow])).symm

theorem cauchyCoeff_eq (j : ℕ) (ws : List ℕ) (ell n : ℕ) :
    cauchyCoeff j ws ell n =
      coeff n ((mk 1 : ℚ⟦X⟧) ^ j * ((normalizedPolylog ws)⁻¹) ^ ell) := by
  unfold cauchyCoeff
  rw [cc_inv_one_sub_pow]

/-- `C_n^{j + 1} = ∑ m ≤ n, C_m^{j}`. -/
theorem cauchyCoeff_succ (j : ℕ) (ws : List ℕ) (ell n : ℕ) :
    cauchyCoeff (j + 1) ws ell n = ∑ m ∈ Finset.range (n + 1), cauchyCoeff j ws ell m := by
  have h : (mk 1 : ℚ⟦X⟧) ^ (j + 1) * ((normalizedPolylog ws)⁻¹) ^ ell =
      (mk 1 : ℚ⟦X⟧) ^ j * ((normalizedPolylog ws)⁻¹) ^ ell * mk 1 := by ring
  rw [cauchyCoeff_eq, h, cc_coeff_mul_one]
  exact Finset.sum_congr rfl fun m _ => (cauchyCoeff_eq j ws ell m).symm

theorem coeff_normalizedPolylog (ws : List ℕ) (n : ℕ) :
    coeff n (normalizedPolylog ws) = polylogCoeff ws (n + ws.length) := by
  unfold normalizedPolylog
  rw [coeff_mk]

theorem cc_conv_identity (j : ℕ) (ws : List ℕ) (ell : ℕ)
    (h0 : constantCoeff (normalizedPolylog ws) ≠ 0) :
    ((mk 1 : ℚ⟦X⟧) ^ j * ((normalizedPolylog ws)⁻¹) ^ ell) *
        ((normalizedPolylog ws) ^ ell * mk 1) = (mk 1 : ℚ⟦X⟧) ^ (j + 1) := by
  have h1 : ((normalizedPolylog ws)⁻¹) ^ ell * (normalizedPolylog ws) ^ ell = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ h0, one_pow]
  calc ((mk 1 : ℚ⟦X⟧) ^ j * ((normalizedPolylog ws)⁻¹) ^ ell) *
        ((normalizedPolylog ws) ^ ell * mk 1)
      = (mk 1 : ℚ⟦X⟧) ^ j *
          (((normalizedPolylog ws)⁻¹) ^ ell * (normalizedPolylog ws) ^ ell) * mk 1 := by ring
    _ = (mk 1 : ℚ⟦X⟧) ^ (j + 1) := by rw [h1, mul_one, pow_succ]

/-- `∑ m ≤ M, C_m^{j} * Phi (M - m) = binom (j + M) j`, with `Phi` the sums of the first
coefficients of `f ^ ell`. -/
theorem conv_coeff (j : ℕ) (ws : List ℕ) (ell : ℕ)
    (h0 : constantCoeff (normalizedPolylog ws) ≠ 0) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), cauchyCoeff j ws ell m *
        coeff (M - m) ((normalizedPolylog ws) ^ ell * mk 1) = ((j + M).choose j : ℚ) := by
  have h : coeff M (((mk 1 : ℚ⟦X⟧) ^ j * ((normalizedPolylog ws)⁻¹) ^ ell) *
      ((normalizedPolylog ws) ^ ell * mk 1)) = coeff M ((mk 1 : ℚ⟦X⟧) ^ (j + 1)) := by
    rw [cc_conv_identity j ws ell h0]
  rw [cc_coeff_mul_range, mk_one_pow_eq_mk_choose_add, coeff_mk] at h
  rw [← h]
  exact Finset.sum_congr rfl fun m _ => by rw [cauchyCoeff_eq]

/-! ### Size of the sums of the first coefficients of `f ^ ell` -/

theorem cc_coeff_normalized_le (k : ℕ) (ks : List ℕ) (M : ℕ) :
    coeff M (normalizedPolylog (k :: ks) * mk 1) ≤
      ∑ t ∈ Finset.range ((k :: ks).length + (M + 1)), polylogCoeff (k :: ks) t := by
  rw [cc_coeff_mul_one,
    Finset.sum_range_add (fun t => polylogCoeff (k :: ks) t) (k :: ks).length (M + 1)]
  have h0 : 0 ≤ ∑ t ∈ Finset.range (k :: ks).length, polylogCoeff (k :: ks) t :=
    Finset.sum_nonneg fun t _ => polylogCoeff_nonneg k ks t
  have h1 : ∑ m ∈ Finset.range (M + 1), coeff m (normalizedPolylog (k :: ks)) =
      ∑ x ∈ Finset.range (M + 1), polylogCoeff (k :: ks) ((k :: ks).length + x) :=
    Finset.sum_congr rfl fun m _ => by rw [coeff_normalizedPolylog, add_comm]
  rw [h1]
  linarith

theorem cc_coeff_normalized_nonneg (k : ℕ) (ks : List ℕ) (n : ℕ) :
    0 ≤ coeff n (normalizedPolylog (k :: ks)) := by
  rw [coeff_normalizedPolylog]
  exact polylogCoeff_nonneg k ks _

/-- `Phi M ≤ (1 + log (d + M + 1)) ^ (d * ell)`. -/
theorem cc_coeff_le_log (k : ℕ) (ks : List ℕ) (hws : ∀ e ∈ k :: ks, 0 < e) (ell M : ℕ) :
    ((coeff M (normalizedPolylog (k :: ks) ^ ell * mk 1) : ℚ) : ℝ) ≤
      (1 + Real.log (((k :: ks).length + (M + 1) : ℕ) : ℝ)) ^ ((k :: ks).length * ell) := by
  have hf := cc_coeff_normalized_nonneg k ks
  have h1 := cc_coeff_pow_mul_one_le hf ell M
  have h2 := cc_coeff_normalized_le k ks M
  rw [← nestedSum_eq_sum_polylogCoeff] at h2
  have h3 := nestedSum_le_harmonic (k :: ks) hws ((k :: ks).length + (M + 1))
  have h4 : coeff M (normalizedPolylog (k :: ks) ^ ell * mk 1) ≤
      (harmonic ((k :: ks).length + (M + 1)) ^ (k :: ks).length) ^ ell :=
    h1.trans (pow_le_pow_left₀ (cc_coeff_mul_one_nonneg hf M) (h2.trans h3) ell)
  have h5 : ((coeff M (normalizedPolylog (k :: ks) ^ ell * mk 1) : ℚ) : ℝ) ≤
      (((harmonic ((k :: ks).length + (M + 1)) : ℚ) : ℝ) ^ (k :: ks).length) ^ ell := by
    exact_mod_cast h4
  refine h5.trans ?_
  rw [← pow_mul]
  exact pow_le_pow_left₀ (by exact_mod_cast cc_harmonic_nonneg _) (harmonic_le_one_add_log _) _

/-- `Phi M ≤ zeta ^ ell` when the multiple zeta series converges. -/
theorem cc_coeff_le_zeta (k : ℕ) (ks : List ℕ)
    (hs : Summable fun n : ℕ => (polylogCoeff (k :: ks) n : ℝ)) (ell M : ℕ) :
    ((coeff M (normalizedPolylog (k :: ks) ^ ell * mk 1) : ℚ) : ℝ) ≤
      multipleZeta (k :: ks) ^ ell := by
  have hf := cc_coeff_normalized_nonneg k ks
  have h1 := cc_coeff_pow_mul_one_le hf ell M
  have h2 := cc_coeff_normalized_le k ks M
  have h4 : coeff M (normalizedPolylog (k :: ks) ^ ell * mk 1) ≤
      (∑ t ∈ Finset.range ((k :: ks).length + (M + 1)), polylogCoeff (k :: ks) t) ^ ell :=
    h1.trans (pow_le_pow_left₀ (cc_coeff_mul_one_nonneg hf M) h2 ell)
  have h5 : ((coeff M (normalizedPolylog (k :: ks) ^ ell * mk 1) : ℚ) : ℝ) ≤
      (∑ t ∈ Finset.range ((k :: ks).length + (M + 1)), (polylogCoeff (k :: ks) t : ℝ)) ^ ell := by
    exact_mod_cast h4
  have hnn : ∀ t : ℕ, (0 : ℝ) ≤ (polylogCoeff (k :: ks) t : ℝ) := fun t => by
    exact_mod_cast polylogCoeff_nonneg k ks t
  refine h5.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun t _ => hnn t) ?_ ell)
  exact hs.sum_le_tsum _ fun t _ => hnn t

/-- `(1 + log (d + M + 1)) ^ p` is `o(M)`. -/
theorem cc_log_pow_sublinear (d p : ℕ) (S : ℝ) (n₀ : ℕ) :
    ∃ M ≥ n₀, S * (1 + Real.log ((d + (M + 1) : ℕ) : ℝ)) ^ p < (M : ℝ) + 1 := by
  have hT : Tendsto (fun x : ℝ => Real.log x ^ p / ((Real.exp 1)⁻¹ * x + (-(d : ℝ)))) atTop
      (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop _ _ p (inv_ne_zero (Real.exp_pos 1).ne')
  have hy : Tendsto (fun M : ℕ => Real.exp 1 * (((d + (M + 1) : ℕ) : ℝ))) atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop (Real.exp_pos 1)
    exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun M => (by omega : M ≤ d + (M + 1))) tendsto_id)
  have hc := hT.comp hy
  have hS : (0 : ℝ) < |S| + 1 := by positivity
  have hev := hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (|S| + 1) by positivity))
  obtain ⟨M, hM1, hM2⟩ := (hev.and (eventually_ge_atTop n₀)).exists
  refine ⟨M, hM2, ?_⟩
  simp only [Function.comp_apply] at hM1
  have hx1 : (1 : ℝ) ≤ ((d + (M + 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ d + (M + 1))
  have hpos : (0 : ℝ) < ((d + (M + 1) : ℕ) : ℝ) := by linarith
  have hlog : Real.log (Real.exp 1 * ((d + (M + 1) : ℕ) : ℝ)) =
      1 + Real.log ((d + (M + 1) : ℕ) : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp]
  have hden : (Real.exp 1)⁻¹ * (Real.exp 1 * ((d + (M + 1) : ℕ) : ℝ)) + (-(d : ℝ)) =
      (M : ℝ) + 1 := by
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', one_mul]
    push_cast
    ring
  rw [hlog, hden, div_lt_div_iff₀ (by positivity) hS] at hM1
  have hB : 0 ≤ (1 + Real.log ((d + (M + 1) : ℕ) : ℝ)) ^ p :=
    pow_nonneg (by linarith [Real.log_nonneg hx1]) p
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_abs_self S)) hB, abs_nonneg S]

/-! ### Real sequences: positivity and the lower bound from the sign at `j = 0` -/

/-- A sequence whose convolution with a nonnegative, monotone, sublinear sequence is at least
`M + 1` is not nonpositive from some point on. -/
theorem not_eventually_nonpos (t Φ : ℕ → ℝ) (hΦ0 : ∀ n, 0 ≤ Φ n) (hΦm : Monotone Φ)
    (hconv : ∀ M : ℕ, (M : ℝ) + 1 ≤ ∑ m ∈ Finset.range (M + 1), t m * Φ (M - m))
    (hsub : ∀ (S : ℝ) (n₀ : ℕ), ∃ M ≥ n₀, S * Φ M < (M : ℝ) + 1) (n₀ : ℕ)
    (hneg : ∀ n ≥ n₀, t n ≤ 0) : False := by
  obtain ⟨M, hM, hlt⟩ := hsub (∑ m ∈ Finset.range n₀, |t m|) n₀
  have h1 := hconv M
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : n₀ ≤ M + 1)] at h1
  have h2 : ∑ m ∈ Finset.Ico n₀ (M + 1), t m * Φ (M - m) ≤ 0 :=
    Finset.sum_nonpos fun m hm =>
      mul_nonpos_iff.mpr (Or.inr ⟨hneg m (Finset.mem_Ico.mp hm).1, hΦ0 _⟩)
  have h3 : ∑ m ∈ Finset.range n₀, t m * Φ (M - m) ≤
      (∑ m ∈ Finset.range n₀, |t m|) * Φ M := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    calc t m * Φ (M - m) ≤ |t m| * Φ (M - m) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hΦ0 _)
      _ ≤ |t m| * Φ M := mul_le_mul_of_nonneg_left (hΦm (Nat.sub_le M m)) (abs_nonneg _)
  linarith

/-- If `t 0` is negative from some point on, `t (j + 1)` is the sequence of sums of `t j`, and
no `t (j + 1)` is nonpositive from some point on, then every `t (j + 1)` is positive from some
point on. -/
theorem eventually_pos_of_neg (t : ℕ → ℕ → ℝ)
    (hrec : ∀ j n, t (j + 1) (n + 1) = t (j + 1) n + t j (n + 1))
    (hne : ∀ j n₀, (∀ n ≥ n₀, t (j + 1) n ≤ 0) → False)
    (N : ℕ) (hN : ∀ n ≥ N, t 0 n < 0) (j : ℕ) : ∃ N' : ℕ, ∀ n ≥ N', 0 < t (j + 1) n := by
  induction j with
  | zero =>
    refine ⟨N, fun n hn => ?_⟩
    by_contra hcon
    refine hne 0 n fun m hm => ?_
    induction m, hm using Nat.le_induction with
    | base => exact not_lt.mp hcon
    | succ m hm ih =>
      have h1 := hrec 0 m
      have h2 := hN (m + 1) (by omega)
      linarith
  | succ j ih =>
    obtain ⟨N', hN'⟩ := ih
    by_contra hcon
    refine hne (j + 1) N' fun m hm => ?_
    by_contra hpos
    refine hcon ⟨m, fun n hn => ?_⟩
    induction n, hn using Nat.le_induction with
    | base => exact not_le.mp hpos
    | succ n hn ih2 =>
      have h1 := hrec (j + 1) n
      have h2 := hN' (n + 1) (by omega)
      linarith

/-- If `t 0` is negative from some point on and `Phi` increases to `P`, then
`t (j + 1) n > binom (j + n) j / P` for all large `n`. -/
theorem zeta_bound_of_neg (t : ℕ → ℕ → ℝ) (Φ : ℕ → ℝ) (P : ℝ)
    (hsum : ∀ j n, t (j + 1) n = ∑ m ∈ Finset.range (n + 1), t j m)
    (hconv : ∀ j M, ∑ m ∈ Finset.range (M + 1), t j m * Φ (M - m) = ((j + M).choose j : ℝ))
    (hΦm : Monotone Φ) (hΦ0 : 0 < Φ 0) (hΦP : Φ 0 < P) (hΦlim : Tendsto Φ atTop (nhds P))
    (N : ℕ) (hN : ∀ n ≥ N, t 0 n < 0) (j : ℕ) :
    ∃ N' : ℕ, ∀ n ≥ N', ((j + n).choose j : ℝ) / P < t (j + 1) n := by
  have hP : 0 < P := hΦ0.trans hΦP
  have hΦle : ∀ n, Φ n ≤ P := fun n => hΦm.ge_of_tendsto hΦlim n
  induction j with
  | zero =>
    have key : ∀ n ≥ N, 1 ≤ t (0 + 1) n * P := by
      intro n hn
      have hT : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range (n + 1), t 0 m * Φ (M - m)) atTop
          (nhds (∑ m ∈ Finset.range (n + 1), t 0 m * P)) :=
        tendsto_finsetSum _ fun m _ =>
          (hΦlim.comp (tendsto_sub_atTop_nat m)).const_mul (t 0 m)
      rw [← Finset.sum_mul, ← hsum 0 n] at hT
      refine ge_of_tendsto hT ?_
      filter_upwards [eventually_ge_atTop n] with M hM
      have h1 := hconv 0 M
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : n + 1 ≤ M + 1)] at h1
      have h2 : ∑ m ∈ Finset.Ico (n + 1) (M + 1), t 0 m * Φ (M - m) ≤ 0 :=
        Finset.sum_nonpos fun m hm => mul_nonpos_iff.mpr (Or.inr
          ⟨(hN m (by have := (Finset.mem_Ico.mp hm).1; omega)).le,
            hΦ0.le.trans (hΦm (Nat.zero_le _))⟩)
      have hc : (((0 + M).choose 0 : ℕ) : ℝ) = 1 := by simp
      rw [hc] at h1
      linarith
    refine ⟨N, fun n hn => ?_⟩
    have h1 := key (n + 1) (by omega)
    have h2 := hsum 0 (n + 1)
    rw [Finset.sum_range_succ, ← hsum 0 n] at h2
    have h3 := hN (n + 1) (by omega)
    have h4 : t 0 (n + 1) * P < 0 := mul_neg_of_neg_of_pos h3 hP
    have hc : (((0 + n).choose 0 : ℕ) : ℝ) = 1 := by simp
    rw [hc, div_lt_iff₀ hP]
    rw [h2] at h1
    nlinarith
  | succ j ih =>
    obtain ⟨Nj, hNj⟩ := ih
    have hlow : ∀ n ≥ Nj, 1 / P < t (j + 1) n := by
      intro n hn
      refine lt_of_le_of_lt ?_ (hNj n hn)
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.choose_pos (Nat.le_add_right j n)) hP.le
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ m ∈ Finset.range Nj, |t (j + 1) m| := ⟨_, rfl⟩
    have hS0 : 0 ≤ S := by
      rw [hS]
      exact Finset.sum_nonneg fun m _ => abs_nonneg _
    have hS1 : (0 : ℝ) < S + 1 := by linarith
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / P * (P - Φ 0) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδ]
      exact mul_pos (one_div_pos.mpr hP) (sub_pos.mpr hΦP)
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = δ / (S + 1) := ⟨_, rfl⟩
    have hε0 : 0 < ε := by
      rw [hε]
      exact div_pos hδ0 hS1
    have hεmul : ε * (S + 1) = δ := by
      rw [hε]
      exact div_mul_cancel₀ δ hS1.ne'
    obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp
      (hΦlim.eventually (lt_mem_nhds (show P - ε < P by linarith)))
    refine ⟨Nj + M0, fun n hn => ?_⟩
    rw [div_lt_iff₀ hP]
    have h1 := hconv (j + 1) n
    have h2 : t (j + 1 + 1) n * P = ∑ m ∈ Finset.range (n + 1), t (j + 1) m * P := by
      rw [hsum (j + 1) n, Finset.sum_mul]
    have h3 : t (j + 1 + 1) n * P - ((j + 1 + n).choose (j + 1) : ℝ) =
        ∑ m ∈ Finset.range (n + 1), t (j + 1) m * (P - Φ (n - m)) := by
      rw [h2, ← h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : Nj ≤ n + 1)] at h3
    have h4 : δ ≤ ∑ m ∈ Finset.Ico Nj (n + 1), t (j + 1) m * (P - Φ (n - m)) := by
      have hmem : n ∈ Finset.Ico Nj (n + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun m => t (j + 1) m * (P - Φ (n - m)))
        (fun m hm => mul_nonneg
          ((one_div_pos.mpr hP).le.trans (hlow m (Finset.mem_Ico.mp hm).1).le)
          (sub_nonneg.mpr (hΦle _))) hmem)
      show δ ≤ t (j + 1) n * (P - Φ (n - n))
      rw [Nat.sub_self, hδ]
      exact mul_le_mul_of_nonneg_right (hlow n (by omega)).le (sub_nonneg.mpr hΦP.le)
    have h5 : -(S * ε) ≤ ∑ m ∈ Finset.range Nj, t (j + 1) m * (P - Φ (n - m)) := by
      rw [hS, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' : m < Nj := Finset.mem_range.mp hm
      have hΦ1 : P - Φ (n - m) ≤ ε := by
        have h := hM0 (n - m) (by omega)
        linarith
      have hΦ2 : 0 ≤ P - Φ (n - m) := sub_nonneg.mpr (hΦle _)
      have habs := neg_abs_le (t (j + 1) m)
      have habs0 := abs_nonneg (t (j + 1) m)
      nlinarith [mul_nonneg (by linarith : 0 ≤ t (j + 1) m + |t (j + 1) m|) hΦ2,
        mul_nonneg habs0 (by linarith : 0 ≤ ε - (P - Φ (n - m)))]
    have h6 : S * ε < δ := by nlinarith
    linarith

/-! ### The reduction -/

/-- For one composition and one `ell`: if `C_n^{0} < 0` for all large `n`, then `C_n^{j} > 0`
and `C_n^{j} > binom (n + j - 1) n / zeta ^ ell` for all large `n`, for every `j ≥ 1`. -/
theorem all_of_neg (k : ℕ) (ks : List ℕ) (j ell : ℕ) (hk : 0 < k) (hks : ∀ e ∈ ks, 0 < e)
    (hj : 0 < j) (hell : 0 < ell)
    (hneg : ∃ N : ℕ, ∀ n ≥ N, cauchyCoeff 0 (k :: ks) ell n < 0) :
    (∃ N : ℕ, ∀ n ≥ N,
      cauchyCoeff 0 (k :: ks) ell n < 0 ∧ 0 < cauchyCoeff j (k :: ks) ell n) ∧
    (∃ N : ℕ, ∀ n ≥ N,
      (Nat.choose (n + j - 1) n : ℝ) / multipleZeta (k :: ks) ^ ell <
        (cauchyCoeff j (k :: ks) ell n : ℝ)) := by
  obtain ⟨N, hN⟩ := hneg
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hws : ∀ e ∈ k :: ks, 0 < e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hk
    · exact hks e he
  have hfpos : ∀ n, 0 < coeff n (normalizedPolylog (k :: ks)) := fun n => by
    rw [coeff_normalizedPolylog]
    exact polylogCoeff_pos k ks _ (by simp only [List.length_cons]; omega)
  have h0 : constantCoeff (normalizedPolylog (k :: ks)) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (hfpos 0).ne'
  have hFpos : ∀ n, 0 < coeff n (normalizedPolylog (k :: ks) ^ ell) :=
    cc_coeff_pow_pos hfpos hell
  have hFnn : ∀ n, 0 ≤ coeff n (normalizedPolylog (k :: ks) ^ ell) := fun n => (hFpos n).le
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ → ℝ, ∀ i n, t i n = (cauchyCoeff i (k :: ks) ell n : ℝ) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℝ, ∀ n,
      Φ n = ((coeff n (normalizedPolylog (k :: ks) ^ ell * mk 1) : ℚ) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∀ i n, t (i + 1) n = ∑ m ∈ Finset.range (n + 1), t i m := by
    intro i n
    rw [ht, cauchyCoeff_succ]
    push_cast
    exact Finset.sum_congr rfl fun m _ => (ht i m).symm
  have hrec : ∀ i n, t (i + 1) (n + 1) = t (i + 1) n + t i (n + 1) := by
    intro i n
    rw [hsum i (n + 1), Finset.sum_range_succ, ← hsum i n]
  have hconv : ∀ i M,
      ∑ m ∈ Finset.range (M + 1), t i m * Φ (M - m) = ((i + M).choose i : ℝ) := by
    intro i M
    have h := conv_coeff i (k :: ks) ell h0 M
    have h' : ((∑ m ∈ Finset.range (M + 1), cauchyCoeff i (k :: ks) ell m *
        coeff (M - m) (normalizedPolylog (k :: ks) ^ ell * mk 1) : ℚ) : ℝ) =
        (((i + M).choose i : ℚ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [← h']
    exact Finset.sum_congr rfl fun m _ => by rw [ht, hΦ]
  have hΦmono : Monotone Φ := by
    intro a b hab
    rw [hΦ, hΦ]
    exact_mod_cast cc_coeff_mul_one_mono hFnn hab
  have hΦpos : ∀ n, 0 < Φ n := fun n => by
    rw [hΦ]
    exact_mod_cast cc_coeff_mul_one_pos hFpos n
  have hΦ01 : Φ 0 < Φ (0 + 1) := by
    rw [hΦ, hΦ]
    exact_mod_cast cc_coeff_mul_one_lt_succ hFpos 0
  have hsub : ∀ (S : ℝ) (n₀ : ℕ), ∃ M ≥ n₀, S * Φ M < (M : ℝ) + 1 := by
    intro S n₀
    obtain ⟨M, hM, hlt⟩ :=
      cc_log_pow_sublinear (k :: ks).length ((k :: ks).length * ell) |S| n₀
    refine ⟨M, hM, lt_of_le_of_lt ?_ hlt⟩
    have hb := cc_coeff_le_log k ks hws ell M
    rw [← hΦ] at hb
    exact (mul_le_mul_of_nonneg_right (le_abs_self S) (hΦpos M).le).trans
      (mul_le_mul_of_nonneg_left hb (abs_nonneg S))
  have hne : ∀ i n₀, (∀ n ≥ n₀, t (i + 1) n ≤ 0) → False := by
    intro i n₀ hle
    refine not_eventually_nonpos (t (i + 1)) Φ (fun n => (hΦpos n).le) hΦmono (fun M => ?_)
      hsub n₀ hle
    rw [hconv (i + 1) M]
    exact_mod_cast cc_succ_le_choose i M
  have hN' : ∀ n ≥ N, t 0 n < 0 := fun n hn => by
    rw [ht]
    exact_mod_cast hN n hn
  have hposall : ∀ i, ∃ N₁ : ℕ, ∀ n ≥ N₁, 0 < t (i + 1) n :=
    eventually_pos_of_neg t hrec hne N hN'
  refine ⟨?_, ?_⟩
  · obtain ⟨N₁, hN₁⟩ := hposall j'
    refine ⟨max N N₁, fun n hn => ⟨hN n (le_trans (le_max_left _ _) hn), ?_⟩⟩
    have h := hN₁ n (le_trans (le_max_right _ _) hn)
    rw [ht] at h
    exact_mod_cast h
  · by_cases hs : Summable fun n : ℕ => (polylogCoeff (k :: ks) n : ℝ)
    · have hbound : ∀ M, Φ M ≤ multipleZeta (k :: ks) ^ ell := fun M => by
        rw [hΦ]
        exact cc_coeff_le_zeta k ks hs ell M
      have hbdd : BddAbove (Set.range Φ) := ⟨_, by
        rintro _ ⟨M, rfl⟩
        exact hbound M⟩
      have hlim := tendsto_atTop_ciSup hΦmono hbdd
      have hPle : (⨆ M, Φ M) ≤ multipleZeta (k :: ks) ^ ell := ciSup_le hbound
      have hΦP : Φ 0 < ⨆ M, Φ M := lt_of_lt_of_le hΦ01 (le_ciSup hbdd (0 + 1))
      obtain ⟨N₁, hN₁⟩ := zeta_bound_of_neg t Φ (⨆ M, Φ M) hsum hconv hΦmono (hΦpos 0) hΦP
        hlim N hN' j'
      refine ⟨N₁, fun n hn => ?_⟩
      have h := hN₁ n hn
      rw [ht] at h
      have hch : (n + (j' + 1) - 1).choose n = (j' + n).choose j' := by
        rw [show n + (j' + 1) - 1 = j' + n by omega, ← Nat.choose_symm_add]
      rw [hch]
      refine lt_of_le_of_lt ?_ h
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ((hΦpos 0).trans hΦP) hPle
    · obtain ⟨N₁, hN₁⟩ := hposall j'
      refine ⟨N₁, fun n hn => ?_⟩
      have hz : multipleZeta (k :: ks) = 0 := tsum_eq_zero_of_not_summable hs
      rw [hz, zero_pow hell.ne', div_zero]
      have h := hN₁ n hn
      rw [ht] at h
      exact h

/-- Conjecture 1.3 follows from the sign at `j = 0`: `H1` for `k > 1` and `H2` for `k = 1`. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_11072.main := by
  intro h1 h2 k ks j ell hk hks hj hell
  have hneg : ∃ N : ℕ, ∀ n ≥ N, cauchyCoeff 0 (k :: ks) ell n < 0 := by
    rcases Nat.lt_or_ge 1 k with hk1 | hk1
    · exact h1 k ks ell hk1 hks hell
    · have hk' : k = 1 := by omega
      subst hk'
      exact h2 ks ell hks hell
  have h := all_of_neg k ks j ell hk hks hj hell hneg
  exact ⟨h.1, fun _ => h.2⟩

/-- The conjecture gives `H1` and `H2` back (take `j = 1`), so `H1` and `H2` together are
equivalent to it. -/
theorem hyps_of_conjecture (h : type_of% @OMA.S_arxiv_2609_11072.main) : H1 ∧ H2 := by
  refine ⟨fun k ks ell hk hks hell => ?_, fun ks ell hks hell => ?_⟩
  · obtain ⟨N, hN⟩ := (h k ks 1 ell (by omega) hks one_pos hell).1
    exact ⟨N, fun n hn => (hN n hn).1⟩
  · obtain ⟨N, hN⟩ := (h 1 ks 1 ell one_pos hks one_pos hell).1
    exact ⟨N, fun n hn => (hN n hn).1⟩

end OMA.R_arxiv_2609_11072_R1
