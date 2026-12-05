import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1
import Mathlib

/-!
# Interval regularization: Roth's first step on intervals, plus window averaging

`R1.H2` asks, for every `k ≥ 4`, for `r_k(M) ≤ M / (log M) ^ (1 + ε)` at every large `M`.
This reduction performs the classical opening move of density increment arguments, "without
loss of generality there is no density increment on long intervals", and leaves as the open
part the same statement for interval-regular sets.

Call a set `T` inside a window `(t, t + L]` *upper regular* (with exponent `C`) if on every
subwindow of length `J ≥ L / (log L) ^ C` it is at most twice as dense as on the whole window.

* `H2` (interval regularization, provable). If `S ⊆ [1, M]` has `M ≤ (log M) ^ 2 |S|`, there is
  a window `(t, t + L] ⊆ [1, M]` with `M ≤ L ^ 2`, density at least `|S| / M`, on which `S` is
  upper regular. Proof: start with `(0, M]` and pass to a denser subwindow while regularity
  fails. Each step doubles the density and divides the length by at most `(log M) ^ C`. Density
  is at most `1`, so there are at most `2 log₂ log M` steps, and the final length is at least
  `M / (log M) ^ (2 C log₂ log M) ≥ √M` for large `M`, as `(log log M) ^ 2 = o (log M)`.
* `H3` (window averaging, provable). Upper regularity at scale `J` forces at least about `3/8`
  of the consecutive length-`J` windows to have density at least a quarter of the average
  (reverse Markov inequality for the window counts). So lower regularity on many windows comes
  for free; the core really concerns upper-regular sets, and the lower-regularity premise is
  kept because it is the form a later counting or Fourier argument consumes.
* `H1` (open core). For upper and lower regular `T ⊆ (t, t + L]` with
  `L < (log L) ^ (1 + ε) |T|`, the set `T` contains a `k`-term progression.

`H1` follows from `R1.H2`: after translating `T` to `[1, L]`, a `k`-AP-free `T` has
`|T| ≤ r_k(L) ≤ L / (log L) ^ (1 + ε)`, so the density premise fails. It is not trivial: random
sets of that density satisfy both regularity premises.

`main`: let `S` be an extremal `k`-AP-free set in `[1, M]` and `ε' = min ε 1 / 2`. If
`|S| > M / (log M) ^ (1 + ε')`, then `M ≤ (log M) ^ 2 |S|` and `H2` gives a window of length
`L ≥ √M`, so `log M ≤ 2 log L`. The trace `T` of `S` on it has
`L < (log M) ^ (1 + ε') |T| ≤ (log L) ^ (1 + ε) |T|`, it is upper regular by `H2` and lower
regular by `H3`, so `H1` yields a `k`-AP in `T ⊆ S`, a contradiction.

The helpers `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`lower.R3`; the exponent bookkeeping with `ε' = min ε 1 / 2` follows the reduction
`lower.R1.H2.R21` (pull request 54780, still pending; it regularizes along progressions of small
difference instead of intervals, with a different open core).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22

open Erdos142 Filter Real

/-- The open core: dense upper and lower interval-regular sets contain a `k`-term progression. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ L : ℕ in atTop,
    ∀ (t : ℕ) (T : Finset ℕ), T ⊆ Finset.Ioc t (t + L) →
      (L : ℝ) < Real.log (L : ℝ) ^ (1 + ε) * (T.card : ℝ) →
      (∀ u J : ℕ, u + J ≤ L → (L : ℝ) / Real.log (L : ℝ) ^ C ≤ (J : ℝ) →
        (T ∩ Finset.Ioc (t + u) (t + u + J)).card * L ≤ 2 * T.card * J) →
      (∀ J : ℕ, (L : ℝ) / Real.log (L : ℝ) ^ C ≤ (J : ℝ) → J ≤ L →
        3 * (L / J) ≤ 8 * ((Finset.range (L / J)).filter (fun m ↦
          T.card * J ≤ 4 * (T ∩ Finset.Ioc (t + m * J) (t + (m + 1) * J)).card * L)).card + 8) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T

/-- Interval regularization: a set of density at least `(log M) ^ (-2)` in `[1, M]` has a long
window, at least as dense, on which it has no factor-two density increment on long subwindows. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ M : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
    (M : ℝ) ≤ Real.log (M : ℝ) ^ 2 * (S.card : ℝ) →
    ∃ t L : ℕ, t + L ≤ M ∧ M ≤ L ^ 2 ∧
      S.card * L ≤ (S ∩ Finset.Ioc t (t + L)).card * M ∧
      ∀ u J : ℕ, u + J ≤ L → (L : ℝ) / Real.log (L : ℝ) ^ C ≤ (J : ℝ) →
        (S ∩ Finset.Ioc (t + u) (t + u + J)).card * L ≤
          2 * (S ∩ Finset.Ioc t (t + L)).card * J

/-- Window averaging (reverse Markov): upper regularity at scale `J` makes at least about `3/8`
of the consecutive length-`J` windows have at least a quarter of the average density. -/
def H3 : Prop :=
  ∀ (t L J : ℕ) (T : Finset ℕ), T ⊆ Finset.Ioc t (t + L) → 0 < J → J ≤ L →
    (∀ u : ℕ, u + J ≤ L → (T ∩ Finset.Ioc (t + u) (t + u + J)).card * L ≤ 2 * T.card * J) →
    3 * (L / J) ≤ 8 * ((Finset.range (L / J)).filter (fun m ↦
      T.card * J ≤ 4 * (T ∩ Finset.Ioc (t + m * J) (t + (m + 1) * J)).card * L)).card + 8

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

/-- Halving the logarithm costs at most the extra power `ε - ε'`. -/
lemma log_rpow_le {ε ε' lM lL : ℝ} (hL : 1 ≤ lM) (hεε : ε' ≤ ε / 2) (hε' : 0 < ε')
    (h2 : (2 : ℝ) ^ (1 + ε) ≤ lM ^ (ε - ε')) (hLL : lM ≤ 2 * lL) :
    lM ^ (1 + ε') ≤ lL ^ (1 + ε) := by
  have hL0 : 0 < lM := by linarith
  have hhalf : (lM / 2) ^ (1 + ε) ≤ lL ^ (1 + ε) :=
    rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hdiv : (lM / 2) ^ (1 + ε) = lM ^ (1 + ε) / 2 ^ (1 + ε) :=
    div_rpow hL0.le (by norm_num) _
  have hsplit : lM ^ (1 + ε) = lM ^ (1 + ε') * lM ^ (ε - ε') := by
    rw [← rpow_add hL0]
    congr 1
    ring
  have h2pos : (0 : ℝ) < 2 ^ (1 + ε) := rpow_pos_of_pos (by norm_num) _
  have hB : 0 < lM ^ (1 + ε') := rpow_pos_of_pos hL0 _
  have h1 : lM ^ (1 + ε') * 2 ^ (1 + ε) ≤ lM ^ (1 + ε) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left h2 hB.le
  have h3 : lM ^ (1 + ε') ≤ (lM / 2) ^ (1 + ε) := by
    rw [hdiv, le_div_iff₀ h2pos]
    exact h1
  exact h3.trans hhalf

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1.H2 := by
  intro hCore hReg hAvg k hk
  obtain ⟨ε, C, hε, hC, hev⟩ := hCore k hk
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp hev
  set ε' : ℝ := min ε 1 / 2 with hε'def
  have hε'pos : 0 < ε' := by
    rw [hε'def]
    exact half_pos (lt_min hε one_pos)
  have hε'le : ε' ≤ ε / 2 := by
    rw [hε'def]
    exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := by
    rw [hε'def]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hLog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun N : ℕ ↦ log (N : ℝ) ^ (ε - ε')) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hLog
  refine ⟨ε', hε'pos, ?_⟩
  filter_upwards [hReg C hC, eventually_ge_atTop (L0 ^ 2 + 4), hLog.eventually_ge_atTop 1,
    hPow.eventually_ge_atTop ((2 : ℝ) ^ (1 + ε))] with M hH2 hM hL1 h2
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_maximizer hk1 M
  have hSfree' := (apFree_iff hk1).mp hSfree
  rw [hScard]
  set lM := log (M : ℝ) with hlM
  have hlM0 : 0 < lM := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hB : 0 < lM ^ (1 + ε') := rpow_pos_of_pos hlM0 _
  by_contra hcase
  rw [not_le, div_lt_iff₀ hB] at hcase
  have hle2 : lM ^ (1 + ε') ≤ lM ^ ((2 : ℕ) : ℝ) :=
    rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  rw [rpow_natCast] at hle2
  have hdense : (M : ℝ) ≤ lM ^ 2 * (S.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left hle2 (Nat.cast_nonneg S.card)
    nlinarith
  obtain ⟨t, L, -, hML, hdensL, hregL⟩ := hH2 S hS hdense
  have hL2 : 2 ≤ L := by
    by_contra! h
    have : L ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hLL0 : L0 ≤ L := by
    by_contra! h
    have : L ^ 2 ≤ L0 ^ 2 := Nat.pow_le_pow_left h.le 2
    omega
  set T := S ∩ Finset.Ioc t (t + L) with hTdef
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlL : lM ≤ 2 * log (L : ℝ) := by
    have hMLR : (M : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hML
    have := log_le_log hMpos hMLR
    rwa [log_pow, Nat.cast_ofNat] at this
  have hlLpos : 0 < log (L : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < L))
  have hpowle := log_rpow_le hL1 hε'le hε'pos h2 hlL
  have hdensR : (S.card : ℝ) * (L : ℝ) ≤ (T.card : ℝ) * (M : ℝ) := by exact_mod_cast hdensL
  have hprem : (L : ℝ) < log (L : ℝ) ^ (1 + ε) * (T.card : ℝ) := by
    have h1 : (L : ℝ) * M < L * (S.card * lM ^ (1 + ε')) := mul_lt_mul_of_pos_left hcase hLpos
    have h1' : (L : ℝ) * M < lM ^ (1 + ε') * T.card * M := by
      have := mul_le_mul_of_nonneg_left hdensR hB.le
      nlinarith
    have h3 : lM ^ (1 + ε') * T.card ≤ log (L : ℝ) ^ (1 + ε) * T.card :=
      mul_le_mul_of_nonneg_right hpowle (Nat.cast_nonneg _)
    have h4 : (L : ℝ) < lM ^ (1 + ε') * T.card := lt_of_mul_lt_mul_right h1' hMpos.le
    linarith
  have hsubT : T ⊆ Finset.Ioc t (t + L) := Finset.inter_subset_right
  have hup : ∀ u J : ℕ, u + J ≤ L → (L : ℝ) / log (L : ℝ) ^ C ≤ (J : ℝ) →
      (T ∩ Finset.Ioc (t + u) (t + u + J)).card * L ≤ 2 * T.card * J := by
    intro u J huJ hJ
    have heq : T ∩ Finset.Ioc (t + u) (t + u + J) = S ∩ Finset.Ioc (t + u) (t + u + J) := by
      rw [hTdef, Finset.inter_assoc]
      congr 1
      exact Finset.inter_eq_right.mpr (Finset.Ioc_subset_Ioc (by omega) (by omega))
    rw [heq]
    exact hregL u J huJ hJ
  have hlow : ∀ J : ℕ, (L : ℝ) / log (L : ℝ) ^ C ≤ (J : ℝ) → J ≤ L →
      3 * (L / J) ≤ 8 * ((Finset.range (L / J)).filter (fun m ↦
        T.card * J ≤ 4 * (T ∩ Finset.Ioc (t + m * J) (t + (m + 1) * J)).card * L)).card + 8 := by
    intro J hJ hJL
    have hJpos : 0 < J := by
      have h0 : (0 : ℝ) < (L : ℝ) / log (L : ℝ) ^ C := div_pos hLpos (rpow_pos_of_pos hlLpos _)
      exact_mod_cast h0.trans_le hJ
    exact hAvg t L J T hsubT hJpos hJL (fun u hu => hup u J hu hJ)
  obtain ⟨a, d, hd, hmem⟩ := hL0 L hLL0 t T hsubT hprem hup hlow
  exact hSfree' ⟨a, d, hd, fun i hi =>
    Finset.mem_coe.mpr (Finset.mem_of_mem_inter_left (hmem i hi))⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22
