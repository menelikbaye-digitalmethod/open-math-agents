import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3

/-!
# From the prime-field bound to the interval bound (`k = 4`, dyadic stretched exponential, no constant)

The target is `r 4 (2 ^ j) ≤ 2 ^ j * exp (-c * j ^ ε)` for all large `j`. It follows from the same kind of saving for `k`-AP-free subsets of
`ZMod p`, `p` prime, by the usual embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): there are `C, c, ε > 0` such that, for all large primes `p`, every 4-AP-free
   `E ⊆ ZMod p` has `|E| ≤ C * p * exp (-c * (log p) ^ ε)`.

Given `N`, Bertrand's postulate gives a prime `p` with `2 N < p ≤ 4 N`. A maximal `k`-AP-free subset
of `[1, N]` embeds into `ZMod p` (`H1`), and `H2` bounds it, losing the factor `p / 2 ^ j ≤ 4` and, since `log p ≥ j / 2`, a factor `2 ^ ε` in the exponent. The constant `4 * C` is then absorbed by halving `c` once `j ^ ε ≥ 2 log (4 C) / (c / 2 ^ ε)`.

The helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`Erdos142.erdos_142.variants.lower.R3` (credit @mucoucah).
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3_H1_R1

open Erdos142 Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Prime-field saving. -/
def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3.H1 := by
  intro h1 h2
  set k : ℕ := 4 with hk4
  obtain ⟨C, c, ε, hC, hc, hε, hev⟩ := h2
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  have ha : 0 < c / 2 ^ ε := by positivity
  refine ⟨c / 2 ^ ε / 2, ε, by positivity, hε, ?_⟩
  have hT : Tendsto (fun m : ℕ => (m : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (P₀ + 1), hT.eventually_ge_atTop (2 * Real.log (4 * C) / (c / 2 ^ ε))]
    with m hm hmT
  have h2m : m < 2 ^ m := Nat.lt_two_pow_self
  -- a prime `p` with `2 * 2 ^ m < p ≤ 4 * 2 ^ m`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ m) (by positivity)
  -- a maximal `k`-AP-free subset of `[1, 2 ^ m]`, moved into `ZMod p`
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk1 (2 ^ m)
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    have := (apFree_iff hk1).mp hfree
    simpa using this
  obtain ⟨E, hEc, hEfree⟩ := h1 k (2 ^ m) p (by omega) hlt S hS hfree'
  have hbound := hP₀ p (by omega) hp E hEfree
  -- real-variable estimates
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hP2 : (2 : ℝ) ^ m < (p : ℝ) := by
    have : 2 ^ m < p := by omega
    exact_mod_cast this
  have hP4 : (p : ℝ) ≤ 4 * (2 : ℝ) ^ m := by
    have : p ≤ 4 * 2 ^ m := by omega
    exact_mod_cast this
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogP : (m : ℝ) / 2 ≤ Real.log (p : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ m) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hP2.le
    rw [Real.log_pow] at h1
    nlinarith
  have hXA : (m : ℝ) ^ ε / 2 ^ ε ≤ Real.log (p : ℝ) ^ ε := by
    rw [← Real.div_rpow hm0.le (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) hlogP hε.le
  have hexp : Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤
      Real.exp (-(c / 2 ^ ε) * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have h1 := mul_le_mul_of_nonneg_left hXA hc.le
    have e : -(c / 2 ^ ε) * (m : ℝ) ^ ε = -(c * ((m : ℝ) ^ ε / 2 ^ ε)) := by ring
    rw [e]
    linarith
  have hdy : (r k (2 ^ m) : ℝ) ≤ 4 * C * (2 : ℝ) ^ m * Real.exp (-(c / 2 ^ ε) * (m : ℝ) ^ ε) := by
    calc (r k (2 ^ m) : ℝ) = (E.card : ℝ) := by rw [hEc, hcard]
      _ ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := hbound
      _ ≤ C * (4 * (2 : ℝ) ^ m) * Real.exp (-(c / 2 ^ ε) * (m : ℝ) ^ ε) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hP4 hC.le) hexp (Real.exp_nonneg _)
          positivity
      _ = 4 * C * (2 : ℝ) ^ m * Real.exp (-(c / 2 ^ ε) * (m : ℝ) ^ ε) := by ring
  set X := (m : ℝ) ^ ε with hXdef
  have habs : 4 * C * Real.exp (-(c / 2 ^ ε) * X) ≤ Real.exp (-(c / 2 ^ ε / 2) * X) := by
    have h4 : 4 * C = Real.exp (Real.log (4 * C)) := (Real.exp_log (by positivity)).symm
    rw [h4, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 := (div_le_iff₀ ha).mp hmT
    nlinarith
  calc (r k (2 ^ m) : ℝ) ≤ 4 * C * (2 : ℝ) ^ m * Real.exp (-(c / 2 ^ ε) * X) := hdy
    _ = (2 : ℝ) ^ m * (4 * C * Real.exp (-(c / 2 ^ ε) * X)) := by ring
    _ ≤ (2 : ℝ) ^ m * Real.exp (-(c / 2 ^ ε / 2) * X) :=
        mul_le_mul_of_nonneg_left habs (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3_H1_R1
