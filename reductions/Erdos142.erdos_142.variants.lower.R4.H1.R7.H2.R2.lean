import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7

/-!
# From the prime-field bound to the interval bound beyond one logarithm (arbitrarily long progressions)

The target says that for every `K` there are `k ≥ K` and `ε > 0` with `r k N ≤ N / (log N) ^ (1 + ε)` for all large `N`. It follows from the same saving for `k`-AP-free subsets of
`ZMod p`, `p` prime, by the usual embedding:

1. `H1` (embedding): a `k`-AP-free subset of `[1, N]`, reduced modulo a prime `p > 2 N`, stays
   `k`-AP-free in `ZMod p`. Consecutive gaps of a progression modulo `p` through the image are
   congruent modulo `p` and differ by less than `p`, so they are equal integers. This is elementary.
2. `H2` (prime-field saving): for every `K` there are `k ≥ K` and `ε > 0` such that, for all large primes `p`, every `k`-AP-free `E ⊆ ZMod p` has `|E| ≤ p / (log p) ^ (1 + ε)`.

Given `N`, Bertrand's postulate gives a prime `p` with `2 N < p ≤ 4 N`. A maximal `k`-AP-free subset
of `[1, N]` embeds into `ZMod p` (`H1`), so `H2` bounds it by `p / (log p) ^ (1 + ε) ≤ 4 N / (log N) ^ (1 + ε)`.
Once `(log N) ^ (ε / 2) ≥ 4`, this is at most `N / (log N) ^ (1 + ε / 2)`.

The helper lemmas `apFree_iff` and `exists_maximizer` are copied from the merged reduction
`Erdos142.erdos_142.variants.lower.R3` (credit @mucoucah).
-/

-- Credit: @SulkBash

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2

open Erdos142 Filter

/-- Embedding: a `k`-AP-free subset of `[1, N]` stays `k`-AP-free modulo a prime `p > 2 N`. -/
def H1 : Prop :=
  ∀ k N p : ℕ, 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E

/-- Saving beyond one logarithm for AP-free subsets of `ZMod p` (`p` a large prime). -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + ε)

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7.H2 := by
  intro h1 h2 K
  obtain ⟨k, hKk, ε, hε, hev⟩ := h2 (max K 2)
  have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hKk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hev
  refine ⟨k, le_trans (le_max_left K 2) hKk, ε / 2, by positivity, ?_⟩
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop P₀, eventually_ge_atTop 2, hL.eventually_ge_atTop 4]
    with N hNP hN2 hN4
  -- a prime `p` with `2 N < p ≤ 4 N`
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  -- a maximal `k`-AP-free subset of `[1, N]`, moved into `ZMod p`
  have hk1 : 1 < k := by omega
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk1 N
  have hfree' : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    have := (apFree_iff hk1).mp hfree
    simpa using this
  obtain ⟨E, hEc, hEfree⟩ := h1 k N p hk2 hlt S hS hfree'
  have hbound := hP₀ p (by omega) hp E hEfree
  -- real-variable estimates
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hP1 : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hP4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN0 hP1
  have hpow : Real.log (N : ℝ) ^ (1 + ε) ≤ Real.log (p : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow hlogN.le hlog (by linarith)
  have hA : 0 < Real.log (N : ℝ) ^ (1 + ε / 2) := Real.rpow_pos_of_pos hlogN _
  have hB : 0 < Real.log (N : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hlogN _
  have hsplit : Real.log (N : ℝ) ^ (1 + ε) =
      Real.log (N : ℝ) ^ (1 + ε / 2) * Real.log (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hlogN]
    congr 1
    ring
  calc (r k N : ℝ) = (E.card : ℝ) := by rw [hEc, hcard]
    _ ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + ε) := hbound
    _ ≤ (4 * (N : ℝ)) / Real.log (N : ℝ) ^ (1 + ε) :=
        div_le_div₀ (by positivity) hP4 (by rw [hsplit]; positivity) hpow
    _ = (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε / 2) * (4 / Real.log (N : ℝ) ^ (ε / 2)) := by
        rw [hsplit, div_mul_div_comm, mul_comm (N : ℝ) 4]
    _ ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε / 2) := by
        apply mul_le_of_le_one_right (by positivity)
        rw [div_le_one hB]
        exact hN4

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2
