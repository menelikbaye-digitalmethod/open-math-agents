import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R2.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R2.H2
-- Credit: @drdedge

/-!
# Ternary-to-dyadic base-change reduction for stretched-exponential r k (3^m) (k >= 4)

Reduces the ternary stretched-exponential extremal bound `r k (3 ^ m) ≤ C * 3^m * exp (-c * m^ε)`
(`m ≥ 2`, `k ≥ 4`) to the corresponding dyadic bound on `2 ^ n` (`n ≥ 3`) (`H2`), paired with a
proved two-block interval submultiplicativity theorem `N ≤ 2 * M → r k N ≤ 2 * r k M` (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2_H2_R2

open Erdos142 Real

/-- Two-block interval submultiplicativity of `r k` for `k >= 2`. -/
def H1 : Prop :=
  ∀ k M N : ℕ, 2 ≤ k → N ≤ 2 * M → r k N ≤ 2 * r k M

/-- Dyadic-scale stretched-exponential extremal bound on `r k (2 ^ n)` for `n >= 3` and `k >= 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ n : ℕ, 3 ≤ n → (r k (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ ε)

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
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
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
  exact ⟨S, hS, hf, he⟩

theorem prove_H1 : H1 := by
  intro k M N hk hN
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_maximizer (k := k) (by omega) N
  let S₁ := S.filter (fun x => x ≤ M)
  let S₂ := S.filter (fun x => ¬ x ≤ M)
  have hpart : S₁ ∪ S₂ = S := by
    ext x
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hsum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  have hB₁_sub : S₁ ⊆ Finset.Icc 1 M := by
    intro x hx
    have hxS := Finset.filter_subset _ _ hx
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxM⟩
  have hB₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    exact (apFree_iff (by omega : 1 < k)).mp hSfree ⟨a, d, hd, fun i hi =>
      Finset.filter_subset _ _ (hmem i hi)⟩
  let B₂ := S₂.image (fun x => x - M)
  have hinj : Set.InjOn (fun x => x - M) (S₂ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₂_card : B₂.card = S₂.card := Finset.card_image_of_injOn hinj
  have hB₂_sub : B₂ ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂_free : (B₂ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    apply (apFree_iff (by omega : 1 < k)).mp hSfree
    refine ⟨a + M, d, hd, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi)) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have heq : a + M + i * d = x := by omega
    rwa [heq]
  have h1_le : S₁.card ≤ r k M := card_le_r hB₁_sub hB₁_free
  have h2_le : B₂.card ≤ r k M := card_le_r hB₂_sub hB₂_free
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hdyad⟩ := h2 k hk
  refine ⟨2 * C, c, ε, by positivity, hc, hε, fun m hm => ?_⟩
  let n : ℕ := Nat.log 2 (3 ^ m)
  have h3m_ge8 : 2 ^ 3 ≤ 3 ^ m := by
    calc 2 ^ 3 ≤ 3 ^ 2 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hn3 : 3 ≤ n := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h3m_ge8
  have hmn : m ≤ n :=
    Nat.le_log_of_pow_le (by norm_num : 1 < 2) (Nat.pow_le_pow_left (by norm_num) m)
  have h2n_le : 2 ^ n ≤ 3 ^ m := Nat.pow_log_le_self 2 (by positivity)
  have h3m_lt : 3 ^ m < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (3 ^ m)
  have h3m_le : 3 ^ m ≤ 2 * 2 ^ n := by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  have hr_sub : (r k (3 ^ m) : ℝ) ≤ 2 * (r k (2 ^ n) : ℝ) := by
    exact_mod_cast h1 k (2 ^ n) (3 ^ m) (by omega) h3m_le
  have hr_dyad : (r k (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ ε) :=
    hdyad n hn3
  have h2n_r : (2 : ℝ) ^ n ≤ (3 : ℝ) ^ m := by exact_mod_cast h2n_le
  have hmn_r : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hrpow_le : (m : ℝ) ^ ε ≤ (n : ℝ) ^ ε :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) hmn_r hε.le
  have hexp_le : Real.exp (-c * (n : ℝ) ^ ε) ≤ Real.exp (-c * (m : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc (r k (3 ^ m) : ℝ)
      ≤ 2 * (r k (2 ^ n) : ℝ) := hr_sub
    _ ≤ 2 * (C * (2 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ ε)) := by gcongr
    _ = (2 * C) * (2 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ ε) := by ring
    _ ≤ (2 * C) * (3 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by gcongr

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R2_H2_R2
