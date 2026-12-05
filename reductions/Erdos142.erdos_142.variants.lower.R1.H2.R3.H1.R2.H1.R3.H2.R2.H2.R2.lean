import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R3.H2.R2.H2
-- Credit: @drdedge

/-!
# Dyadic-to-ternary base-change reduction for asymptotic r k (2^m) (k >= 5)

Reduces the asymptotic dyadic extremal threshold `r k (2 ^ m) ≤ C * 2^m * exp (-c * m^ε)`
(`m ≥ M`, `k ≥ 5`) to the corresponding asymptotic ternary-scale threshold on `3 ^ n` (`n ≥ N₀`) (`H2`),
paired with a proved three-block interval submultiplicativity theorem `N ≤ 3 * K → r k N ≤ 3 * r k K` (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R2

open Erdos142 Real

/-- Three-block interval submultiplicativity of `r k` for `k >= 2`. -/
def H1 : Prop :=
  ∀ k K N : ℕ, 2 ≤ k → N ≤ 3 * K → r k N ≤ 3 * r k K

/-- Asymptotic ternary-scale stretched-exponential bound on `r k (3 ^ n)` for `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ N₀ : ℕ, ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ n : ℕ, N₀ ≤ n → (r k (3 ^ n) : ℝ) ≤ C * (3 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ ε)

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
  intro k K N hk hN
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_maximizer (k := k) (by omega) N
  let S₁ := S.filter (fun x => x ≤ K)
  let S₂ := S.filter (fun x => K < x ∧ x ≤ 2 * K)
  let S₃ := S.filter (fun x => 2 * K < x)
  have h12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have h13 : Disjoint S₁ S₃ := Finset.disjoint_filter.mpr fun _ _ h1 h3 => by omega
  have h23 : Disjoint S₂ S₃ := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
  have hpart : (S₁ ∪ S₂) ∪ S₃ = S := by
    ext x
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      by_cases h1 : x ≤ K
      · left; left; exact ⟨hx, h1⟩
      · by_cases h2 : x ≤ 2 * K
        · left; right; exact ⟨hx, by omega, h2⟩
        · right; exact ⟨hx, by omega⟩
  have hdisj123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  have hsum : S₁.card + S₂.card + S₃.card = S.card := by
    rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint hdisj123, hpart]
  have hB₁_sub : S₁ ⊆ Finset.Icc 1 K := by
    intro x hx
    have hxS := Finset.filter_subset _ _ hx
    have hxK := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxK⟩
  have hB₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    exact (apFree_iff (by omega : 1 < k)).mp hSfree ⟨a, d, hd, fun i hi =>
      Finset.filter_subset _ _ (hmem i hi)⟩
  let B₂ := S₂.image (fun x => x - K)
  have hinj2 : Set.InjOn (fun x => x - K) (S₂ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₂_card : B₂.card = S₂.card := Finset.card_image_of_injOn hinj2
  have hB₂_sub : B₂ ⊆ Finset.Icc 1 K := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxK := (Finset.mem_filter.mp hx).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂_free : (B₂ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    apply (apFree_iff (by omega : 1 < k)).mp hSfree
    refine ⟨a + K, d, hd, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi)) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxK := (Finset.mem_filter.mp hx).2
    have heq : a + K + i * d = x := by omega
    rwa [heq]
  let B₃ := S₃.image (fun x => x - 2 * K)
  have hinj3 : Set.InjOn (fun x => x - 2 * K) (S₃ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₃, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₃_card : B₃.card = S₃.card := Finset.card_image_of_injOn hinj3
  have hB₃_sub : B₃ ⊆ Finset.Icc 1 K := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxK := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₃_free : (B₃ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    apply (apFree_iff (by omega : 1 < k)).mp hSfree
    refine ⟨a + 2 * K, d, hd, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi)) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxK := (Finset.mem_filter.mp hx).2
    have heq : a + 2 * K + i * d = x := by omega
    rwa [heq]
  have h1_le : S₁.card ≤ r k K := card_le_r hB₁_sub hB₁_free
  have h2_le : B₂.card ≤ r k K := card_le_r hB₂_sub hB₂_free
  have h3_le : B₃.card ≤ r k K := card_le_r hB₃_sub hB₃_free
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨N₀, C, c, ε, hC, hc, hε, htern⟩ := h2 k hk
  refine ⟨max 4 (4 * N₀), 3 * C, c / (4 : ℝ) ^ ε, ε, by positivity, by positivity, hε, fun m hm => ?_⟩
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) hm
  have hmN0 : 4 * N₀ ≤ m := le_trans (le_max_right _ _) hm
  let n : ℕ := Nat.log 3 (2 ^ m)
  have h2m_ge3 : 3 ^ 1 ≤ 2 ^ m := by
    calc 3 ^ 1 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm4
  have hn1 : 1 ≤ n := Nat.le_log_of_pow_le (by norm_num : 1 < 3) h2m_ge3
  have h3n_le : 3 ^ n ≤ 2 ^ m := Nat.pow_log_le_self 3 (by positivity)
  have h2m_lt : 2 ^ m < 3 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (2 ^ m)
  have hpow_lt : 2 ^ m < 2 ^ (4 * n) := by
    calc 2 ^ m < 3 ^ (n + 1) := h2m_lt
      _ ≤ 3 ^ (2 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (2 ^ 2) ^ (2 * n) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (4 * n) := by rw [← pow_mul]; congr 1; omega
  have hm_lt_4n : m < 4 * n := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
  have hnN0 : N₀ ≤ n := by omega
  have h2m_le : 2 ^ m ≤ 3 * 3 ^ n := by
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    omega
  have hr_sub : (r k (2 ^ m) : ℝ) ≤ 3 * (r k (3 ^ n) : ℝ) := by
    exact_mod_cast h1 k (3 ^ n) (2 ^ m) (by omega) h2m_le
  have hr_tern : (r k (3 ^ n) : ℝ) ≤ C * (3 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ ε) :=
    htern n hnN0
  have h3n_r : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ m := by exact_mod_cast h3n_le
  have hmn_r : (m : ℝ) / 4 ≤ (n : ℝ) := by
    have hR : (m : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hm_lt_4n.le
    linarith
  have hrpow_le : (m : ℝ) ^ ε / (4 : ℝ) ^ ε ≤ (n : ℝ) ^ ε := by
    have h1 := Real.rpow_le_rpow (by positivity) hmn_r hε.le
    rwa [Real.div_rpow (Nat.cast_nonneg m) (by norm_num : (0 : ℝ) ≤ 4)] at h1
  have hexp_le : Real.exp (-c * (n : ℝ) ^ ε) ≤ Real.exp (-(c / (4 : ℝ) ^ ε) * (m : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr
    have hmul : c * ((m : ℝ) ^ ε / (4 : ℝ) ^ ε) ≤ c * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left hrpow_le hc.le
    linarith [show (c / (4 : ℝ) ^ ε) * (m : ℝ) ^ ε = c * ((m : ℝ) ^ ε / (4 : ℝ) ^ ε) by ring]
  calc (r k (2 ^ m) : ℝ)
      ≤ 3 * (r k (3 ^ n) : ℝ) := hr_sub
    _ ≤ 3 * (C * (3 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ ε)) := by gcongr
    _ = (3 * C) * (3 : ℝ) ^ n * Real.exp (-c * (n : ℝ) ^ ε) := by ring
    _ ≤ (3 * C) * (2 : ℝ) ^ m * Real.exp (-(c / (4 : ℝ) ^ ε) * (m : ℝ) ^ ε) := by gcongr

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R2
