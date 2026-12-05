import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2
import Mathlib

/-!
Adapted from the proof of Erdos142.erdos_142.variants.lower.R51.H1.R1.H2.R1.H1 in PR #111897: for all large `N`, a set
`A ⊆ [1, N]` with `N ≤ 2 |A|` covers `[1, N]` by `⌈8 log N⌉` translates.

This is the classical greedy covering argument. The popular-shift lemma is the one of the merged
step R3.H2.R15.H1. For the uncovered set `U`, the pairs `(x, b) ∈ U × A` have
`x + N - b ∈ [0, 2N)`, so some value is taken by at least `|U| |A| / 2N ≥ |U| / 4` pairs, with
distinct `x`. That shift covers those `x`, leaving at most `3/4` of `U` uncovered. After `m`
shifts, `4^m |U| ≤ 3^m N`. Since `log (4/3) ≥ 1/4`, `m = ⌈8 log N⌉` gives `3^m N < 4^m` once
`N ≥ 2`, so nothing is left uncovered.
-/

namespace OMA.FullCoverR51

open Finset

/-- One popular shift covers at least `|U| |S| / 2N` points of `U`. -/
theorem popular (N : ℕ) (hN : 0 < N) (S U : Finset ℕ) (hS : S ⊆ Icc 1 N)
    (hU : U ⊆ Icc 1 N) :
    ∃ v : ℕ, ∃ E ⊆ U, U.card * S.card ≤ (2 * N) * E.card ∧
      ∀ x ∈ E, ∃ b ∈ S, x + N = b + v := by
  classical
  let P := U ×ˢ S
  let D := range (2 * N)
  let diff (z : ℕ × ℕ) := z.1 + N - z.2
  let fiber (j : ℕ) := P.filter fun z => diff z = j
  have hxy {z : ℕ × ℕ} (hz : z ∈ P) : (1 ≤ z.1 ∧ z.1 ≤ N) ∧ 1 ≤ z.2 ∧ z.2 ≤ N :=
    ⟨mem_Icc.mp (hU (mem_product.mp hz).1), mem_Icc.mp (hS (mem_product.mp hz).2)⟩
  have hmap : (P : Set (ℕ × ℕ)).MapsTo diff D := by
    intro z hz
    have hh := hxy hz
    apply mem_range.mpr
    dsimp [diff]
    omega
  obtain ⟨j, -, hmax⟩ := D.exists_max_image (fun i => (fiber i).card)
    ⟨0, mem_range.mpr (by omega)⟩
  have hmass : U.card * S.card ≤ (2 * N) * (fiber j).card := by
    calc U.card * S.card = P.card := (card_product U S).symm
      _ = ∑ i ∈ D, (fiber i).card := card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _i ∈ D, (fiber j).card := sum_le_sum hmax
      _ = _ := by simp [D]
  let E := (fiber j).image Prod.fst
  have heq {z : ℕ × ℕ} (hz : z ∈ fiber j) : z.1 + N = z.2 + j := by
    obtain ⟨hzP, hj'⟩ := mem_filter.mp hz
    have hh := hxy hzP
    change z.1 + N - z.2 = j at hj'
    omega
  have hcard : E.card = (fiber j).card := by
    apply card_image_of_injOn
    intro z hz w hw h
    apply Prod.ext h
    have h1 := heq hz
    have h2 := heq hw
    change z.1 = w.1 at h
    omega
  have hEU : E ⊆ U := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hz).1).1
  refine ⟨j, E, hEU, by rw [hcard]; exact hmass, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  exact ⟨z.2, (mem_product.mp (mem_filter.mp hz).1).2, heq hz⟩

/-- The greedy invariant: after `m` shifts the uncovered part `U` of `[1, N]` has
`4^m |U| ≤ 3^m N`. -/
theorem iterate (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hhalf : N ≤ 2 * A.card) (m : ℕ) :
    ∃ s t : ℕ → ℕ, ∃ C ⊆ Icc 1 N, 4 ^ m * (Icc 1 N \ C).card ≤ 3 ^ m * N ∧
      ∀ x ∈ C, ∃ i < m, ∃ b ∈ A, x + s i = b + t i := by
  classical
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ => 0, ∅, empty_subset _, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, t, C, hC, hinv, hcov⟩ := ih
    obtain ⟨v, E, hEU, hmass, hE⟩ := popular N hN A (Icc 1 N \ C) hA sdiff_subset
    have hE4 : (Icc 1 N \ C).card ≤ 4 * E.card := by
      have h1 : N * (Icc 1 N \ C).card ≤ N * (4 * E.card) := by
        calc N * (Icc 1 N \ C).card ≤ (2 * A.card) * (Icc 1 N \ C).card :=
              Nat.mul_le_mul_right _ hhalf
          _ = 2 * ((Icc 1 N \ C).card * A.card) := by ring
          _ ≤ 2 * ((2 * N) * E.card) := Nat.mul_le_mul_left _ hmass
          _ = N * (4 * E.card) := by ring
      exact Nat.le_of_mul_le_mul_left h1 hN
    have hdisj : Disjoint C E := by
      rw [disjoint_left]
      intro x hx hxE
      exact (mem_sdiff.mp (hEU hxE)).2 hx
    have hrest : Icc 1 N \ (C ∪ E) = (Icc 1 N \ C) \ E := by
      ext x
      simp only [mem_sdiff, mem_union]
      tauto
    have hcard' : (Icc 1 N \ (C ∪ E)).card = (Icc 1 N \ C).card - E.card := by
      rw [hrest, card_sdiff_of_subset hEU]
    have hstep : 4 * (Icc 1 N \ (C ∪ E)).card ≤ 3 * (Icc 1 N \ C).card := by
      rw [hcard']
      omega
    refine ⟨Function.update s m N, Function.update t m v, C ∪ E,
      union_subset hC (hEU.trans sdiff_subset), ?_, ?_⟩
    · calc 4 ^ (m + 1) * (Icc 1 N \ (C ∪ E)).card
            = 4 ^ m * (4 * (Icc 1 N \ (C ∪ E)).card) := by ring
        _ ≤ 4 ^ m * (3 * (Icc 1 N \ C).card) := Nat.mul_le_mul_left _ hstep
        _ = 3 * (4 ^ m * (Icc 1 N \ C).card) := by ring
        _ ≤ 3 * (3 ^ m * N) := Nat.mul_le_mul_left _ hinv
        _ = 3 ^ (m + 1) * N := by ring
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨i, hi, b, hb, h⟩ := hcov x hx
        exact ⟨i, by omega, b, hb, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using h⟩
      · obtain ⟨b, hb, h⟩ := hE x hx
        exact ⟨m, by omega, b, hb, by simpa using h⟩

/-- `⌈8 log N⌉` shifts suffice: `3^q N < 4^q` for `q = ⌈8 log N⌉` and `N ≥ 2`. -/
theorem enough_shifts (N : ℕ) (hN : 2 ≤ N) :
    3 ^ ⌈8 * Real.log (N : ℝ)⌉₊ * N < 4 ^ ⌈8 * Real.log (N : ℝ)⌉₊ := by
  set q := ⌈8 * Real.log (N : ℝ)⌉₊
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hq : 8 * Real.log N ≤ q := Nat.le_ceil _
  have hL : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at h ⊢
    linarith
  have hlt : Real.log N < Real.log ((4 / 3 : ℝ) ^ q) := by
    rw [Real.log_pow]
    calc Real.log N < 2 * Real.log N := by linarith
      _ = 8 * Real.log N * (1 / 4) := by ring
      _ ≤ (q : ℝ) * Real.log (4 / 3) :=
          mul_le_mul hq hL (by norm_num) (by positivity)
  have h1 : (N : ℝ) < (4 / 3 : ℝ) ^ q :=
    (Real.log_lt_log_iff hNpos (by positivity)).mp hlt
  have h3 : (0 : ℝ) < 3 ^ q := by positivity
  have h2 : (3 : ℝ) ^ q * N < 4 ^ q := by
    rw [div_pow, lt_div_iff₀ h3] at h1
    linarith
  exact_mod_cast h2

end OMA.FullCoverR51

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1_H2_R2.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN A hA hhalf
  obtain ⟨s, t, C, hC, hinv, hcov⟩ :=
    OMA.FullCoverR51.iterate N (by omega) A hA hhalf ⌈8 * Real.log (N : ℝ)⌉₊
  have hkey := OMA.FullCoverR51.enough_shifts N hN
  have hempty : Finset.Icc 1 N \ C = ∅ := by
    rw [← Finset.card_eq_zero]
    by_contra hne
    have hpos : 1 ≤ (Finset.Icc 1 N \ C).card := Nat.one_le_iff_ne_zero.mpr hne
    have hle := Nat.mul_le_mul_left (4 ^ ⌈8 * Real.log (N : ℝ)⌉₊) hpos
    omega
  refine ⟨fun u => s u.val, fun u => t u.val, ?_⟩
  intro x hx
  have hxC : x ∈ C := by
    by_contra hxC
    have hmem : x ∈ Finset.Icc 1 N \ C := Finset.mem_sdiff.mpr ⟨hx, hxC⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty x hmem
  obtain ⟨i, hi, b, hb, h⟩ := hcov x hxC
  exact ⟨⟨i, hi⟩, b, hb, h⟩
