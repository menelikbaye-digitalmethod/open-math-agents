import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R15
import Mathlib

/-!
Step H1 of reduction Erdos142.erdos_142.variants.lower.R3.H2.R15: the log-free half cover.

One popular shift: the pairs (x, b) in U × S have x + N - b in [0, 2N), so some value v is taken
by at least |U| |S| / 2N pairs, with distinct x, and the translate by v covers these x.
Greedy invariant after m shifts: the covered set C satisfies N ≤ 2 |C| or m |S| ≤ 4 |C|.
While 2 |C| < N the uncovered set U has 2 |U| ≥ N + 1, so the popular shift covers more than
|S| / 4 new points. After q shifts, 2N ≤ q |S| ≤ 4 |C| gives N ≤ 2 |C| in both cases.
-/

namespace OMA.HalfCoverR15

open Finset

/-- One popular shift covers at least |U| |S| / 2N points of U. -/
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

/-- The greedy invariant after m shifts. -/
theorem iterate (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (m : ℕ) :
    ∃ s t : ℕ → ℕ, ∃ C ⊆ Icc 1 N, (N ≤ 2 * C.card ∨ m * S.card ≤ 4 * C.card) ∧
      ∀ x ∈ C, ∃ i < m, ∃ b ∈ S, x + s i = b + t i := by
  classical
  induction m with
  | zero => exact ⟨fun _ => 0, fun _ => 0, ∅, empty_subset _, Or.inr (by simp), by simp⟩
  | succ m ih =>
    obtain ⟨s, t, C, hC, hinv, hcov⟩ := ih
    by_cases hhalf : N ≤ 2 * C.card
    · refine ⟨s, t, C, hC, Or.inl hhalf, fun x hx => ?_⟩
      obtain ⟨i, hi, b, hb, h⟩ := hcov x hx
      exact ⟨i, by omega, b, hb, h⟩
    · have hm : m * S.card ≤ 4 * C.card := hinv.resolve_left hhalf
      obtain ⟨v, E, hEU, hmass, hE⟩ := popular N hN S (Icc 1 N \ C) hS sdiff_subset
      have hUc : (Icc 1 N \ C).card = N - C.card := by
        rw [card_sdiff_of_subset hC, Nat.card_Icc]
        omega
      have hE4 : S.card ≤ 4 * E.card := by
        rw [hUc] at hmass
        have h2 : N + 1 ≤ 2 * (N - C.card) := by omega
        generalize N - C.card = u at hmass h2
        have h3 := Nat.mul_le_mul_right S.card h2
        have h1 : N * S.card ≤ N * (4 * E.card) := by nlinarith
        exact Nat.le_of_mul_le_mul_left h1 hN
      have hdisj : Disjoint C E := by
        rw [disjoint_left]
        intro x hx hxE
        exact (mem_sdiff.mp (hEU hxE)).2 hx
      refine ⟨Function.update s m N, Function.update t m v, C ∪ E,
        union_subset hC (hEU.trans sdiff_subset), Or.inr ?_, ?_⟩
      · rw [card_union_of_disjoint hdisj]
        nlinarith
      · intro x hx
        rcases mem_union.mp hx with hx | hx
        · obtain ⟨i, hi, b, hb, h⟩ := hcov x hx
          exact ⟨i, by omega, b, hb, by simpa [Function.update_of_ne (Nat.ne_of_lt hi)] using h⟩
        · obtain ⟨b, hb, h⟩ := hE x hx
          exact ⟨m, by omega, b, hb, by simpa using h⟩

end OMA.HalfCoverR15

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R15.H1 := by
  intro N q S hN hS hq
  obtain ⟨s, t, C, hC, hinv, hcov⟩ := OMA.HalfCoverR15.iterate N hN S hS q
  refine ⟨fun j => s j.val, fun j => t j.val, C, hC, ?_, ?_⟩
  · rcases hinv with h | h
    · exact h
    · linarith
  · intro x hx
    obtain ⟨i, hi, b, hb, h⟩ := hcov x hx
    exact ⟨⟨i, hi⟩, b, hb, h⟩
