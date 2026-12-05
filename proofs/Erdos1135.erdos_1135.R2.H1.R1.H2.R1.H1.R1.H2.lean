import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Per class `n = 2^j q + r`: the first `j` iterates of `T` are linear in `q` with fixed parities,
so `s` is explicit and the inequality is linear in `n`. -/

open Finset

lemma OMA.E1135U.tE (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w) : T v = w := by
  rw [hT, if_pos (by omega)]; omega

lemma OMA.E1135U.tO (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w + 1) : T v = 3 * w + 2 := by
  rw [hT, if_neg (by omega)]; omega


lemma OMA.E1135U.c2_11 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 32 = 11) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 32 * q + 11 := ⟨n / 32, by omega⟩
  have e0 : T^[0] n = 32 * q + 11 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 48 * q + 17 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 32 * q + 11) (w := 16 * q + 5) (by ring)]; ring
  have e2 : T^[2] n = 72 * q + 26 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 48 * q + 17) (w := 24 * q + 8) (by ring)]; ring
  have e3 : T^[3] n = 36 * q + 13 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tE T hT (v := 72 * q + 26) (w := 36 * q + 13) (by ring)]
  have e4 : T^[4] n = 54 * q + 20 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tO T hT (v := 36 * q + 13) (w := 18 * q + 6) (by ring)]; ring
  have e5 : T^[5] n = 27 * q + 10 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tE T hT (v := 54 * q + 20) (w := 27 * q + 10) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 0 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 1 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 0 := by rw [e4]; omega
  refine ⟨5, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4]
    norm_num
  rw [hs, e5]
  constructor <;> omega

lemma OMA.E1135U.c2_23 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 32 = 23) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    T^[k] n < n ∧ s ≤ n - T^[k] n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 32 * q + 23 := ⟨n / 32, by omega⟩
  have e0 : T^[0] n = 32 * q + 23 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 48 * q + 35 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135U.tO T hT (v := 32 * q + 23) (w := 16 * q + 11) (by ring)]; ring
  have e2 : T^[2] n = 72 * q + 53 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135U.tO T hT (v := 48 * q + 35) (w := 24 * q + 17) (by ring)]; ring
  have e3 : T^[3] n = 108 * q + 80 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135U.tO T hT (v := 72 * q + 53) (w := 36 * q + 26) (by ring)]; ring
  have e4 : T^[4] n = 54 * q + 40 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135U.tE T hT (v := 108 * q + 80) (w := 54 * q + 40) (by ring)]
  have e5 : T^[5] n = 27 * q + 20 := by
    rw [Function.iterate_succ_apply', e4, OMA.E1135U.tE T hT (v := 54 * q + 40) (w := 27 * q + 20) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 1 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 0 := by rw [e3]; omega
  have m4 : T^[4] n % 2 = 0 := by rw [e4]; omega
  refine ⟨5, ?_⟩
  intro s
  have hs : s = 3 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3, m4]
    norm_num
  rw [hs, e5]
  constructor <;> omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro n hn _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h
  · exact OMA.E1135U.c2_11 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
  · exact OMA.E1135U.c2_23 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn h
