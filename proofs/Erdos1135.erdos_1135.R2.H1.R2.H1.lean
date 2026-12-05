import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R2
import Mathlib

/-! Per class `n = 2^j q + r`: the first `j` iterates of `T` are linear in `q` with fixed parities,
so `s` is explicit and the inequality is linear in `n`. -/

open Finset

lemma OMA.E1135T.tE (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w) : T v = w := by
  rw [hT, if_pos (by omega)]; omega

lemma OMA.E1135T.tO (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    {v w : ℕ} (h : v = 2 * w + 1) : T v = 3 * w + 2 := by
  rw [hT, if_neg (by omega)]; omega


lemma OMA.E1135T.c1_3 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16 = 3) : ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6 := by
  obtain ⟨q, hq⟩ : ∃ q, n = 16 * q + 3 := ⟨n / 16, by omega⟩
  have e0 : T^[0] n = 16 * q + 3 := by simp only [Function.iterate_zero, id_eq]; omega
  have e1 : T^[1] n = 24 * q + 5 := by
    rw [Function.iterate_succ_apply', e0, OMA.E1135T.tO T hT (v := 16 * q + 3) (w := 8 * q + 1) (by ring)]; ring
  have e2 : T^[2] n = 36 * q + 8 := by
    rw [Function.iterate_succ_apply', e1, OMA.E1135T.tO T hT (v := 24 * q + 5) (w := 12 * q + 2) (by ring)]; ring
  have e3 : T^[3] n = 18 * q + 4 := by
    rw [Function.iterate_succ_apply', e2, OMA.E1135T.tE T hT (v := 36 * q + 8) (w := 18 * q + 4) (by ring)]
  have e4 : T^[4] n = 9 * q + 2 := by
    rw [Function.iterate_succ_apply', e3, OMA.E1135T.tE T hT (v := 18 * q + 4) (w := 9 * q + 2) (by ring)]
  have m0 : T^[0] n % 2 = 1 := by rw [e0]; omega
  have m1 : T^[1] n % 2 = 1 := by rw [e1]; omega
  have m2 : T^[2] n % 2 = 0 := by rw [e2]; omega
  have m3 : T^[3] n % 2 = 0 := by rw [e3]; omega
  refine ⟨4, ?_⟩
  intro s
  have hs : s = 2 := by
    simp only [s, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, m2, m3]
    norm_num
  rw [hs]
  norm_num
  omega

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R2.H1 := by
  intro n hn _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  exact OMA.E1135T.c1_3 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
