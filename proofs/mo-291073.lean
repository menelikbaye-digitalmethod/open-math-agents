import OMAStatements.S_mo_291073
import Mathlib

open Set OMA.S_mo_291073

private lemma grid (N : ℕ) (hN : 2 ≤ N) :
    (Ioo 0 2 : Set ℝ) = ⋃ i : Fin (2 * N - 1), Metric.ball (((i : ℕ) + 1 : ℝ) / N) (1 / (N : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  ext x; simp only [mem_Ioo, mem_iUnion, Metric.mem_ball, Real.dist_eq, abs_lt]
  refine ⟨fun hx => ?_, fun ⟨i, h1, h2⟩ => ?_⟩
  · let z := x * N
    have hz0 : 0 < z := mul_pos hx.1 hn
    let j := max 1 ⌊z⌋₊
    have hjN : j < 2 * N := max_lt (by omega) ((Nat.floor_lt hz0.le).mpr (by push_cast; dsimp [z]; nlinarith))
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    rw [show ((j - 1 : ℕ) : ℝ) + 1 = j by rw [Nat.cast_sub (le_max_left 1 _), Nat.cast_one, sub_add_cancel]]
    have hlo : (j : ℝ) - 1 < z := by
      dsimp [j]; rw [Nat.cast_max, Nat.cast_one]
      rcases le_total 1 (⌊z⌋₊ : ℝ) with h | h
      · rw [max_eq_right h]; linarith [Nat.floor_le hz0.le]
      · rw [max_eq_left h]; linarith
    have hhi : z < (j : ℝ) + 1 := by
      have : (⌊z⌋₊ : ℝ) ≤ j := by exact_mod_cast le_max_right 1 ⌊z⌋₊
      linarith [Nat.lt_floor_add_one z]
    constructor <;> field_simp [hn.ne'] <;> dsimp [z] at hlo hhi <;> linarith
  · have hi : ((i : ℕ) : ℝ) + 2 ≤ 2 * N := by exact_mod_cast (show (i : ℕ) + 2 ≤ 2 * N by omega)
    have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    field_simp [hn.ne'] at h1 h2
    exact ⟨by by_contra! h; nlinarith, by by_contra! h; nlinarith⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291073.main) := by
  classical
  intro h
  let A : Set ℝ := Ioo 0 2
  let B : Set ℝ := A ∪ Ioo 4 6
  have hlay (m : ℕ) : HasLayer A B (1 / ((m + 2 : ℕ) : ℝ)) (1 / 2) := by
    let N := m + 2
    have hN : 2 ≤ N := Nat.le_add_left 2 m
    let I := Fin (2 * N - 1) × Fin 2
    let x (i : I) : ℝ := ((i.1 : ℕ) + 1 : ℝ) / N
    let d (j : Fin 2) : ℝ := if j = 0 then 0 else 4
    have hg := grid N hN
    refine ⟨I, inferInstance, x, fun i => x i + d i.2, {0, 4}, ∅, ?_, ?_,
      fun ⟨_, j⟩ => Or.inl ⟨d j, by fin_cases j <;> simp [d], rfl⟩, ?_⟩
    · rw [show A = _ from hg]; ext t; simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => ⟨(i, 0), hi⟩, fun ⟨⟨i, _⟩, hi⟩ => ⟨i, hi⟩⟩
    · have bs (t c a : ℝ) : t ∈ Metric.ball (c + a) (1 / (N : ℝ)) ↔ t - a ∈ Metric.ball c (1 / (N : ℝ)) := by
        simp only [Metric.mem_ball, Real.dist_eq]; rw [show t - (c + a) = (t - a) - c by ring]
      ext t; simp only [B, mem_union, mem_iUnion]
      refine ⟨?_, ?_⟩
      · rintro (ht | ht)
        · rw [show A = _ from hg, mem_iUnion] at ht; obtain ⟨i, hi⟩ := ht
          exact ⟨(i, 0), by simpa [x, d, N] using hi⟩
        · have hs : t - 4 ∈ A := ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [show A = _ from hg, mem_iUnion] at hs; obtain ⟨i, hi⟩ := hs
          exact ⟨(i, 1), by simpa [x, d, N] using (bs t _ 4).mpr hi⟩
      · rintro ⟨⟨i, j⟩, hj⟩; fin_cases j
        · refine Or.inl ?_; rw [show A = _ from hg, mem_iUnion]; exact ⟨i, by simpa [x, d, N] using hj⟩
        · have hb : t - 4 ∈ A := by
            rw [show A = _ from hg, mem_iUnion]
            exact ⟨i, (bs t _ 4).mp (by simpa [x, d, N] using hj)⟩
          exact Or.inr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · have hc : 4 < Fintype.card I := by simp only [I, Fintype.card_prod, Fintype.card_fin]; omega
      simp only [Finset.card_empty, max_eq_left (Nat.zero_le _),
        Finset.card_pair (by norm_num : (0 : ℝ) ≠ 4), Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
      exact Real.lt_sqrt_of_sq_lt (by norm_num; exact_mod_cast hc)
  have hmid (f : ℝ → ℝ) (hf : ∀ u v, f ((u + v) / 2) = (f u + f v) / 2) (hB : B = f '' A) : False := by
    have p : (1 : ℝ) ∈ f '' A := hB ▸ Or.inl (by norm_num [A])
    have q : (5 : ℝ) ∈ f '' A := hB ▸ Or.inr (by norm_num)
    obtain ⟨u, hu, he⟩ := p; obtain ⟨v, hv, hfv⟩ := q
    have h3 : (3 : ℝ) ∈ B := hB.symm ▸ ⟨(u + v) / 2, ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩,
      by rw [hf, he, hfv]; norm_num⟩
    norm_num [B, A] at h3
  rcases h ℝ A B (fun m => 1 / ((m + 2 : ℕ) : ℝ))
    (fun i j hij => one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (by omega : i + 2 < j + 2)))
    (fun _ => by positivity) ⟨1 / 2, by norm_num, by norm_num, hlay⟩ with ⟨d, hd⟩ | ⟨s, hs⟩
  · exact hmid _ (fun _ _ => by ring) hd
  · exact hmid _ (fun _ _ => by simp [smul_eq_mul]; ring) hs
