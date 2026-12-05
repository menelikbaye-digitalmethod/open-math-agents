import OMAReductions.R_Erdos1052_erdos_1052_R16
import Mathlib

-- READY step Erdos1052.erdos_1052.R16.H1 | PR 95422 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1pb

theorem tele (N : ℕ) (hN : 10 ≤ N) :
    ∏ n ∈ Icc 11 N, (1 + 1 / ((n : ℚ) ^ 2)) ≤ 11 * (N : ℚ) / (10 * ((N : ℚ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hx : (10 : ℚ) ≤ N := by exact_mod_cast hN
    have h1 : (0 : ℚ) ≤ 1 + 1 / (((N + 1 : ℕ) : ℚ) ^ 2) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_right ih h1) ?_
    push_cast
    have e1 : 11 * (N : ℚ) / (10 * ((N : ℚ) + 1)) * (1 + 1 / ((N : ℚ) + 1) ^ 2)
        = 11 * (N : ℚ) * (((N : ℚ) + 1) ^ 2 + 1) / (10 * ((N : ℚ) + 1) * ((N : ℚ) + 1) ^ 2) := by
      field_simp
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (by linarith : (0:ℚ) < N) (by linarith : (0:ℚ) < N + 1),
      mul_pos (mul_pos (by linarith : (0:ℚ) < N) (by linarith : (0:ℚ) < N + 1)) (by linarith : (0:ℚ) < N + 1)]

theorem sub_le (s t : Finset ℕ) (f : ℕ → ℚ) (h : s ⊆ t) (hf : ∀ i, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff h]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => by nlinarith) le_rfl (fun i _ => hf i)
  have h2 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i _ => by linarith [hf i])
  nlinarith

theorem bound : ∀ (R : Finset ℕ) (e : ℕ → ℕ), (∀ q ∈ R, q.Prime ∧ 3 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 5200 / 3969 := by
  intro R e h
  have step1 : ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ ∏ q ∈ R, (1 + 1 / ((q : ℚ) ^ 2)) := by
    apply Finset.prod_le_prod
    · intro q hq
      positivity
    · intro q hq
      obtain ⟨hp, h3, he⟩ := h q hq
      have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have h2 : ((q : ℚ) ^ 2) ≤ ((q ^ e q : ℕ) : ℚ) := by
        push_cast
        exact pow_le_pow_right₀ hq1 he
      have hq2 : (0 : ℚ) < (q : ℚ) ^ 2 := by positivity
      have := one_div_le_one_div_of_le hq2 h2
      linarith
  refine le_trans step1 ?_
  have hf1 : ∀ q : ℕ, (1 : ℚ) ≤ 1 + 1 / ((q : ℚ) ^ 2) := by
    intro q
    have : (0 : ℚ) ≤ 1 / ((q : ℚ) ^ 2) := by positivity
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => q < 11)]
  have hs : ∏ q ∈ R.filter (fun q => q < 11), (1 + 1 / ((q : ℚ) ^ 2))
      ≤ ∏ q ∈ ({3, 5, 7} : Finset ℕ), (1 + 1 / ((q : ℚ) ^ 2)) := by
    apply sub_le _ _ (fun q : ℕ => 1 + 1 / ((q : ℚ) ^ 2)) _ hf1
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqR, hq11⟩ := hq
      obtain ⟨hp, h3, -⟩ := h q hqR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      interval_cases q <;> first | omega | (exfalso; revert hp; norm_num)
  set M : ℕ := max (R.sup id) 10 with hM
  have hb : ∏ q ∈ R.filter (fun q => ¬ q < 11), (1 + 1 / ((q : ℚ) ^ 2))
      ≤ ∏ n ∈ Icc 11 M, (1 + 1 / ((n : ℚ) ^ 2)) := by
    apply sub_le _ _ (fun q : ℕ => 1 + 1 / ((q : ℚ) ^ 2)) _ hf1
    · intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqR, hq11⟩ := hq
      have : q ≤ R.sup id := Finset.le_sup (f := id) hqR
      rw [Finset.mem_Icc]
      omega
  have ht := tele M (le_max_right _ _)
  have hMq : (0 : ℚ) ≤ M := Nat.cast_nonneg M
  have ht2 : 11 * (M : ℚ) / (10 * ((M : ℚ) + 1)) ≤ 11 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hb2 := le_trans hb (le_trans ht ht2)
  have hs2 : ∏ q ∈ ({3, 5, 7} : Finset ℕ), (1 + 1 / ((q : ℚ) ^ 2)) = 10 / 9 * (26 / 25) * (50 / 49) := by
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_singleton]
    norm_num
  have hnn : (0 : ℚ) ≤ ∏ q ∈ R.filter (fun q => q < 11), (1 + 1 / ((q : ℚ) ^ 2)) :=
    Finset.prod_nonneg (fun q _ => by positivity)
  calc _ ≤ (10 / 9 * (26 / 25) * (50 / 49) : ℚ) * (11 / 10) := by
        rw [← hs2]
        exact mul_le_mul hs hb2 (Finset.prod_nonneg (fun q _ => by positivity)) (by rw [hs2]; norm_num)
    _ ≤ 5200 / 3969 := by norm_num

end LB1pb

namespace LB1r16

theorem inv_le (x c : ℕ) (hc : 0 < c) (h : c ≤ x) : (1 : ℚ) / x ≤ 1 / c := by
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hx : (c : ℚ) ≤ x := by exact_mod_cast h
  exact one_div_le_one_div_of_le hc' hx

theorem pb : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 3 ≤ p) → S.card ≤ 1 →
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ 4 / 3 := by
  intro S hS hc
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · rw [Finset.card_eq_zero.mp h0]; norm_num
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.prod_singleton]
    have h3 := (hS a (Finset.mem_singleton_self a)).2
    have := inv_le a 3 (by norm_num) h3
    norm_num at this ⊢
    linarith

theorem pc : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 5 ≤ p) → S.card ≤ 2 →
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ 48 / 35 := by
  intro S hS hc
  interval_cases h : S.card
  · rw [Finset.card_eq_zero.mp h]; norm_num
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    rw [Finset.prod_singleton]
    have h5 := (hS a (Finset.mem_singleton_self a)).2
    have := inv_le a 5 (by norm_num) h5
    norm_num at this ⊢
    linarith
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    rw [Finset.prod_pair hxy]
    have hx := hS x (by simp)
    have hy := hS y (by simp)
    have key : ∀ u v : ℕ, u.Prime → v.Prime → 5 ≤ u → 5 ≤ v → u < v →
        (1 + 1 / (u : ℚ)) * (1 + 1 / (v : ℚ)) ≤ 48 / 35 := by
      intro u v hu hv hu5 hv5 huv
      have hv7 : 7 ≤ v := by
        by_contra hlt
        have : v = 5 ∨ v = 6 := by omega
        rcases this with rfl | rfl
        · omega
        · exact absurd hv (by norm_num)
      have i1 := inv_le u 5 (by norm_num) hu5
      have i2 := inv_le v 7 (by norm_num) hv7
      have p1 : (0 : ℚ) ≤ 1 / (u : ℚ) := by positivity
      have p2 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      have : (1 + 1 / (u : ℚ)) * (1 + 1 / (v : ℚ)) ≤ (1 + 1 / 5) * (1 + 1 / 7) := by
        exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      calc _ ≤ (1 + 1 / 5) * (1 + 1 / 7) := this
        _ = 48 / 35 := by norm_num
    rcases lt_or_gt_of_ne hxy with hl | hl
    · exact key x y hx.1 hy.1 hx.2 hy.2 hl
    · rw [mul_comm]; exact key y x hy.1 hx.1 hy.2 hx.2 hl

end LB1r16

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R16.H1 :=
  ⟨LB1pb.bound, LB1r16.pb, LB1r16.pc⟩
