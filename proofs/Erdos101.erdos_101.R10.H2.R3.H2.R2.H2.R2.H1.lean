import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2

namespace E101Line

lemma two_points_fix_line (a b n m : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1) (ha2 : a 2 < 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1) (hb2 : b 2 < 1) (hab : a ≠ b)
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1) (hns : 0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))
    (hm : m 0 ^ 2 + m 1 ^ 2 = 1) (hms : 0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1))
    (hna : n 0 * a 0 + n 1 * a 1 + n 2 * (1 - a 2) = 0)
    (hnb : n 0 * b 0 + n 1 * b 1 + n 2 * (1 - b 2) = 0)
    (hma : m 0 * a 0 + m 1 * a 1 + m 2 * (1 - a 2) = 0)
    (hmb : m 0 * b 0 + m 1 * b 1 + m 2 * (1 - b 2) = 0) : n = m := by
  set α := 1 - a 2 with hα
  set β := 1 - b 2 with hβ
  have hα0 : 0 < α := by rw [hα]; linarith
  have hβ0 : 0 < β := by rw [hβ]; linarith
  set w0 := α * b 0 - β * a 0 with hw0
  set w1 := α * b 1 - β * a 1 with hw1
  have hw : w0 ≠ 0 ∨ w1 ≠ 0 := by
    by_contra! hc
    obtain ⟨h0, h1⟩ := hc
    have e0 : α * b 0 = β * a 0 := by rw [hw0] at h0; linarith
    have e1 : α * b 1 = β * a 1 := by rw [hw1] at h1; linarith
    have hsq : α ^ 2 * (b 0 ^ 2 + b 1 ^ 2) = β ^ 2 * (a 0 ^ 2 + a 1 ^ 2) := by
      linear_combination (α * b 0 + β * a 0) * e0 + (α * b 1 + β * a 1) * e1
    have hsq' : α ^ 2 * (β * (1 + b 2)) = β ^ 2 * (α * (1 + a 2)) := by
      have h1' : b 0 ^ 2 + b 1 ^ 2 = β * (1 + b 2) := by rw [hβ]; linarith
      have h2' : a 0 ^ 2 + a 1 ^ 2 = α * (1 + a 2) := by rw [hα]; linarith
      rw [← h1', ← h2']; exact hsq
    have hab0 : α * β * (α * (1 + b 2) - β * (1 + a 2)) = 0 := by linear_combination hsq'
    have hpos : α * β ≠ 0 := by positivity
    have hlin : α * (1 + b 2) - β * (1 + a 2) = 0 := by
      rcases mul_eq_zero.mp hab0 with h | h
      · exact absurd h hpos
      · exact h
    have h22 : a 2 = b 2 := by rw [hα, hβ] at hlin; linarith
    have hαβ : α = β := by rw [hα, hβ, h22]
    apply hab
    funext i
    fin_cases i
    · show a 0 = b 0
      rw [hαβ] at e0
      exact (mul_left_cancel₀ hβ0.ne' e0).symm
    · show a 1 = b 1
      rw [hαβ] at e1
      exact (mul_left_cancel₀ hβ0.ne' e1).symm
    · exact h22
  have hnw : n 0 * w0 + n 1 * w1 = 0 := by
    rw [hw0, hw1]; linear_combination α * hnb - β * hna
  have hmw : m 0 * w0 + m 1 * w1 = 0 := by
    rw [hw0, hw1]; linear_combination α * hmb - β * hma
  have hd : n 0 * m 1 - n 1 * m 0 = 0 := by
    rcases hw with h | h
    · have : (n 0 * m 1 - n 1 * m 0) * w0 = 0 := by
        linear_combination m 1 * hnw - n 1 * hmw
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' h
    · have : (n 0 * m 1 - n 1 * m 0) * w1 = 0 := by
        linear_combination -m 0 * hnw + n 0 * hmw
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' h
  have hs : (n 0 * m 0 + n 1 * m 1) ^ 2 = 1 := by
    have : (n 0 * m 0 + n 1 * m 1) ^ 2 + (n 0 * m 1 - n 1 * m 0) ^ 2 =
        (n 0 ^ 2 + n 1 ^ 2) * (m 0 ^ 2 + m 1 ^ 2) := by ring
    rw [hd, hn, hm] at this; linarith
  have h01 : n 0 = m 0 ∧ n 1 = m 1 := by
    have hf : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by
      linear_combination hs
    rcases mul_eq_zero.mp hf with h | h
    · have hz : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
        linear_combination hn + hm - 2 * h
      have h0 : n 0 - m 0 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)])
      have h1 : n 1 - m 1 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)])
      exact ⟨by linarith, by linarith⟩
    · have hz : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
        linear_combination hn + hm + 2 * h
      have h0 : n 0 + m 0 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)])
      have h1 : n 1 + m 1 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.mp (by linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)])
      exfalso
      rcases hns with h3 | ⟨h3, h4⟩ <;> rcases hms with h5 | ⟨h5, h6⟩
      · linarith
      · linarith
      · linarith
      · linarith
  have h2 : n 2 = m 2 := by
    have : (n 2 - m 2) * α = 0 := by
      rw [h01.1, h01.2] at hna; linear_combination hna - hma
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hα0.ne'
  funext i
  fin_cases i
  · exact h01.1
  · exact h01.2
  · exact h2

end E101Line

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H1 := by
  intro U D hU _hfour hD t cut hcut ht
  simp only at ht ⊢
  have hex : ∀ n ∈ D, ∃ x y : Fin 3 → ℝ,
      U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
        (u 0 + t * u 1) / (1 - u 2) < cut 0) = {x} ∧
      U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
        cut 2 ≤ (u 0 + t * u 1) / (1 - u 2)) = {y} := by
    intro n hn
    have h0 := ht n hn 0
    have h2 := ht n hn 2
    have h4 := (hD n hn).2
    simp only [Fin.val_zero, Fin.val_two, zero_add] at h0 h2
    obtain ⟨x, hx⟩ := card_eq_one.mp h0
    have hsplit := card_filter_add_card_filter_not
      (s := U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0))
      (fun u => (u 0 + t * u 1) / (1 - u 2) < cut 2)
    rw [filter_filter, filter_filter, h4] at hsplit
    have e : U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
        cut 2 ≤ (u 0 + t * u 1) / (1 - u 2)) =
        U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
        ¬ (u 0 + t * u 1) / (1 - u 2) < cut 2) := by
      ext u; simp [not_lt]
    have h1 : (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
        cut 2 ≤ (u 0 + t * u 1) / (1 - u 2))).card = 1 := by
      rw [e]; omega
    obtain ⟨y, hy⟩ := card_eq_one.mp h1
    exact ⟨x, y, hx, hy⟩
  choose! fa fb hfa hfb using hex
  have mema : ∀ n ∈ D, fa n ∈ U ∧ n 0 * fa n 0 + n 1 * fa n 1 + n 2 * (1 - fa n 2) = 0 ∧
      (fa n 0 + t * fa n 1) / (1 - fa n 2) < cut 0 := by
    intro n hn
    have := (hfa n hn).symm ▸ mem_singleton_self (fa n)
    simpa only [mem_filter] using this
  have memb : ∀ n ∈ D, fb n ∈ U ∧ n 0 * fb n 0 + n 1 * fb n 1 + n 2 * (1 - fb n 2) = 0 ∧
      cut 2 ≤ (fb n 0 + t * fb n 1) / (1 - fb n 2) := by
    intro n hn
    have := (hfb n hn).symm ▸ mem_singleton_self (fb n)
    simpa only [mem_filter] using this
  refine ⟨D.image (fun n => (fa n, fb n)), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨n, hn, rfl⟩ := mem_image.mp he
    exact mem_product.mpr ⟨(mema n hn).1, (memb n hn).1⟩
  · rw [card_image_of_injOn]
    intro n hn m hm hnm
    simp only [Prod.mk.injEq] at hnm
    obtain ⟨ha, hb⟩ := hnm
    have hc02 : cut 0 < cut 2 := hcut (by decide)
    obtain ⟨haU, hna, hah⟩ := mema n hn
    obtain ⟨hbU, hnb, hbh⟩ := memb n hn
    obtain ⟨-, hma, -⟩ := mema m hm
    obtain ⟨-, hmb, -⟩ := memb m hm
    rw [← ha] at hma
    rw [← hb] at hmb
    have hab : fa n ≠ fb n := by
      intro h
      rw [h] at hah
      linarith
    exact E101Line.two_points_fix_line (fa n) (fb n) n m (hU _ haU).1 (hU _ haU).2
      (hU _ hbU).1 (hU _ hbU).2 hab (hD n hn).1.1 (hD n hn).1.2 (hD m hm).1.1 (hD m hm).1.2
      hna hnb hma hmb
  · intro e he
    obtain ⟨n, hn, rfl⟩ := mem_image.mp he
    exact ⟨n, hn, (mema n hn).2.2, (memb n hn).2.2, (mema n hn).2.1, (memb n hn).2.1⟩
