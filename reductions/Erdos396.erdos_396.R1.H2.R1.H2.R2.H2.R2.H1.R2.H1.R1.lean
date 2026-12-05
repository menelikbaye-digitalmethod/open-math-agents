import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2

/-!
Eliminate `t.centralBinom` using the p-adic valuation of `(2t)! / (t!)^2`: for any prime `p > 17`
with `t < p^2` and `p ∣ t`, the inequality `p^2 ≤ 2 * t` implies `padicValNat p t.centralBinom ≥ 1`
and hence `p ∣ t.centralBinom`. Then decouple into:
- `H1`: positive density of 18-consecutive runs with `p^2 ≤ 2 * t` for all medium primes `4 * p ≤ N`,
- `H2`: `o(N)` exception count for runs hitting a large prime `N < 4 * p` (unconditional by PNT).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1

open Finset
open scoped Classical

private lemma dvd_centralBinom_of_sq_le_two_mul {t p : ℕ}
    (hp : p.Prime) (hp17 : 17 < p) (htp2 : t < p ^ 2)
    (hpt : p ∣ t) (h2t : p ^ 2 ≤ 2 * t) : p ∣ t.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_mul : t.centralBinom * t.factorial * t.factorial = (2 * t).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show t ≤ 2 * t by omega)
    have hsub : 2 * t - t = t := by omega
    rw [hsub, ← Nat.centralBinom_eq_two_mul_choose] at h1
    exact h1
  have hcb_ne : t.centralBinom ≠ 0 := Nat.centralBinom_ne_zero t
  have hfac_ne : t.factorial ≠ 0 := Nat.factorial_ne_zero t
  have hval_eq :
      padicValNat p t.centralBinom + padicValNat p t.factorial + padicValNat p t.factorial =
      padicValNat p (2 * t).factorial := by
    rw [← hcb_mul, padicValNat.mul (mul_ne_zero hcb_ne hfac_ne) hfac_ne,
      padicValNat.mul hcb_ne hfac_ne]
  have hp2_pos : 0 < p ^ 2 := by positivity
  have ht_pos : 0 < t := by omega
  have ht_lt_p3 : t < p ^ 3 := by nlinarith
  have h2t_lt_p3 : 2 * t < p ^ 3 := by nlinarith
  have hlog_t : Nat.log p t < 3 := Nat.log_lt_of_lt_pow ht_pos.ne' ht_lt_p3
  have hlog_2t : Nat.log p (2 * t) < 3 := Nat.log_lt_of_lt_pow (by omega) h2t_lt_p3
  have hval_t : padicValNat p t.factorial = t / p := by
    rw [padicValNat_factorial hlog_t]
    have hsum : ∑ i ∈ Ico 1 3, t / p ^ i = t / p ^ 1 + t / p ^ 2 := by
      rw [show Ico 1 3 = {1, 2} by decide]
      simp
    rw [hsum, pow_one, Nat.div_eq_of_lt htp2, add_zero]
  have hval_2t : padicValNat p (2 * t).factorial = (2 * t) / p + (2 * t) / p ^ 2 := by
    rw [padicValNat_factorial hlog_2t]
    have hsum : ∑ i ∈ Ico 1 3, (2 * t) / p ^ i = (2 * t) / p ^ 1 + (2 * t) / p ^ 2 := by
      rw [show Ico 1 3 = {1, 2} by decide]
      simp
    rw [hsum, pow_one]
  obtain ⟨q, rfl⟩ := hpt
  have hdiv_t : (p * q) / p = q := Nat.mul_div_cancel_left q hp.pos
  have hdiv_2t : (2 * (p * q)) / p = 2 * q := by
    rw [show 2 * (p * q) = p * (2 * q) by ring, Nat.mul_div_cancel_left (2 * q) hp.pos]
  have hcarry : 1 ≤ (2 * (p * q)) / p ^ 2 := Nat.div_pos h2t hp2_pos
  have hpos : 1 ≤ padicValNat p (p * q).centralBinom := by
    rw [hval_t, hval_2t, hdiv_t, hdiv_2t] at hval_eq
    omega
  by_contra hndvd
  have h0 : padicValNat p (p * q).centralBinom = 0 := padicValNat.eq_zero_of_not_dvd hndvd
  omega

def H1 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L,
    2 * N < C * ((range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        4 * p ≤ N → p ∣ t → p ^ 2 ≤ 2 * t)).card

def H2 : Prop :=
  ∀ C : ℕ, 2 ≤ C → ∃ L₀ : ℕ, ∀ N ≥ L₀,
    C * ((range N).filter (fun m => ∃ t ∈ Icc (m - 8) (m + 9),
      ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2.H1 := by
  intro h1 h2
  obtain ⟨C, hC2, hC⟩ := h1
  obtain ⟨L₀, hL₀⟩ := h2 C hC2
  refine ⟨C, hC2, ?_⟩
  intro L
  obtain ⟨N, hNge, hNgood⟩ := hC (max L L₀)
  refine ⟨N, le_trans (le_max_left L L₀) hNge, ?_⟩
  let S := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
    ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
      4 * p ≤ N → p ∣ t → p ^ 2 ≤ 2 * t)
  let B := (range N).filter (fun m => ∃ t ∈ Icc (m - 8) (m + 9),
    ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)
  let T := (range N).filter (fun m => 9 ≤ m ∧ m + 9 < N ∧
    ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
      N < p ^ 2 → p ∣ t → p ∣ t.centralBinom)
  have hsub : S \ B ⊆ T := by
    intro m hm
    rw [mem_sdiff] at hm
    rcases hm with ⟨hmS, hmB⟩
    simp only [S, mem_filter] at hmS
    rcases hmS with ⟨hmR, h9, hm9, hmed⟩
    simp only [T, mem_filter]
    refine ⟨hmR, h9, hm9, ?_⟩
    intro t ht p hp hp17 hNp2 hpt
    have h4p : 4 * p ≤ N := by
      by_contra hgt
      apply hmB
      simp only [B, mem_filter]
      exact ⟨hmR, t, ht, p, hp, by omega, hpt⟩
    have h2t : p ^ 2 ≤ 2 * t := hmed t ht p hp hp17 h4p hpt
    have htp2 : t < p ^ 2 := by
      have ht_le : t ≤ m + 9 := (mem_Icc.mp ht).2
      omega
    exact dvd_centralBinom_of_sq_le_two_mul hp hp17 htp2 hpt h2t
  have hcard1 : S.card ≤ (S \ B).card + B.card := by
    have hu : S ⊆ (S \ B) ∪ B := by
      intro x hx
      by_cases hxb : x ∈ B
      · exact mem_union_right _ hxb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxb⟩)
    exact le_trans (card_le_card hu) (card_union_le _ _)
  have hcard2 : (S \ B).card ≤ T.card := card_le_card hsub
  have hB : C * B.card ≤ N := hL₀ N (le_trans (le_max_right L L₀) hNge)
  have hS : 2 * N < C * S.card := hNgood
  have hmul : C * S.card ≤ C * T.card + C * B.card := by
    calc C * S.card ≤ C * (T.card + B.card) := Nat.mul_le_mul_left C (by omega)
      _ = C * T.card + C * B.card := Nat.mul_add C T.card B.card
  change N < C * T.card
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1
