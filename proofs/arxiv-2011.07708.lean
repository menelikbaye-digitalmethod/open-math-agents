import OMAStatements.S_arxiv_2011_07708
import Mathlib

-- Lemmas 8.7 and 8.8 of arXiv:2011.07708. The first follows from Legendre's formula
-- (p - 1) * v_p(n!) = n - Dig(n) applied to m₂! and m₁!. For the second, with c the ceiling of m / p
-- and r = p * c - m < p, one has p * n - m = p * (n - c) + r, whose digit sum is r + Dig(n - c).

open OMA.S_arxiv_2011_07708 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07708.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨?_, ?_⟩
  · intro m₁ m₂ _ h12
    have key : ∀ b : ℕ, m₁ ≤ b →
        padicValNat p b.factorial =
          padicValNat p m₁.factorial + ∑ i ∈ Finset.Ioc m₁ b, padicValNat p i := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [Finset.sum_Ioc_succ_top hb, Nat.factorial_succ,
          padicValNat.mul (Nat.succ_ne_zero b) (Nat.factorial_ne_zero b), ih]
        ring
    have h2 := sub_one_mul_padicValNat_factorial (p := p) m₂
    have h1 := sub_one_mul_padicValNat_factorial (p := p) m₁
    have d2 := Nat.digit_sum_le p m₂
    have d1 := Nat.digit_sum_le p m₁
    have hk := key m₂ h12.le
    rw [hk, mul_add, h1] at h2
    have h2' : ((m₁ - (p.digits m₁).sum : ℕ) : ℚ)
        + ((p - 1 : ℕ) : ℚ) * ((∑ i ∈ Finset.Ioc m₁ m₂, padicValNat p i : ℕ) : ℚ)
        = ((m₂ - (p.digits m₂).sum : ℕ) : ℚ) := by exact_mod_cast h2
    rw [Nat.cast_sub d1, Nat.cast_sub d2, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h2'
    have hpq : ((p : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp2
      linarith
    unfold Dig
    rw [eq_div_iff hpq]
    linarith
  · intro n m hn hm hmn
    have hpq : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
    set c := ⌈(m : ℚ) / p⌉₊ with hc
    have hc1 : m ≤ p * c := by
      have h := Nat.le_ceil ((m : ℚ) / p)
      rw [div_le_iff₀ hpq] at h
      have h' : (m : ℚ) ≤ ((c * p : ℕ) : ℚ) := by push_cast; exact h
      have := Nat.cast_le.mp h'
      linarith
    have hcn : c ≤ n := by
      apply Nat.ceil_le.mpr
      rw [div_le_iff₀ hpq]
      have : (m : ℚ) ≤ ((n * p : ℕ) : ℚ) := by exact_mod_cast (by linarith : m ≤ n * p)
      push_cast at this
      exact this
    have hc2 : p * c < m + p := by
      rcases Nat.eq_zero_or_pos c with h0 | hpos
      · rw [h0]; omega
      · have h : ((c - 1 : ℕ) : ℚ) < (m : ℚ) / p := Nat.lt_ceil.mp (by omega)
        rw [lt_div_iff₀ hpq] at h
        have h' : (((c - 1) * p : ℕ) : ℚ) < (m : ℚ) := by push_cast; exact h
        have h'' : (c - 1) * p < m := Nat.cast_lt.mp h'
        obtain ⟨k, hk⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
        rw [hk] at h'' ⊢
        simp only [Nat.add_sub_cancel] at h''
        nlinarith
    obtain ⟨r, hr⟩ : ∃ r, p * c = m + r := ⟨p * c - m, by omega⟩
    have hrp : r < p := by omega
    obtain ⟨d, hd⟩ : ∃ d, n = c + d := ⟨n - c, by omega⟩
    have e1 : n - c = d := by omega
    have e2 : p * n - m = p * d + r := by
      rw [hd, mul_add, hr]; omega
    rw [e1, e2, hr]
    unfold Dig
    rcases Nat.eq_zero_or_pos (p * d + r) with h0 | hpos
    · have hd0 : d = 0 := by
        rcases Nat.eq_zero_or_pos d with h | h
        · exact h
        · have : 0 < p * d := Nat.mul_pos (by omega) h
          omega
      have hr0 : r = 0 := by omega
      subst hd0; subst hr0; simp
    · rw [Nat.digits_def' (by omega) hpos, Nat.mul_add_mod, Nat.mod_eq_of_lt hrp,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrp, add_zero, List.sum_cons]
      ring
