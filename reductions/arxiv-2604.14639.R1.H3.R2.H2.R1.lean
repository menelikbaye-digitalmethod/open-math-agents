import OMAReductions.R_arxiv_2604_14639_R1_H3_R2
import Mathlib

/-!
# The window condition of arxiv-2604.14639.R1.H3.R2 (step H2): reduction to odd a

Step H2 asks for a strict maximum among x (c-1), x c, x (c+1), c = (a*m+a+2)/(2*a+1).

Proved in this file: a tie x r = x (r+1) with r >= 1 forces a^l to divide (r+1)^l - r^l
(`tie_x_dvd`: both row sums are 1 mod a^l, the denominators differ by a^l ((r+1)^l - r^l)
mod a^(2l), and a^(2l) divides the new numerator term). The right side is odd, so for even a
there is no tie between neighbours (`no_tie_even`).

What remains:
* `H1`: unimodality of the sequence. A cited theorem: it is step H1 of arxiv-2604.14639.R1,
  proved in this repository (proofs/arxiv-2604.14639.R1.H1.lean, port of Z. Li, Zenodo 24098383,
  for l >= 2) together with the case l = 1 (Byun-Poznanovic, arXiv:2305.16631; `unimodal_l1`
  in reductions/arxiv-2604.14639.R1.lean). It is used only to exclude a valley at c.
* `H2`: no tie between neighbours in the window when a = 1. Tested exactly with no tie for
  l <= 12, m <= 400 (closest relative gap 3.1e-4).
* `H3`: for odd a >= 3 the power a^(l(r+1)) does not divide D (r+1) - D r, where
  D n = sum over i of (C(n,i) a^i)^l. A statement without m: by `tie_dvd_full` any tie forces this
  divisibility (the numerator sums are 1 mod a). Easier than the target: two fewer parameters
  and a pure divisibility. Tested with no exception for all 2 <= a <= 40, l <= 6, r <= 300;
  the a-adic depth of D (r+1) - D r never exceeded a^l by more than a^8.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1

open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ m l a : ℕ, 0 < m → 0 < l → 0 < a → Unimodal (x m l (a : ℝ)) m

def H2 : Prop := ∀ l a m r : ℕ, 0 < l → a = 1 → 2 ≤ m →
  (a * m + a + 2) / (2 * a + 1) ≤ r + 1 → r ≤ (a * m + a + 2) / (2 * a + 1) →
    x m l (a : ℝ) r ≠ x m l (a : ℝ) (r + 1)

def H3 : Prop := ∀ a l r : ℕ, 3 ≤ a → Odd a → 0 < l → 1 ≤ r →
  ¬ ((a : ℤ) ^ (l * (r + 1)) ∣
    ((∑ i ∈ Finset.range (r + 2), ((r + 1).choose i * a ^ i) ^ l : ℕ) : ℤ) -
      ((∑ i ∈ Finset.range (r + 1), (r.choose i * a ^ i) ^ l : ℕ) : ℤ))

/-- A row sum is `1` plus a multiple of `a^l`. -/
theorem row_one (a n l r : ℕ) :
    ∃ A : ℕ, ∑ i ∈ Finset.range (r + 1), (n.choose i * a ^ i) ^ l = 1 + a ^ l * A := by
  refine ⟨∑ i ∈ Finset.range r, (n.choose (i + 1) * a ^ i) ^ l, ?_⟩
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- A full row sum is `1 + a^l n^l` plus a multiple of `a^l * a^l`. -/
theorem row_two (a n l r : ℕ) :
    ∃ K : ℕ, ∑ i ∈ Finset.range (r + 2), (n.choose i * a ^ i) ^ l =
      1 + a ^ l * n ^ l + a ^ l * a ^ l * K := by
  refine ⟨∑ i ∈ Finset.range r, (n.choose (i + 2) * a ^ i) ^ l, ?_⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, zero_add, Nat.choose_one_right,
    pow_one]
  have e : ∑ i ∈ Finset.range r, (n.choose (i + 1 + 1) * a ^ (i + 1 + 1)) ^ l =
      ∑ i ∈ Finset.range r, a ^ l * a ^ l * (n.choose (i + 2) * a ^ i) ^ l := by
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ, pow_succ]
    ring
  rw [e]
  ring

/-- A tie between consecutive terms forces `a^l ∣ (r+1)^l - r^l` (here `r = r' + 1 ≥ 1`). -/
theorem tie_dvd (a m l r' : ℕ) (ha : 0 < a)
    (htie : (∑ i ∈ Finset.range (r' + 2), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 3), ((r' + 2).choose i * a ^ i) ^ l) =
      (∑ i ∈ Finset.range (r' + 3), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 2), ((r' + 1).choose i * a ^ i) ^ l)) :
    (a : ℤ) ^ l ∣ ((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l := by
  obtain ⟨A, hA⟩ := row_one a m l (r' + 1)
  obtain ⟨K2, hK2⟩ := row_two a (r' + 2) l (r' + 1)
  obtain ⟨K1, hK1⟩ := row_two a (r' + 1) l r'
  have hN : ∑ i ∈ Finset.range (r' + 3), (m.choose i * a ^ i) ^ l =
      (∑ i ∈ Finset.range (r' + 2), (m.choose i * a ^ i) ^ l) +
        a ^ l * a ^ l * (m.choose (r' + 2) * a ^ r') ^ l := by
    rw [Finset.sum_range_succ]
    congr 1
    rw [pow_succ, pow_succ]
    ring
  rw [hN, hA, hK2, hK1] at htie
  have hz : ((1 + (a : ℤ) ^ l * A) * (1 + (a : ℤ) ^ l * ((r' : ℤ) + 2) ^ l + (a : ℤ) ^ l * (a : ℤ) ^ l * K2) =
      (1 + (a : ℤ) ^ l * A + (a : ℤ) ^ l * (a : ℤ) ^ l * ((m.choose (r' + 2) : ℤ) * (a : ℤ) ^ r') ^ l) *
        (1 + (a : ℤ) ^ l * ((r' : ℤ) + 1) ^ l + (a : ℤ) ^ l * (a : ℤ) ^ l * K1)) := by
    exact_mod_cast htie
  have hapos : (a : ℤ) ^ l ≠ 0 := by positivity
  refine ⟨((m.choose (r' + 2) : ℤ) * (a : ℤ) ^ r') ^ l *
      (1 + (a : ℤ) ^ l * ((r' : ℤ) + 1) ^ l + (a : ℤ) ^ l * (a : ℤ) ^ l * K1) -
      ((K2 : ℤ) - K1) - A * (((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l) -
      (a : ℤ) ^ l * A * ((K2 : ℤ) - K1), ?_⟩
  apply mul_left_cancel₀ hapos
  linear_combination hz

/-- A tie `x (r'+1) = x (r'+2)` forces `a^l ∣ (r'+2)^l - (r'+1)^l`. -/
theorem tie_x_dvd (a m l r' : ℕ) (ha : 0 < a)
    (h : x m l (a : ℝ) (r' + 1) = x m l (a : ℝ) (r' + 2)) :
    (a : ℤ) ^ l ∣ ((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hD1 : (0 : ℝ) < ∑ i ∈ Finset.range (r' + 1 + 1), (((r' + 1).choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
    apply Finset.sum_pos
    · intro i hi
      have : i ≤ r' + 1 := by
        have := Finset.mem_range.1 hi
        omega
      have hc : (0 : ℝ) < ((r' + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos this
      positivity
    · exact Finset.nonempty_range_iff.2 (by omega)
  have hD2 : (0 : ℝ) < ∑ i ∈ Finset.range (r' + 2 + 1), (((r' + 2).choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
    apply Finset.sum_pos
    · intro i hi
      have : i ≤ r' + 2 := by
        have := Finset.mem_range.1 hi
        omega
      have hc : (0 : ℝ) < ((r' + 2).choose i : ℝ) := by exact_mod_cast Nat.choose_pos this
      positivity
    · exact Finset.nonempty_range_iff.2 (by omega)
  unfold x at h
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at h
  have hnat : (∑ i ∈ Finset.range (r' + 2), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 3), ((r' + 2).choose i * a ^ i) ^ l) =
      (∑ i ∈ Finset.range (r' + 3), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 2), ((r' + 1).choose i * a ^ i) ^ l) := by
    exact_mod_cast h
  exact tie_dvd a m l r' ha hnat

/-- For even `a` there is no tie between consecutive terms `x (r'+1)`, `x (r'+2)`. -/
theorem no_tie_even (a m l r' : ℕ) (hl : 0 < l) (ha : 0 < a) (hev : Even a) :
    x m l (a : ℝ) (r' + 1) ≠ x m l (a : ℝ) (r' + 2) := by
  intro h
  have hd := tie_x_dvd a m l r' ha h
  have h2 : (2 : ℤ) ∣ (a : ℤ) ^ l := by
    have : (2 : ℤ) ∣ (a : ℤ) := by
      obtain ⟨b, hb⟩ := hev
      exact ⟨b, by rw [hb]; push_cast; ring⟩
    exact dvd_pow this (by omega)
  have h3 : (2 : ℤ) ∣ ((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l := dvd_trans h2 hd
  have hl0 : l ≠ 0 := by omega
  have hev2 : Even (((r' : ℤ) + 2) ^ l - ((r' : ℤ) + 1) ^ l) := even_iff_two_dvd.2 h3
  rw [Int.even_sub, Int.even_pow' hl0, Int.even_pow' hl0] at hev2
  have e : ((r' : ℤ) + 2) = ((r' : ℤ) + 1) + 1 := by ring
  rw [e, Int.even_add_one] at hev2
  by_cases hc : Even ((r' : ℤ) + 1)
  · exact (hev2.2 hc) hc
  · exact hc (hev2.1 hc)

/-- An `m`-free necessary condition for a tie `x r = x (r+1)`: the full power `a^(l(r+1))` divides
the difference of consecutive denominator sums. -/
theorem tie_dvd_full (a m l r : ℕ) (hl : 0 < l)
    (htie : (∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r + 2), ((r + 1).choose i * a ^ i) ^ l) =
      (∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r + 1), (r.choose i * a ^ i) ^ l)) :
    (a : ℤ) ^ (l * (r + 1)) ∣
      ((∑ i ∈ Finset.range (r + 2), ((r + 1).choose i * a ^ i) ^ l : ℕ) : ℤ) -
        ((∑ i ∈ Finset.range (r + 1), (r.choose i * a ^ i) ^ l : ℕ) : ℤ) := by
  obtain ⟨A, hA⟩ := row_one a m l r
  have hN : ∑ i ∈ Finset.range (r + 2), (m.choose i * a ^ i) ^ l =
      (∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l) +
        (m.choose (r + 1) * a ^ (r + 1)) ^ l := Finset.sum_range_succ _ _
  rw [hN] at htie
  obtain ⟨Nr, hNr⟩ : ∃ n : ℕ, n = ∑ i ∈ Finset.range (r + 1), (m.choose i * a ^ i) ^ l := ⟨_, rfl⟩
  obtain ⟨D1, hD1⟩ : ∃ n : ℕ, n = ∑ i ∈ Finset.range (r + 2), ((r + 1).choose i * a ^ i) ^ l :=
    ⟨_, rfl⟩
  obtain ⟨D0, hD0⟩ : ∃ n : ℕ, n = ∑ i ∈ Finset.range (r + 1), (r.choose i * a ^ i) ^ l := ⟨_, rfl⟩
  rw [← hNr, ← hD1, ← hD0] at htie
  rw [← hNr] at hA
  rw [← hD1, ← hD0]
  have hNz : (Nr : ℤ) = 1 + (a : ℤ) ^ l * A := by exact_mod_cast hA
  have htz : (Nr : ℤ) * D1 = (Nr + ((m.choose (r + 1) : ℤ) * (a : ℤ) ^ (r + 1)) ^ l) * D0 := by
    exact_mod_cast htie
  have hz : (Nr : ℤ) * ((D1 : ℤ) - D0) =
      (a : ℤ) ^ (l * (r + 1)) * (((m.choose (r + 1) : ℤ)) ^ l * D0) := by
    rw [mul_sub, htz, mul_comm l (r + 1), pow_mul]
    ring
  have hcop : IsCoprime ((a : ℤ) ^ (l * (r + 1))) (Nr : ℤ) := by
    apply IsCoprime.pow_left
    refine ⟨-((a : ℤ) ^ (l - 1) * A), 1, ?_⟩
    have hp : (a : ℤ) ^ l = (a : ℤ) ^ (l - 1) * a := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hNz, hp]
    ring
  have hdvd : (a : ℤ) ^ (l * (r + 1)) ∣ ((D1 : ℤ) - D0) * (Nr : ℤ) :=
    ⟨((m.choose (r + 1) : ℤ)) ^ l * D0, by rw [mul_comm, hz]⟩
  exact hcop.dvd_of_dvd_mul_right hdvd

theorem tie_x_full (a m l r' : ℕ) (hl : 0 < l) (ha : 0 < a)
    (h : x m l (a : ℝ) (r' + 1) = x m l (a : ℝ) (r' + 2)) :
    (a : ℤ) ^ (l * (r' + 1 + 1)) ∣
      ((∑ i ∈ Finset.range (r' + 1 + 2), ((r' + 1 + 1).choose i * a ^ i) ^ l : ℕ) : ℤ) -
        ((∑ i ∈ Finset.range (r' + 1 + 1), ((r' + 1).choose i * a ^ i) ^ l : ℕ) : ℤ) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hD1 : (0 : ℝ) < ∑ i ∈ Finset.range (r' + 1 + 1), (((r' + 1).choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
    apply Finset.sum_pos
    · intro i hi
      have : i ≤ r' + 1 := by
        have := Finset.mem_range.1 hi
        omega
      have hc : (0 : ℝ) < ((r' + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos this
      positivity
    · exact Finset.nonempty_range_iff.2 (by omega)
  have hD2 : (0 : ℝ) < ∑ i ∈ Finset.range (r' + 2 + 1), (((r' + 2).choose i : ℝ) * (a : ℝ) ^ i) ^ l := by
    apply Finset.sum_pos
    · intro i hi
      have : i ≤ r' + 2 := by
        have := Finset.mem_range.1 hi
        omega
      have hc : (0 : ℝ) < ((r' + 2).choose i : ℝ) := by exact_mod_cast Nat.choose_pos this
      positivity
    · exact Finset.nonempty_range_iff.2 (by omega)
  unfold x at h
  rw [div_eq_div_iff hD1.ne' hD2.ne'] at h
  have hnat : (∑ i ∈ Finset.range (r' + 2), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 3), ((r' + 2).choose i * a ^ i) ^ l) =
      (∑ i ∈ Finset.range (r' + 3), (m.choose i * a ^ i) ^ l) *
        (∑ i ∈ Finset.range (r' + 2), ((r' + 1).choose i * a ^ i) ^ l) := by
    exact_mod_cast h
  exact tie_dvd_full a m l (r' + 1) hl hnat

theorem x_zero_ne_one (a m l : ℕ) (hl : 0 < l) (ha : 0 < a) (hm : 2 ≤ m) :
    x m l (a : ℝ) 0 ≠ x m l (a : ℝ) (0 + 1) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : x m l (a : ℝ) 0 = 1 := by simp [x]
  have h1 : x m l (a : ℝ) (0 + 1) = (1 + ((m : ℝ) * a) ^ l) / (1 + (a : ℝ) ^ l) := by
    simp [x, Finset.sum_range_succ]
  rw [h0, h1]
  have hpow : (a : ℝ) ^ l < ((m : ℝ) * a) ^ l :=
    pow_lt_pow_left₀ (by nlinarith) haR.le (by omega)
  have hden : (0 : ℝ) < 1 + (a : ℝ) ^ l := by positivity
  have : (1 : ℝ) < (1 + ((m : ℝ) * a) ^ l) / (1 + (a : ℝ) ^ l) := by
    rw [lt_div_iff₀ hden]; linarith
  exact this.ne

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2604_14639_R1_H3_R2.H2 := by
  intro h1 h2 h3 l a m hl ha hm
  obtain ⟨c, hc⟩ : ∃ c, c = (a * m + a + 2) / (2 * a + 1) := ⟨_, rfl⟩
  rw [← hc]
  have hcm : c + 1 ≤ m := by
    have : c < m := by
      rw [hc, Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    omega
  have hc1 : 1 ≤ c := by
    rw [hc, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have nt : ∀ r : ℕ, c' + 1 ≤ r + 1 → r ≤ c' + 1 → x m l (a : ℝ) r ≠ x m l (a : ℝ) (r + 1) := by
    intro r hr1 hr2
    rcases Nat.even_or_odd a with he | ho
    · rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact x_zero_ne_one a m l hl ha hm
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        exact no_tie_even a m l r' hl ha he
    · by_cases ha1 : a = 1
      · exact h2 l a m r hl ha1 hm (by rw [← hc]; exact hr1) (by rw [← hc]; exact hr2)
      · have ha3 : 3 ≤ a := by
          obtain ⟨b, hb⟩ := ho
          omega
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact x_zero_ne_one a m l hl ha hm
        · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          intro h
          exact h3 a l (r' + 1) ha3 ho hl (by omega) (tie_x_full a m l r' hl ha h)
  obtain ⟨j, hjm, hup, hdown⟩ := h1 m l a (by omega) hl ha
  have n1 := nt c' (by omega) (by omega)
  have n2 := nt (c' + 1) (by omega) (by omega)
  by_cases hA : x m l (a : ℝ) c' < x m l (a : ℝ) (c' + 1)
  · by_cases hB : x m l (a : ℝ) (c' + 1 + 1) < x m l (a : ℝ) (c' + 1)
    · refine ⟨c' + 1, by omega, by omega, ?_⟩
      intro s hs1 hs2 hsr
      have : s = c' ∨ s = c' + 1 + 1 := by omega
      rcases this with rfl | rfl
      · exact hA
      · exact hB
    · have hB' : x m l (a : ℝ) (c' + 1) < x m l (a : ℝ) (c' + 1 + 1) :=
        lt_of_le_of_ne (not_lt.1 hB) n2
      refine ⟨c' + 1 + 1, by omega, by omega, ?_⟩
      intro s hs1 hs2 hsr
      have : s = c' ∨ s = c' + 1 := by omega
      rcases this with rfl | rfl
      · exact lt_trans hA hB'
      · exact hB'
  · have hA' : x m l (a : ℝ) (c' + 1) < x m l (a : ℝ) c' :=
      lt_of_le_of_ne (not_lt.1 hA) (Ne.symm n1)
    have hj : j ≤ c' := by
      by_contra hlt
      have := hup c' (by omega)
      linarith
    have hd := hdown (c' + 1) (by omega) (by omega)
    refine ⟨c', by omega, by omega, ?_⟩
    intro s hs1 hs2 hsr
    have : s = c' + 1 ∨ s = c' + 1 + 1 := by omega
    rcases this with rfl | rfl
    · exact hA'
    · exact lt_of_le_of_lt hd hA'

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R1
