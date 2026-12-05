import OMAStatements.S_oeis_a276116
import Mathlib

open OMA.S_oeis_a276116

open ArithmeticFunction

theorem inv_exists (A B : ℕ) (hB : 1 ≤ B) (h : Nat.Coprime A B) :
    ∃ r, B ∣ A * r + 1 := by
  refine ⟨(B - 1) * A ^ (Nat.totient B - 1), ?_⟩
  have ht : 0 < Nat.totient B := Nat.totient_pos.mpr hB
  have e : A * ((B - 1) * A ^ (Nat.totient B - 1)) = (B - 1) * A ^ Nat.totient B := by
    rw [show Nat.totient B = Nat.totient B - 1 + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring
  rw [e]
  have h1 : A ^ Nat.totient B ≡ 1 [MOD B] := Nat.ModEq.pow_totient h
  have h2 : (B - 1) * A ^ Nat.totient B + 1 ≡ (B - 1) * 1 + 1 [MOD B] :=
    Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ h1)
  rw [show (B - 1) * 1 + 1 = B by omega] at h2
  exact (Nat.modEq_zero_iff_dvd.mp (h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)))

theorem twoforms (l c d : ℕ) (hl : l.Prime) (hc : ¬ l ∣ c) (t1 t2 : ℕ) (h12 : t1 < t2)
    (hlt : t2 - t1 < l) (h1 : l ∣ c * t1 + d) (h2 : l ∣ c * t2 + d) : False := by
  have h3 : l ∣ c * (t2 - t1) := by
    have : c * (t2 - t1) = (c * t2 + d) - (c * t1 + d) := by
      rw [Nat.mul_sub]; omega
    rw [this]; exact Nat.dvd_sub h2 h1
  rcases hl.dvd_mul.1 h3 with h | h
  · exact hc h
  · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)

theorem adm (A B r s : ℕ) (hrs : B * s = A * r + 1) (hcop : Nat.Coprime A B)
    (h2 : 2 ∣ A ∨ 2 ∣ B) (l : ℕ) (hl : l.Prime) :
    ∃ t, ¬ l ∣ (B * t + r) * (A * t + s) := by
  have hl1 := hl.one_lt
  by_cases hB : l ∣ B
  · have hA : ¬ l ∣ A := fun hA => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨l, hl, hA, hB⟩) hcop
    have hr : ∀ t, ¬ l ∣ B * t + r := by
      intro t h
      have : l ∣ r := (Nat.dvd_add_right (dvd_mul_of_dvd_left hB t)).1 h
      have : l ∣ A * r + 1 := hrs ▸ dvd_mul_of_dvd_left hB s
      exact hl.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right ‹l ∣ r› A)).1 this)
    by_contra hc
    simp only [not_exists, not_not] at hc
    rcases hl.dvd_mul.1 (hc 0) with a0 | b0
    · exact hr 0 a0
    rcases hl.dvd_mul.1 (hc 1) with a1 | b1
    · exact hr 1 a1
    exact twoforms l A s hl hA 0 1 (by norm_num) (by omega) b0 b1
  by_cases hA : l ∣ A
  · have hs : ∀ t, ¬ l ∣ A * t + s := by
      intro t h
      have : l ∣ s := (Nat.dvd_add_right (dvd_mul_of_dvd_left hA t)).1 h
      have : l ∣ A * r + 1 := hrs ▸ dvd_mul_of_dvd_right ‹l ∣ s› B
      exact hl.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left hA r)).1 this)
    by_contra hc
    simp only [not_exists, not_not] at hc
    rcases hl.dvd_mul.1 (hc 0) with a0 | b0
    swap; · exact hs 0 b0
    rcases hl.dvd_mul.1 (hc 1) with a1 | b1
    swap; · exact hs 1 b1
    exact twoforms l B r hl hB 0 1 (by norm_num) (by omega) a0 a1
  have hl3 : 3 ≤ l := by
    rcases h2 with h | h
    · have : l ≠ 2 := by rintro rfl; exact hA h
      have := hl.two_le; omega
    · have : l ≠ 2 := by rintro rfl; exact hB h
      have := hl.two_le; omega
  by_contra hc
  simp only [not_exists, not_not] at hc
  rcases hl.dvd_mul.1 (hc 0) with a0 | b0 <;> rcases hl.dvd_mul.1 (hc 1) with a1 | b1 <;>
    rcases hl.dvd_mul.1 (hc 2) with a2 | b2
  all_goals first
    | exact twoforms l B r hl hB 0 1 (by norm_num) (by omega) a0 a1
    | exact twoforms l B r hl hB 0 2 (by norm_num) (by omega) a0 a2
    | exact twoforms l B r hl hB 1 2 (by norm_num) (by omega) a1 a2
    | exact twoforms l A s hl hA 0 1 (by norm_num) (by omega) b0 b1
    | exact twoforms l A s hl hA 0 2 (by norm_num) (by omega) b0 b2
    | exact twoforms l A s hl hA 1 2 (by norm_num) (by omega) b1 b2

theorem OMA.solution : type_of% @OMA.S_oeis_a276116.main := by
  intro hD n hn
  rcases Nat.lt_or_ge n 2 with h1 | h2n
  · obtain rfl : n = 1 := by omega
    refine ⟨2, by norm_num, ?_⟩
    rw [cardFactors_apply_prime (by norm_num), cardFactors_apply_prime (by norm_num)]
  set x := cardFactors (n + 1) with hx
  set y := cardFactors n with hy
  have hx0 : x ≠ 0 := (cardFactors_pos_iff_one_lt.mpr (by omega)).ne'
  have hy0 : y ≠ 0 := (cardFactors_pos_iff_one_lt.mpr (by omega)).ne'
  have hcop0 : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  have hcop : Nat.Coprime (n ^ x) ((n + 1) ^ y) := Nat.Coprime.pow x y hcop0
  have hB1 : 1 ≤ (n + 1) ^ y := Nat.one_le_pow _ _ (by omega)
  have hA1 : 1 ≤ n ^ x := Nat.one_le_pow _ _ (by omega)
  obtain ⟨r, hr⟩ := inv_exists _ _ hB1 hcop
  obtain ⟨s, hs⟩ := hr
  have h2 : 2 ∣ n ^ x ∨ 2 ∣ (n + 1) ^ y := by
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inl (dvd_pow (even_iff_two_dvd.mp he) hx0)
    · exact Or.inr (dvd_pow (by obtain ⟨j, rfl⟩ := ho; exact ⟨j + 1, by ring⟩) hy0)
  have hS := hD 2 ![(n + 1) ^ y, n ^ x] ![r, s] (by intro i; fin_cases i <;> simp <;> omega)
    (by
      intro l hl
      obtain ⟨t, ht⟩ := adm (n ^ x) ((n + 1) ^ y) r s hs.symm hcop h2 l hl
      exact ⟨t, by simpa [Fin.prod_univ_two] using ht⟩)
  obtain ⟨t, ht⟩ := hS.nonempty
  have hp := ht 0
  have hq := ht 1
  simp at hp hq
  refine ⟨n ^ (x - 1) * ((n + 1) ^ y * t + r), ?_, ?_⟩
  · have := hp.one_lt
    have : 1 ≤ n ^ (x - 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · have e1 : n ^ (x - 1) * ((n + 1) ^ y * t + r) * n = n ^ x * ((n + 1) ^ y * t + r) := by
      rw [show x = x - 1 + 1 by omega, pow_succ]
      simp only [Nat.add_sub_cancel]
      ring
    have e2 : n ^ x * ((n + 1) ^ y * t + r) + 1 = (n + 1) ^ y * (n ^ x * t + s) := by
      rw [mul_add, mul_add, ← hs]; ring
    rw [e1, e2, cardFactors_mul (by positivity) hp.ne_zero,
      cardFactors_mul (by positivity) hq.ne_zero, cardFactors_apply_prime hp,
      cardFactors_apply_prime hq, cardFactors_pow, cardFactors_pow, ← hx, ← hy, mul_comm]
