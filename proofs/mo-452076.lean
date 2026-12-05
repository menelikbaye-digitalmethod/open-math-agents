import OMAStatements.S_mo_452076

open ArithmeticFunction OMA.S_mo_452076

theorem OMA452076.inner (n d : ℕ) (hd : d ∣ n) (hn : 1 ≤ n) (c : ℚ) :
    ∑ k ∈ Finset.Icc 1 n, (if d ∣ k then c * d / k else 0) = c * OMA.S_mo_452076.H (n / d) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  rw [← Finset.sum_filter, OMA.S_mo_452076.H, Finset.mul_sum]
  symm
  apply Finset.sum_nbij' (fun j => d * j) (fun k => k / d)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    refine ⟨⟨?_, ?_⟩, dvd_mul_right d j⟩
    · nlinarith
    · calc d * j ≤ d * (n / d) := Nat.mul_le_mul_left d hj.2
        _ = n := Nat.mul_div_cancel' hd
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hk2⟩, m, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left m hd0]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hk1
      · exact h
    · obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left q hd0]
      exact le_of_mul_le_mul_left hk2 hd0
  · intro j _
    exact Nat.mul_div_cancel_left j hd0
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    have hj0 : (j : ℚ) ≠ 0 := by
      have : 0 < j := hj.1
      positivity
    have hd0' : (d : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp

theorem OMA452076.gcd_sum (n k : ℕ) (hn : 1 ≤ n) (f : ℕ → ℚ) :
    ∑ d ∈ (Nat.gcd n k).divisors, f d = ∑ d ∈ n.divisors, if d ∣ k then f d else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext d
  have hg : Nat.gcd n k ≠ 0 := Nat.gcd_ne_zero_left (by omega)
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, hg⟩

theorem OMA.solution : type_of% @OMA.S_mo_452076.main := by
  intro n hn
  have step : ∀ k, (a (Nat.gcd n k) : ℚ) / k =
      ∑ d ∈ n.divisors, if d ∣ k then (moebius d : ℚ) * d / k else 0 := by
    intro k
    rw [OMA.S_mo_452076.a]
    push_cast
    rw [OMA452076.gcd_sum n k hn (fun d => (d : ℚ) * (moebius d : ℚ)), Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> ring
  simp_rw [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [OMA452076.inner n d (Nat.dvd_of_mem_divisors hd) hn]


