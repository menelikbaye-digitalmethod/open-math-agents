import OMAStatements.S_oeis_a119598

-- Problem: A119598: Numbers that are repunits in four or more bases.
-- Credit: @sobrien032

/-- A list of `k` equal digits `d` has the value `d * (1 + b + ... + b^(k-1))` in base `b`. -/
theorem OMA.S_oeis_a119598_aux.ofDigits_replicate (b d k : ℕ) :
    Nat.ofDigits b (List.replicate k d) = d * ∑ i ∈ Finset.range k, b ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∑ i ∈ Finset.range k, b ^ (i + 1) = b * ∑ i ∈ Finset.range k, b ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => pow_succ' b i)
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, Finset.sum_range_succ', pow_zero, h]
    ring

/-- A prime that is Brazilian in base `b` is `1 + b + ... + b^(m-1)` for some `m ≥ 3`: its digits
are all equal to some `d`, so `p = d * (1 + b + ... + b^(k-1))`; then `d = 1` because `d < b < p`,
and `k ≥ 3` because `k ≤ 2` would give `p ≤ 1` or `p = b + 1`. -/
theorem OMA.S_oeis_a119598_aux.repunit_of_brazilian {p b : ℕ} (hp : p.Prime)
    (h : OMA.S_oeis_a119598.IsBrazilianInBase p b) :
    ∃ m, 3 ≤ m ∧ p = ∑ i ∈ Finset.range m, b ^ i := by
  obtain ⟨hb1, hb2, hall⟩ := h
  have hp2 : 2 ≤ p := hp.two_le
  have hne : Nat.digits b p ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp.ne_zero
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨k, hk⟩ : ∃ k, (Nat.digits b p).length = k := ⟨_, rfl⟩
  have hrep : Nat.digits b p = List.replicate k d :=
    List.eq_replicate_iff.mpr ⟨hk, fun x hx => hall x hx d hd⟩
  have hdb : d < b := Nat.digits_lt_base hb1 hd
  have hval : d * ∑ i ∈ Finset.range k, b ^ i = p := by
    have h0 := Nat.ofDigits_digits b p
    rwa [hrep, OMA.S_oeis_a119598_aux.ofDigits_replicate] at h0
  have hd1 : d = 1 := by
    rcases hp.eq_one_or_self_of_dvd d ⟨_, hval.symm⟩ with h1 | h1
    · exact h1
    · omega
  subst hd1
  rw [one_mul] at hval
  refine ⟨k, ?_, hval.symm⟩
  by_contra hk3
  have hk3' : k < 3 := by omega
  interval_cases k <;> simp [Finset.sum_range_succ] at hval <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a119598.main := by
  intro hG
  refine ⟨⟨by norm_num, by norm_num⟩, fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨hp, b, c, hbc, hb, hc⟩
    obtain ⟨m, hm, hpm⟩ := OMA.S_oeis_a119598_aux.repunit_of_brazilian hp hb
    obtain ⟨n, hn, hpn⟩ := OMA.S_oeis_a119598_aux.repunit_of_brazilian hp hc
    rcases Nat.lt_or_gt_of_ne hbc with h | h
    · rcases hG c b n m hb.1 h (by omega) (by omega) (hpn.symm.trans hpm) with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl (hpn.trans (by decide))
      · exact Or.inr (hpn.trans (by decide))
    · rcases hG b c m n hc.1 h (by omega) (by omega) (hpm.symm.trans hpn) with
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · exact Or.inl (hpm.trans (by decide))
      · exact Or.inr (hpm.trans (by decide))
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, 2, 5, by norm_num, ⟨by norm_num, by norm_num, ?_⟩,
        ⟨by norm_num, by norm_num, ?_⟩⟩ <;> norm_num
    · refine ⟨by norm_num, 2, 90, by norm_num, ⟨by norm_num, by norm_num, ?_⟩,
        ⟨by norm_num, by norm_num, ?_⟩⟩ <;> norm_num
