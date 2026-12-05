import OMAStatements.S_oeis_a332067

open OMA.S_oeis_a332067

theorem OMA.solution : type_of% @OMA.S_oeis_a332067.main := by
  intro moves filled cell t d hpos hinj hused hdisj hup hempty hbound
  have hmono : Monotone filled := monotone_nat_of_le_succ fun s => by
    rw [hup]
    exact Set.subset_union_left
  have hstay (s : ℕ) (hs : t ≤ s) : cell ∉ (moves s).cells := by
    intro hmem
    have hdis : Disjoint (filled t) (moves s).cells :=
      (hdisj s).mono_left (hmono hs)
    have hlen := hbound _ _ _ hmem hdis
    obtain ⟨earlier, hearlier, heq⟩ := hused (moves s).value (hpos s)
      ((Nat.lt_base_pow_length_digits (by decide : 1 < 10)).trans_le
        (pow_le_pow_right₀ (by decide : 1 ≤ (10 : ℕ)) hlen))
    have he : earlier = s := hinj heq
    omega
  intro s hs
  induction s with
  | zero =>
    have he : t = 0 := by omega
    simpa only [he] using hempty
  | succ s ih =>
    by_cases ht : t ≤ s
    · rw [hup]
      rintro (h | h)
      · exact ih ht h
      · exact hstay s ht h
    · have he : s + 1 = t := by omega
      simpa only [he] using hempty
