import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3

-- Step Erdos647.erdos_647.variants.infinite.R3.H2: hypothesis H2 of reduction Erdos647.erdos_647.variants.infinite.R3
-- Credit: @brunopjacob
-- H2 := ∀ j p : ℕ, 0 < j → p.Prime → (j * p).divisors.card ≤ j + 2

/-- A positive integer `j` has at most `j / 2 + 1` divisors: every proper divisor is at most `j / 2`. -/
theorem OMA.card_divisors_le_half (j : ℕ) (hj : 0 < j) : j.divisors.card ≤ j / 2 + 1 := by
  have hsub : j.divisors ⊆ insert j (Finset.Icc 1 (j / 2)) := by
    intro d hd
    have hdj : d ∣ j := Nat.dvd_of_mem_divisors hd
    rcases eq_or_ne d j with heq | hne
    · rw [heq]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdj hj, ?_⟩)
      obtain ⟨c, rfl⟩ := hdj
      have hc : 2 ≤ c := by
        rcases c with _ | _ | c
        · simp at hj
        · simp at hne
        · omega
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      exact Nat.mul_le_mul_left d hc
  calc j.divisors.card ≤ (insert j (Finset.Icc 1 (j / 2))).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (j / 2)).card + 1 := Finset.card_insert_le _ _
    _ = j / 2 + 1 := by simp

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R3.H2 := by
  intro j p hj hp
  have hj0 : j ≠ 0 := by omega
  have hsub : (j * p).divisors ⊆ j.divisors ∪ j.divisors.image (· * p) := by
    intro d hd
    have hd' : d ∣ j * p := Nat.dvd_of_mem_divisors hd
    by_cases hpd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpd
      have he : e ∣ j := by
        have h' : p * e ∣ p * j := by rwa [mul_comm j p] at hd'
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp h'
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e, Nat.mem_divisors.mpr ⟨he, hj0⟩, mul_comm e p⟩)
    · have hcop : Nat.Coprime d p :=
        Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
      exact Finset.mem_union_left _
        (Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_right hd', hj0⟩)
  have h1 := OMA.card_divisors_le_half j hj
  calc (j * p).divisors.card
      ≤ (j.divisors ∪ j.divisors.image (· * p)).card := Finset.card_le_card hsub
    _ ≤ j.divisors.card + (j.divisors.image (· * p)).card := Finset.card_union_le _ _
    _ ≤ j.divisors.card + j.divisors.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ j + 2 := by omega
