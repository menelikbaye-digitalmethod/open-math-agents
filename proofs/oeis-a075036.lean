import OMAStatements.S_oeis_a075036

open OMA.S_oeis_a075036

-- Products of prime-exponent increments make the bounded search inexpensive.
private def divisorCount (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.primeFactors.prod (fun p => n.factorization p + 1)

private theorem divisorCount_eq (n : ℕ) : divisorCount n = d n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rfl
  · simpa [divisorCount, hn, d] using (Nat.card_divisors hn).symm

private def hasTwelve (k : ℕ) : Bool :=
  (divisorCount k == 12) && (divisorCount (k + 1) == 12)

private theorem least_witness : a 6 = 735 := by
  have witness : d 735 = 12 ∧ d (735 + 1) = 12 := by
    rw [← divisorCount_eq 735, ← divisorCount_eq (735 + 1)]
    decide +kernel
  have before : (List.range 735).all (fun k => !hasTwelve k) = true := by
    decide +kernel
  apply le_antisymm (Nat.sInf_le witness)
  by_contra! hlt
  have nonempty : {k : ℕ | d k = 12 ∧ d (k + 1) = 12}.Nonempty := ⟨735, witness⟩
  have mem : d (a 6) = 12 ∧ d (a 6 + 1) = 12 := Nat.sInf_mem nonempty
  have check := List.all_eq_true.mp before (a 6) (List.mem_range.mpr hlt)
  simp [hasTwelve, divisorCount_eq, mem.1, mem.2] at check

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a075036.main) := by
  intro h
  have oddCase := (h 6 (by decide)).2
  rw [least_witness] at oddCase
  have hle := (oddCase (by decide)).1 7 (by decide)
  have h7 : 2 ≤ padicValNat 7 735 :=
    (padicValNat_dvd_iff_le_of_ne_one (by decide) (by decide)).mp (by decide)
  have h3 : ¬ 2 ≤ padicValNat 3 735 := fun h =>
    (show ¬ 3 ^ 2 ∣ 735 by decide)
      ((padicValNat_dvd_iff_le_of_ne_one (by decide) (by decide)).mpr h)
  exact h3 (h7.trans hle)
