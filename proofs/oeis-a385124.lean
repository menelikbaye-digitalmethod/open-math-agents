import OMAStatements.S_oeis_a385124

namespace A385124Proof

private def offset : Fin 7 → ℕ := ![1, 11, 13, 17, 19, 23, 29]

private theorem offset_bounds (i : Fin 7) : 0 < offset i ∧ offset i < 30 := by
  fin_cases i <;> decide

private theorem offset_injective : Function.Injective offset := by
  decide

private theorem possible_residue (r : ℕ) (hr : 0 < r) (hr' : r < 30)
    (h2 : ¬ 2 ∣ r) (h3 : ¬ 3 ∣ r) (h5 : ¬ 5 ∣ r) (h7 : ¬ 7 ∣ r) :
    ∃ i : Fin 7, offset i = r := by
  have h : ∀ s : Fin 30, 0 < s.val → ¬ 2 ∣ s.val → ¬ 3 ∣ s.val →
      ¬ 5 ∣ s.val → ¬ 7 ∣ s.val → ∃ i : Fin 7, offset i = s.val := by decide
  exact h ⟨r, hr'⟩ hr h2 h3 h5 h7

private theorem admissible (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, ∀ i : Fin 7, ¬ p ∣ offset i + 210 + 210 * n := by
  by_cases hsmall : p ≤ 7
  · use 0
    intro i
    interval_cases p <;> norm_num at hp
    all_goals fin_cases i <;> decide
  let _ : Fact p.Prime := ⟨hp⟩
  have hlarge : 7 < p := Nat.lt_of_not_ge hsmall
  have h210 : (210 : ZMod p) ≠ 0 := by
    change ((210 : ℕ) : ZMod p) ≠ 0
    intro hh
    have h := (ZMod.natCast_eq_zero_iff 210 p).mp hh
    change p ∣ (2 * 3) * (5 * 7) at h
    obtain h | h := hp.dvd_mul.mp h
    · obtain h | h := hp.dvd_mul.mp h
      · exact (not_le_of_gt (by omega : 2 < p)) (Nat.le_of_dvd (by decide) h)
      · exact (not_le_of_gt (by omega : 3 < p)) (Nat.le_of_dvd (by decide) h)
    · obtain h | h := hp.dvd_mul.mp h
      · exact (not_le_of_gt (by omega : 5 < p)) (Nat.le_of_dvd (by decide) h)
      · exact (not_le_of_gt hlarge) (Nat.le_of_dvd (by decide) h)
  let bad (i : Fin 7) : ZMod p := -((offset i + 210 : ℕ) : ZMod p) / 210
  let badSet := Finset.univ.image bad
  have hcard : badSet.card < Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact (Finset.card_image_le.trans (by simp)).trans_lt hlarge
  obtain ⟨z, hz⟩ : ∃ z : ZMod p, z ∉ badSet := by
    by_contra! h
    have hh : badSet = Finset.univ := Finset.eq_univ_of_forall h
    simp [hh] at hcard
  refine ⟨z.val, fun i hd => hz ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_univ _, ?_⟩
  have he : ((offset i + 210 : ℕ) : ZMod p) + 210 * z = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (offset i + 210 + 210 * z.val) p).mpr hd
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using h
  apply (div_eq_iff h210).2
  linear_combination -he

private theorem seven_primes (n : ℕ) (hn : 0 < n)
    (hp : ∀ i : Fin 7, (210 * n + offset i).Prime) :
    7 * n ∈ OMA.S_oeis_a385124.A385124 := by
  let numbers := Finset.univ.image fun i : Fin 7 => 210 * n + offset i
  have hset :
      (Finset.Ioo (30 * (7 * n)) (30 * (7 * n) + 30)).filter Nat.Prime = numbers := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioo, numbers, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hl, hu⟩, hprime⟩
      let r := p - 210 * n
      have hpr : p = 210 * n + r := by dsimp [r]; omega
      have hr : 0 < r := by omega
      have hr' : r < 30 := by omega
      have forbidden (d : ℕ) (hd : d ∣ 210) (hd' : 2 ≤ d) (hsmall : d ≤ 7) : ¬ d ∣ r := by
        intro h
        have hdiv : d ∣ p := hpr ▸ dvd_add (dvd_mul_of_dvd_left hd n) h
        have hclose := (Nat.dvd_prime_two_le hprime hd').mp hdiv
        omega
      obtain ⟨i, hi⟩ := possible_residue r hr hr'
        (forbidden 2 (by decide) (by decide) (by decide))
        (forbidden 3 (by decide) (by decide) (by decide))
        (forbidden 5 (by decide) (by decide) (by decide))
        (forbidden 7 (by decide) (by decide) (by decide))
      exact ⟨i, by omega⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨hpos, hlt⟩ := offset_bounds i
      exact ⟨⟨by omega, by omega⟩, hp i⟩
  change (Finset.filter Nat.Prime (Finset.Ioo (30 * (7 * n)) (30 * (7 * n) + 30))).card = 7
  rw [hset, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    change 210 * n + offset i = 210 * n + offset j at hij
    exact offset_injective (Nat.add_left_cancel hij)

end A385124Proof

/-- Apply Dickson's conjecture to the seven residues of OEIS A100418. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a385124.main := by
  intro H
  have hgood := H 7 (fun i => A385124Proof.offset i + 210) (fun _ => 210)
    (fun _ => by decide) A385124Proof.admissible
  have himage := hgood.image (f := fun n => 7 * (n + 1)) (by
    intro a _ b _ hab
    change 7 * (a + 1) = 7 * (b + 1) at hab
    omega)
  apply himage.mono
  rintro _ ⟨n, hn, rfl⟩
  apply A385124Proof.seven_primes (n + 1) (by omega)
  intro i
  have hi := hn i
  convert hi using 1
  omega
