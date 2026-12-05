import OMAStatements.S_mo_358880

open OMA.S_mo_358880

private lemma hitPrime_one_two_zero_eq_two {p : ℕ} (hp : HitPrime 1 2 0 p) : p = 2 := by
  obtain ⟨hprime, i, _, hdvd⟩ := hp
  have h1 : (p : ℤ) ∣ ((2 ^ i : ℕ) : ℤ) := by
    simpa [Nat.cast_pow] using hdvd
  have hnat : p ∣ 2 ^ i := Int.ofNat_dvd.mp h1
  have h2 : p ∣ 2 := hprime.dvd_of_dvd_pow hnat
  exact (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h2

private lemma hitCount_one_two_zero_le_one (x : ℕ) : hitCount 1 2 0 x ≤ 1 := by
  unfold hitCount
  classical
  have hsub : (Finset.range (x + 1)).filter (HitPrime 1 2 0) ⊆ {2} := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_singleton]
    exact hitPrime_one_two_zero_eq_two hp.2
  calc ((Finset.range (x + 1)).filter (HitPrime 1 2 0)).card
      ≤ ({2} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358880.main) := by
  intro hmain
  obtain ⟨c, hc_pos, hev⟩ := hmain 1 2 0 le_rfl (by omega)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨x₀, hx₀⟩ := hev
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c)
  obtain ⟨S, hS_sub, hS_card⟩ :=
    (Nat.infinite_setOf_prime).exists_subset_card_eq N
  let x : ℕ := max x₀ (S.sup id)
  have hS_range : S ⊆ (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hS_sub hp⟩
    have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
    have : S.sup id ≤ x := le_max_right _ _
    omega
  have hpc : N ≤ primeCount x := by
    unfold primeCount
    rw [← hS_card]
    exact Finset.card_le_card hS_range
  have hbound : c * (primeCount x : ℝ) ≤ (hitCount 1 2 0 x : ℝ) :=
    hx₀ x (le_max_left _ _)
  have hhit : (hitCount 1 2 0 x : ℝ) ≤ 1 := by
    exact_mod_cast hitCount_one_two_zero_le_one x
  have h1lt : (1 : ℝ) < c * (N : ℝ) := by
    have := (div_lt_iff₀ hc_pos).mp hN
    linarith
  have hle_cN : c * (N : ℝ) ≤ c * (primeCount x : ℝ) := by
    have hNle : (N : ℝ) ≤ (primeCount x : ℝ) := by exact_mod_cast hpc
    exact mul_le_mul_of_nonneg_left hNle hc_pos.le
  linarith
