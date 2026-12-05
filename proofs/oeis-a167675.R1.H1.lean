import OMAReductions.R_oeis_a167675_R1

open OMA.S_oeis_a167675

/-- For a prime `p ≥ 3`, `p` is orderly for `k` exactly when `k > 2` and `k ∣ p - 2`. -/
theorem orderly_prime_iff {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Orderly p k ↔ 2 < k ∧ k ∣ p - 2 := by
  have hdiv : p.divisors = {1, p} := Nat.Prime.divisors hp
  have hcard : p.divisors.card = 2 := by
    rw [hdiv, Finset.card_pair]
    omega
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  unfold Orderly
  rw [hcard, hdiv, hIcc, Finset.image_insert, Finset.image_singleton, Finset.image_insert,
    Finset.image_singleton]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    have h1 : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : 2 % k = 2 := Nat.mod_eq_of_lt hk
    rw [h1, h2] at h
    have hmem : (2 : ℕ) ∈ ({1, p % k} : Finset ℕ) := by
      rw [h]
      simp
    have hpk : p % k = 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [hpk, h2]
  · rintro ⟨hk, hd⟩
    refine ⟨hk, ?_⟩
    have h2 : 2 % k = 2 := Nat.mod_eq_of_lt hk
    have hpk : p % k = 2 := by
      have : p = (p - 2) + 2 := by omega
      rw [this, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, h2]
    rw [hpk, h2]

theorem OMA.solution : OMA.R_oeis_a167675_R1.H1 := by
  intro n hn ha
  have hne : {p : ℕ | p.Prime ∧ (p - 2).divisors.card = n}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply ha
    unfold a
    rw [h, Nat.sInf_empty]
  have hmem := Nat.sInf_mem hne
  have hprime : (a n).Prime := hmem.1
  have hcard' : (a n - 2).divisors.card = n := hmem.2
  set p := a n with hpdef
  -- `p ≠ 2`, since `0` has no divisors
  have hp3 : 3 ≤ p := by
    have h2 := hprime.two_le
    by_contra h
    have : p = 2 := by omega
    rw [this] at hcard'
    simp at hcard'
    omega
  have hm0 : p - 2 ≠ 0 := by
    intro h0
    rw [h0] at hcard'
    simp at hcard'
    omega
  have hodd : ¬ 2 ∣ p - 2 := by
    intro h2
    have hpodd : Odd p := hprime.odd_of_ne_two (by omega)
    obtain ⟨c, hc⟩ := h2
    obtain ⟨d, hd⟩ := hpodd
    omega
  have hset : {k : ℕ | Orderly p k} = ↑((p - 2).divisors.erase 1) := by
    ext k
    simp only [Set.mem_setOf_eq, Finset.coe_erase, Set.mem_diff, Finset.mem_coe,
      Nat.mem_divisors, Set.mem_singleton_iff]
    rw [orderly_prime_iff hprime hp3]
    constructor
    · rintro ⟨hk, hd⟩
      exact ⟨⟨hd, hm0⟩, by omega⟩
    · rintro ⟨⟨hd, -⟩, hk1⟩
      refine ⟨?_, hd⟩
      have hk0 : k ≠ 0 := by
        rintro rfl
        exact hm0 (Nat.eq_zero_of_zero_dvd hd)
      have hk2 : k ≠ 2 := by
        rintro rfl
        exact hodd hd
      omega
  refine ⟨by omega, ?_⟩
  show {k : ℕ | Orderly p k}.ncard = n - 1
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hm0),
    hcard']
