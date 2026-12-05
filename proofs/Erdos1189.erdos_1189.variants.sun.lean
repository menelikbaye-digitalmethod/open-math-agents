import FormalConjectures.ErdosProblems.«1189»

/-! Shorter proof of Sun's irreducible covering set for an odd prime. -/

open Erdos1189 Finset

private lemma avoid (b : ℕ → ℤ) : ∀ n, ∃ r : ℤ, ∀ k < n, ¬ r ≡ b k [ZMOD (2 : ℤ) ^ (k + 1)]
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
    obtain ⟨r, hr⟩ := avoid b n
    by_cases h : r ≡ b n [ZMOD (2 : ℤ) ^ (n + 1)]
    · refine ⟨r + 2 ^ n, fun k hk hz => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact hr k hlt ((Int.add_modEq_right.of_dvd (pow_dvd_pow 2 hlt)).symm.trans hz)
      · have hd : (2 : ℤ) ^ (k + 1) ∣ 2 ^ k := by
          simpa using Int.modEq_iff_dvd.mp (h.trans hz.symm)
        have hle := Int.le_of_dvd (by positivity) hd
        rw [pow_succ] at hle
        linarith [show (0 : ℤ) < 2 ^ k by positivity]
    · exact ⟨r, fun k hk => (lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hr k) (fun e => e ▸ h)⟩

private lemma cover_dyadic (z : ℤ) :
    ∀ n, (∃ k < n, z ≡ (2 : ℤ) ^ k [ZMOD (2 : ℤ) ^ (k + 1)]) ∨ (2 : ℤ) ^ n ∣ z
  | 0 => Or.inr (by simp)
  | n + 1 => by
    rcases cover_dyadic z n with ⟨k, hk, hz⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨k, by omega, hz⟩
    · rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact Or.inr ⟨r, by ring⟩
      · exact Or.inl ⟨n, Nat.lt_succ_self n,
          Int.modEq_iff_dvd.mpr ⟨-r, by rw [pow_succ]; ring⟩⟩

theorem OMA.solution : type_of% @Erdos1189.erdos_1189.variants.sun := by
  intro p hp ⟨m₀, hm₀⟩
  set n := p - 1
  have hp2 : p ≠ 2 := by omega
  have hn : p = n + 1 := by have := hp.two_le; omega
  have hndvd : ∀ k : ℕ, ¬ p ∣ 2 ^ k := fun k h => hp2 (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h)
  have hcop : ∀ k : ℕ, (2 ^ k).Coprime p := fun k => (hp.coprime_iff_not_dvd.mpr (hndvd k)).symm
  obtain ⟨y, hy⟩ := Int.mod_coprime (hcop n)
  have hy' : (2 : ℤ) ^ n * y ≡ 1 [ZMOD p] := by exact_mod_cast hy
  have hmem : ∀ m, m ∈ (2 ^ n * p).divisors.filter (1 < ·) ↔
      (∃ k < n, m = 2 ^ (k + 1)) ∨ (∃ i ≤ n, m = 2 ^ i * p) := by
    intro m
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, hm⟩
      by_cases hpm : p ∣ m
      · obtain ⟨d, rfl⟩ := hpm
        have hd2 : d ∣ 2 ^ n := (mul_dvd_mul_iff_right hp.ne_zero).mp (by simpa [mul_comm] using hd)
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
        exact Or.inr ⟨i, hi, mul_comm _ _⟩
      · have hd2 : m ∣ 2 ^ n := ((hp.coprime_iff_not_dvd.mpr hpm).symm).dvd_of_dvd_mul_right hd
        obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd2
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by rintro rfl; simp at hm)
        exact Or.inl ⟨k, by omega, rfl⟩
    · have hne : 2 ^ n * p ≠ 0 := Nat.mul_ne_zero (by positivity) hp.ne_zero
      rintro (⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨⟨(pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _), hne⟩,
          one_lt_pow₀ (by decide) (Nat.succ_ne_zero k)⟩
      · exact ⟨⟨mul_dvd_mul_right (pow_dvd_pow 2 hi) p, hne⟩,
          hp.one_lt.trans_le (Nat.le_mul_of_pos_left p (by positivity))⟩
  refine ⟨⟨fun m hm => (mem_filter.mp hm).2,
      fun m => if p ∣ m then (2 : ℤ) ^ n * y * (m.factorization 2 : ℤ) else ((m / 2 : ℕ) : ℤ),
      fun z => ?_⟩, fun N hN ⟨_, a, ha⟩ => ?_⟩
  · rcases cover_dyadic z n with ⟨k, hk, hz⟩ | h2z
    · refine ⟨2 ^ (k + 1), (hmem _).mpr (Or.inl ⟨k, hk, rfl⟩), ?_⟩
      dsimp only
      rw [if_neg (hndvd (k + 1)), show 2 ^ (k + 1) / 2 = 2 ^ k by rw [pow_succ, Nat.mul_div_cancel _ Nat.two_pos]]
      exact_mod_cast hz
    · set t := (z % (p : ℤ)).toNat
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have ht : t < p := by
        have := Int.emod_lt_of_pos z (by exact_mod_cast hp.pos : (0 : ℤ) < p)
        have := Int.emod_nonneg z hpz
        omega
      have htz : (t : ℤ) = z % p := Int.toNat_of_nonneg (Int.emod_nonneg z hpz)
      have hfac : (2 ^ t * p).factorization 2 = t := by
        rw [Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, hp.factorization]
        simp [hp2]
      refine ⟨2 ^ t * p, (hmem _).mpr (Or.inr ⟨t, by omega, rfl⟩), ?_⟩
      dsimp only
      rw [if_pos (dvd_mul_left p _), hfac]
      have htn : t ≤ n := by omega
      have h1 : z ≡ (2 : ℤ) ^ n * y * t [ZMOD (2 : ℤ) ^ t] :=
        (Int.modEq_zero_iff_dvd.mpr ((pow_dvd_pow (2 : ℤ) htn).trans h2z)).trans
          (Int.modEq_zero_iff_dvd.mpr
            ((pow_dvd_pow (2 : ℤ) htn).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))).symm
      have h2 : z ≡ (2 : ℤ) ^ n * y * t [ZMOD p] :=
        (show z ≡ (t : ℤ) [ZMOD p] by change z % p = (t : ℤ) % p; rw [htz, Int.emod_emod]).trans
          (by simpa using (hy'.mul_right (t : ℤ)).symm)
      exact_mod_cast (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop t)).mp ⟨h1, h2⟩
  · obtain ⟨m, hm, hmN⟩ := (ssubset_iff_of_subset hN.subset).mp hN
    have hpair : ∃ (r : ℤ) (j : ℕ), j < p ∧
        (∀ k < n, 2 ^ (k + 1) ∈ N → ¬ r ≡ a (2 ^ (k + 1)) [ZMOD (2 : ℤ) ^ (k + 1)]) ∧
        (2 ^ j * p ∈ N → ¬ r ≡ a (2 ^ j * p) [ZMOD (2 : ℤ) ^ j]) := by
      rcases (hmem m).mp hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · obtain ⟨r, hr⟩ := avoid (fun k => if k = i then a (2 ^ n * p) else a (2 ^ (k + 1))) n
        refine ⟨r, n, by omega, fun k hk hkN => ?_, fun _ hz => ?_⟩
        · have hne : k ≠ i := fun e => hmN (e ▸ hkN)
          simpa [hne] using hr k hk
        · have hri := hr i hi
          simp at hri
          exact hri (hz.of_dvd (pow_dvd_pow (2 : ℤ) (by omega)))
      · obtain ⟨r, hr⟩ := avoid (fun k => a (2 ^ (k + 1))) n
        exact ⟨r, i, by omega, fun k hk _ => hr k hk, fun hiN => (hmN hiN).elim⟩
    obtain ⟨r, j, hj, hr, hside⟩ := hpair
    have hlt : (((range p).erase j).image fun i => (a (2 ^ i * p) % (p : ℤ)).toNat).card < (range p).card :=
      card_image_le.trans_lt (by simp [card_erase_of_mem (mem_range.mpr hj)]; omega)
    obtain ⟨t, ht, hnt⟩ := exists_mem_notMem_of_card_lt_card hlt
    let z : ℤ := r + (2 : ℤ) ^ n * y * ((t : ℤ) - r)
    have hzr : z ≡ r [ZMOD (2 : ℤ) ^ n] :=
      Int.modEq_iff_dvd.mpr ⟨-(y * ((t : ℤ) - r)), by dsimp [z]; ring⟩
    have hzt : z ≡ (t : ℤ) [ZMOD p] := by
      have h := (hy'.mul_right ((t : ℤ) - r)).add_left r
      simpa [z, add_sub_cancel] using h
    obtain ⟨d, hd, hzd⟩ := ha z
    rcases (hmem d).mp (hN.subset hd) with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hr k hk hd ((hzr.of_dvd (pow_dvd_pow (2 : ℤ) (by omega))).symm.trans (by exact_mod_cast hzd))
    · have hzd' : z ≡ a (2 ^ i * p) [ZMOD (2 : ℤ) ^ i * p] := by exact_mod_cast hzd
      by_cases hij : i = j
      · subst hij
        exact hside hd ((hzr.of_dvd (pow_dvd_pow (2 : ℤ) hi)).symm.trans (hzd'.of_mul_right _))
      · refine hnt (mem_image.mpr ⟨i, mem_erase.mpr ⟨hij, mem_range.mpr (by omega)⟩, ?_⟩)
        rw [← (hzt.symm.trans (hzd'.of_mul_left _)).eq,
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast mem_range.mp ht)]
        simp
