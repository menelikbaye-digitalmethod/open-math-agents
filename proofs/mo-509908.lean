import OMAStatements.S_mo_509908

-- Problem: Anti-twin primes
-- Upstream: formal-conjectures statements/mo-509908.lean:0 (declaration OMA.S_mo_509908.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)

namespace AntiTwin

private def avoidanceResidue (s : ℕ) : ℕ :=
  if s = 2 then 1 else primorial (s - 1)

private theorem avoidanceResidue_not_dvd {s : ℕ} (hs : s.Prime) :
    ¬ s ∣ avoidanceResidue s := by
  by_cases h : s = 2
  · subst s
    decide
  · rw [avoidanceResidue, if_neg h, hs.dvd_primorial_iff]
    have := hs.two_le
    omega

private theorem primorial_eq_of_no_prime_between {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ p, p.Prime → m < p → n < p) : primorial m = primorial n := by
  have he : Nat.primesLE m = Nat.primesLE n := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor
    · exact fun ⟨hp, hpp⟩ => ⟨hp.trans hmn, hpp⟩
    · exact fun ⟨hp, hpp⟩ => ⟨le_of_not_gt (fun hmp => (h p hpp hmp).not_ge hp), hpp⟩
  simp only [primorial_eq_prod_primesLE, he]

private theorem primorial_prime_step {k : ℕ} (hk : k.Prime) :
    primorial k = k * primorial (k - 1) := by
  have hkMem : k ∈ Nat.primesLE k := Nat.mem_primesLE.mpr ⟨le_rfl, hk⟩
  have he : (Nat.primesLE k).erase k = Nat.primesLE (k - 1) := by
    ext s
    simp only [Finset.mem_erase, Nat.mem_primesLE]
    have := hk.two_le
    constructor
    · rintro ⟨hne, hle, hs⟩
      exact ⟨by omega, hs⟩
    · rintro ⟨hle, hs⟩
      exact ⟨by omega, by omega, hs⟩
  simp only [primorial_eq_prod_primesLE]
  rw [← Finset.mul_prod_erase _ (fun s => s) hkMem, he]

-- The prime after r blocks its shift. The shift at 2 also works modulo 7,
-- since 2 and 30 agree modulo 7. Thus no shift has to use the modulus 3.
private theorem exists_blocking_prime {k r : ℕ} (hk : k.Prime) (hk7 : 7 ≤ k)
    (hr : r.Prime) (hrk : r < k) :
    ∃ s ∈ (Nat.primesLE k).erase 3, avoidanceResidue s ≡ primorial r [MOD s] := by
  by_cases h : r = 2
  · subst r
    exact ⟨7, Finset.mem_erase.mpr ⟨by decide, Nat.mem_primesLE.mpr ⟨hk7, by decide⟩⟩,
      by decide⟩
  · let ex : ∃ s, r < s ∧ s.Prime := ⟨k, hrk, hk⟩
    let s := Nat.find ex
    obtain ⟨hrs, hs⟩ : r < s ∧ s.Prime := Nat.find_spec ex
    have hsk : s ≤ k := Nat.find_min' ex ⟨hrk, hk⟩
    have hr2 := hr.two_le
    have hprim : primorial r = primorial (s - 1) :=
      primorial_eq_of_no_prime_between (by omega) (fun p hp hrp => by
        have hsp : s ≤ p := Nat.find_min' ex ⟨hrp, hp⟩
        omega)
    refine ⟨s, Finset.mem_erase.mpr ⟨by omega, Nat.mem_primesLE.mpr ⟨hsk, hs⟩⟩, ?_⟩
    rw [avoidanceResidue, if_neg (show s ≠ 2 by omega), hprim]

-- Modulo 3 is free, so a reduced residue can be chosen high enough to
-- exclude the cases in which the prime summand equals the blocking prime.
private theorem exists_large_avoidance_residue {k : ℕ} (hk : k.Prime) (hk7 : 7 ≤ k) :
    ∃ a, a.Coprime (primorial k) ∧ k + primorial (k - 1) < a ∧ a < primorial k ∧
      ∀ s ∈ (Nat.primesLE k).erase 3, a ≡ avoidanceResidue s [MOD s] := by
  let t := (Nat.primesLE k).erase 3
  let M := ∏ s ∈ t, s
  have htPrime (s : ℕ) (hs : s ∈ t) : s.Prime :=
    (Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hs)).2
  have htNonzero (s : ℕ) (hs : s ∈ t) : s ≠ 0 := (htPrime s hs).ne_zero
  have htPair : (↑t : Set ℕ).Pairwise (fun s u => s.Coprime u) := by
    intro s hs u hu hne
    apply (htPrime s hs).coprime_iff_not_dvd.mpr
    intro h
    exact hne (((htPrime u hu).dvd_iff_eq (htPrime s hs).ne_one).mp h).symm
  let a := Nat.chineseRemainderOfFinset avoidanceResidue id t htNonzero htPair
  have ha : (a : ℕ) < M :=
    Nat.chineseRemainderOfFinset_lt_prod avoidanceResidue id htNonzero htPair
  have h3M : ¬ 3 ∣ M := by
    intro h
    obtain ⟨s, hs, hds⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp h
    exact (Finset.mem_erase.mp hs).1 (((htPrime s hs).dvd_iff_eq (by decide)).mp hds)
  let b := if 3 ∣ (a : ℕ) + M then (a : ℕ) + M + M else (a : ℕ) + M
  have hb3 : ¬ 3 ∣ b := by
    dsimp [b]
    split_ifs with h
    · intro h'
      exact h3M ((Nat.dvd_add_iff_right h).mpr h')
    · exact h
  have hba : b ≡ (a : ℕ) [MOD M] := by
    dsimp [b]
    split_ifs
    · exact Nat.add_modEq_right.trans Nat.add_modEq_right
    · exact Nat.add_modEq_right
  have hbCong (s : ℕ) (hs : s ∈ t) : b ≡ avoidanceResidue s [MOD s] :=
    (hba.of_dvd (Finset.dvd_prod_of_mem (fun s => s) hs)).trans (a.property s hs)
  have hbCoprime : b.Coprime (primorial k) := by
    by_contra h
    obtain ⟨s, hs, hsb, hsk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    by_cases he : s = 3
    · exact hb3 (he ▸ hsb)
    · have hst : s ∈ t := Finset.mem_erase.mpr
        ⟨he, Nat.mem_primesLE.mpr ⟨hs.dvd_primorial_iff.mp hsk, hs⟩⟩
      exact avoidanceResidue_not_dvd hs
        (Nat.modEq_zero_iff_dvd.mp ((hbCong s hst).symm.trans hsb.modEq_zero_nat))
  have hprod : 3 * M = primorial k := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.mul_prod_erase _ (fun s => s) (Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_three⟩)
  have hM : k + primorial (k - 1) < M := by
    have hkB : k ≤ primorial (k - 1) := by
      have := lt_primorial_self (n := k - 1) (by omega)
      omega
    have h7B := Nat.mul_le_mul_right (primorial (k - 1)) hk7
    have hpos := primorial_pos (k - 1)
    rw [primorial_prime_step hk] at hprod
    omega
  refine ⟨b, hbCoprime, ?_, ?_, hbCong⟩ <;> dsimp [b] <;> split_ifs <;> omega

theorem exists_antiTwin_above_prime {k : ℕ} (hk : k.Prime) (hk7 : 7 ≤ k) :
    ∃ q > k, q.Prime ∧ ¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ q = p + primorial r := by
  obtain ⟨a, hac, hab, ham, haCong⟩ := exists_large_avoidance_residue hk hk7
  obtain ⟨q₀, _, hq₀, hq₀a⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (primorial_ne_zero k) hac
  let ex : ∃ q, q.Prime ∧ q ≡ a [MOD primorial k] := ⟨q₀, hq₀, hq₀a⟩
  let q := Nat.find ex
  obtain ⟨hq, hqa⟩ : q.Prime ∧ q ≡ a [MOD primorial k] := Nat.find_spec ex
  have haq : a ≤ q := by
    rw [← Nat.mod_eq_of_modEq hqa ham]
    exact Nat.mod_le _ _
  refine ⟨q, by omega, hq, ?_⟩
  rintro ⟨p, r, hp, hr, heq⟩
  by_cases hkr : k ≤ r
  · have hqp : q ≡ p [MOD primorial k] := by
      rw [heq, Nat.add_modEq_left_iff]
      exact primorial_dvd_primorial hkr
    have hqle : q ≤ p := Nat.find_min' ex ⟨hp, hqp.symm.trans hqa⟩
    have := primorial_pos r
    omega
  · obtain ⟨s, hst, hsr⟩ := exists_blocking_prime hk hk7 hr (lt_of_not_ge hkr)
    obtain ⟨hsk, hs⟩ := Nat.mem_primesLE.mp (Finset.mem_of_mem_erase hst)
    have hqs := ((hqa.of_dvd (hs.dvd_primorial_iff.mpr hsk)).trans (haCong s hst)).trans hsr
    have hsp : s ∣ p := by
      rwa [heq, Nat.add_modEq_right_iff] at hqs
    have hps := (hp.dvd_iff_eq hs.ne_one).mp hsp
    have hPr : primorial r ≤ primorial (k - 1) := primorial_mono (by omega)
    omega

end AntiTwin

theorem OMA.solution : type_of% @OMA.S_mo_509908.main := by
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨k, hnk, hk⟩ := Nat.exists_infinite_primes (n + 7)
  obtain ⟨q, hkq, hqp, hqr⟩ := AntiTwin.exists_antiTwin_above_prime hk (by omega)
  exact ⟨q, ⟨hqp, hqr⟩, by omega⟩
