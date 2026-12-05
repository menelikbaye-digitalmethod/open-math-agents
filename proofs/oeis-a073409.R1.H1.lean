import OMAReductions.R_oeis_a073409_R1

-- Step oeis-a073409.R1.H1: hypothesis H1 of reduction oeis-a073409.R1
-- Credit: @MatEE404

theorem OMA.solution : OMA.R_oeis_a073409_R1.H1 := by
  intro n hn
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen n
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ,
      S = (Finset.range (2 * n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * n) := ⟨_, rfl⟩
  rw [← hSdef] at hz
  obtain ⟨B, hBdef⟩ : ∃ B : ℚ, B = bernoulli (2 * n) := ⟨_, rfl⟩
  rw [← hBdef] at hz
  show OMA.S_oeis_a073409.a n ∈ _
  unfold OMA.S_oeis_a073409.a
  rw [← hBdef]
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => by
    rw [hSdef] at hp; exact (Finset.mem_filter.mp hp).2.1
  obtain ⟨P, hPdef⟩ : ∃ P : ℕ, P = ∏ p ∈ S, p := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ → ℕ, Q = fun p => ∏ q ∈ S.erase p, q := ⟨_, rfl⟩
  have hPQ : ∀ p ∈ S, Q p * p = P := by
    intro p hp
    rw [hQdef, hPdef]
    exact Finset.prod_erase_mul S id hp
  have hQnd : ∀ p ∈ S, ¬ p ∣ Q p := by
    intro p hp hd
    rw [hQdef] at hd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff (hSprime p hp).prime _).mp hd
    have hq' := Finset.mem_erase.mp hq
    exact hq'.1 ((Nat.prime_dvd_prime_iff_eq (hSprime p hp) (hSprime q hq'.2)).mp hpq).symm
  have hQd : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → p ∣ Q q := by
    intro p hp q _ hne
    rw [hQdef]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm, hp⟩)
  -- the integer form of von Staudt-Clausen
  have hE : (B.den : ℤ) * P * z = P * B.num + B.den * ∑ p ∈ S, (Q p : ℤ) := by
    have h1 : (B.num : ℚ) = B * B.den := (Rat.mul_den_eq_num B).symm
    have h2 : ∀ p ∈ S, (P : ℚ) * (1 / p) = Q p := by
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hSprime p hp).ne_zero
      rw [← hPQ p hp]
      push_cast
      field_simp
    have h3 : (P : ℚ) * ∑ p ∈ S, (1 : ℚ) / p = ∑ p ∈ S, (Q p : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl h2
    have h4 : (((B.den : ℤ) * P * z : ℤ) : ℚ) =
        ((P * B.num + B.den * ∑ p ∈ S, (Q p : ℤ) : ℤ) : ℚ) := by
      push_cast
      linear_combination ((B.den : ℚ) * P) * hz - (P : ℚ) * h1 + (B.den : ℚ) * h3
    exact_mod_cast h4
  -- the denominator divides the product of the primes
  have hA : B.den ∣ P := by
    have h : (B.den : ℤ) ∣ (P : ℤ) * B.num :=
      ⟨P * z - ∑ p ∈ S, (Q p : ℤ), by linear_combination -hE⟩
    have h' : B.den ∣ P * B.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h
      simpa [Int.natAbs_mul] using this
    exact Nat.Coprime.dvd_of_dvd_mul_right (Rat.reduced B).symm h'
  obtain ⟨m, hm⟩ := hA
  have hm' : (P : ℤ) = B.den * m := by exact_mod_cast hm
  have hd0 : (B.den : ℤ) ≠ 0 := by exact_mod_cast B.den_nz
  have hE' : (B.den : ℤ) * m * z = m * B.num + ∑ p ∈ S, (Q p : ℤ) := by
    have : (B.den : ℤ) * ((B.den : ℤ) * m * z) =
        (B.den : ℤ) * (m * B.num + ∑ p ∈ S, (Q p : ℤ)) := by
      linear_combination hE - ((B.den : ℤ) * z - B.num) * hm'
    exact mul_left_cancel₀ hd0 this
  have hsplit : ∀ p ∈ S, ∑ q ∈ S, (Q q : ℤ) = Q p + ∑ q ∈ S.erase p, (Q q : ℤ) :=
    fun p hp => (Finset.add_sum_erase S _ hp).symm
  have hrest : ∀ p ∈ S, (p : ℤ) ∣ ∑ q ∈ S.erase p, (Q q : ℤ) := by
    intro p hp
    refine Finset.dvd_sum (fun q hq => ?_)
    have := Finset.mem_erase.mp hq
    exact_mod_cast hQd p hp q this.2 this.1
  -- every von Staudt prime divides the denominator
  have hB : ∀ p ∈ S, p ∣ B.den := by
    intro p hp
    by_contra hnd
    have hpP : p ∣ P := by rw [← hPQ p hp]; exact dvd_mul_left _ _
    have hpm : p ∣ m := by
      rw [hm] at hpP
      exact ((hSprime p hp).dvd_mul.mp hpP).resolve_left hnd
    have hpm' : (p : ℤ) ∣ m := by exact_mod_cast hpm
    have h2 : (p : ℤ) ∣ (Q p : ℤ) := by
      have : (Q p : ℤ) = B.den * m * z - m * B.num - ∑ q ∈ S.erase p, (Q q : ℤ) := by
        linear_combination -hE' - hsplit p hp
      rw [this]
      exact dvd_sub (dvd_sub (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpm' _) _)
        (Dvd.dvd.mul_right hpm' _)) (hrest p hp)
    exact hQnd p hp (by exact_mod_cast h2)
  have h2S : 2 ∈ S := by
    rw [hSdef]
    refine Finset.mem_filter.mpr ⟨by simp only [Finset.mem_range]; omega, Nat.prime_two, ?_⟩
    norm_num
  have h2mem : 2 ∈ B.den.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hB 2 h2S, B.den_nz⟩
  obtain ⟨r, hr, hreq⟩ := Finset.exists_mem_eq_sup _ ⟨2, h2mem⟩ id
  rw [hreq]
  obtain ⟨hrp, hrd, -⟩ := Nat.mem_primeFactors.mp hr
  have hrS : r ∈ S := by
    have hrP : r ∣ P := hrd.trans ⟨m, hm⟩
    rw [hPdef] at hrP
    obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp hrP
    rwa [(Nat.prime_dvd_prime_iff_eq hrp (hSprime q hq)).mp hrq]
  have hrS' := hrS
  rw [hSdef] at hrS'
  obtain ⟨hrlt, -, -⟩ := Finset.mem_filter.mp hrS'
  rw [Finset.mem_range] at hrlt
  refine ⟨hrp, by simp only [id]; omega, ?_⟩
  simp only [id]
  obtain ⟨D, hD⟩ := hrd
  have hr0 : 0 < r := hrp.pos
  have hQr : Q r = D * m := by
    have h := hPQ r hrS
    rw [hm, hD] at h
    have : Q r * r = (D * m) * r := by rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_right hr0 this
  have hrm : ¬ r ∣ m := by
    intro h
    exact hQnd r hrS (hQr ▸ dvd_mul_of_dvd_right h D)
  have hD' : (B.den : ℤ) = r * D := by exact_mod_cast hD
  have hQr' : (Q r : ℤ) = D * m := by exact_mod_cast hQr
  have hdiv : (r : ℤ) ∣ m * (B.num + D) := by
    have : (m : ℤ) * (B.num + D) = r * (D * m * z) - ∑ q ∈ S.erase r, (Q q : ℤ) := by
      linear_combination -hE' - hsplit r hrS + ((m : ℤ) * z) * hD' - hQr'
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) (hrest r hrS)
  have hrpi : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hrp
  have hrm' : ¬ (r : ℤ) ∣ m := fun h => hrm (by exact_mod_cast h)
  obtain ⟨t, ht⟩ := (hrpi.dvd_or_dvd hdiv).resolve_left hrm'
  rw [Int.modEq_iff_dvd]
  exact ⟨-t, by linear_combination -(r : ℤ) * ht - hD'⟩
