import OMAStatements.S_oeis_a339883

namespace OMA.R_oeis_a339883_R2

open OMA.S_oeis_a339883

private theorem totient_at {x : ℕ} (h : IsStart x) {i : ℕ} (hi : i < 4) :
    Nat.totient (x + 6 * i) = Nat.totient x := by
  interval_cases i
  · simp
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem two_dvd_totient_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : ¬ 2 ∣ p) :
    2 ∣ Nat.totient p := by
  apply even_iff_two_dvd.mp
  apply Nat.totient_even
  have h := hp.two_le
  by_contra! hle
  have : p = 2 := by omega
  exact hodd (this ▸ dvd_rfl)

private theorem mod_pow_of_three_mod_four {p : ℕ} (hp : p % 4 = 3) (k : ℕ) :
    p ^ k % 8 = 1 ∨ p ^ k % 8 = 3 ∨ p ^ k % 8 = 7 := by
  have hr : p % 8 = 3 ∨ p % 8 = 7 := by omega
  have hf : p ^ k % 8 = 1 ∨ p ^ k % 8 = p % 8 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h
      · right
        rw [h, one_mul, Nat.mod_mod]
      · left
        rcases hr with hres | hres <;> rw [h, hres]
  rcases hf with h | h
  · exact Or.inl h
  · exact Or.inr (by simpa only [h] using hr)

/-- Every integer congruent to five modulo eight has totient divisible by four. -/
theorem four_dvd_totient_of_five_mod_eight {n : ℕ} (hn : n % 8 = 5) :
    4 ∣ Nat.totient n := by
  have hn1 : n ≠ 1 := by omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  have hnodd : ¬ 2 ∣ n := by omega
  have hpo : ¬ 2 ∣ p := fun h => hnodd (h.trans hpn)
  by_cases hmod : p % 4 = 1
  · apply dvd_trans _ (Nat.totient_dvd_of_dvd hpn)
    rw [Nat.totient_prime hp]
    have := hp.two_le
    omega
  by_cases hother : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ≠ p
  · obtain ⟨q, hq, hqn, hqp⟩ := hother
    have hqo : ¬ 2 ∣ q := fun h => hnodd (h.trans hqn)
    have hcop := (Nat.coprime_primes hp hq).mpr hqp.symm
    have hprod := Nat.totient_dvd_of_dvd (hcop.mul_dvd_of_dvd_of_dvd hpn hqn)
    apply dvd_trans _ hprod
    rw [Nat.totient_mul hcop]
    exact Nat.mul_dvd_mul (two_dvd_totient_of_odd_prime hp hpo) (two_dvd_totient_of_odd_prime hq hqo)
  · have hrep : n.primeFactorsList = List.replicate n.primeFactorsList.length p := by
      apply List.eq_replicate_length.mpr
      intro q hq
      by_contra hne
      exact hother ⟨q, Nat.prime_of_mem_primeFactorsList hq, Nat.dvd_of_mem_primeFactorsList hq, hne⟩
    have he : n = p ^ n.primeFactorsList.length := by
      calc
        n = n.primeFactorsList.prod := (Nat.prod_primeFactorsList hn0).symm
        _ = _ := by rw [hrep, List.prod_replicate, List.length_replicate]
    have hp3 : p % 4 = 3 := by omega
    have hres := mod_pow_of_three_mod_four hp3 n.primeFactorsList.length
    rw [← he] at hres
    omega

private theorem eight_dvd_totient_of_eight_dvd {n : ℕ} (hn : 0 < n) (h8 : 8 ∣ n)
    (hnot8 : n ≠ 8) : 8 ∣ Nat.totient n := by
  obtain ⟨q, rfl⟩ := h8
  by_cases hq : Even q
  · obtain ⟨r, hr⟩ := hq
    have hd : 16 ∣ 8 * q := ⟨r, by omega⟩
    exact (show 8 ∣ Nat.totient 16 by decide +kernel).trans (Nat.totient_dvd_of_dvd hd)
  · have hlarge : 2 < q := by
      have he : q % 2 = 1 := by
        rw [even_iff_two_dvd] at hq
        omega
      omega
    have hcop : Nat.Coprime 8 q := by
      change Nat.Coprime (2 ^ 3) q
      apply Nat.Coprime.pow_left
      exact Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp hq)
    obtain ⟨r, hr⟩ := Nat.totient_even hlarge
    rw [Nat.totient_mul hcop, show Nat.totient 8 = 4 by decide +kernel]
    exact ⟨r, by omega⟩

theorem eight_dvd_common_totient_of_even {x : ℕ} (h : IsStart x) (he : Even x) :
    8 ∣ Nat.totient x := by
  have hex : ∃ i : ℕ, i < 4 ∧ 8 ∣ x + 6 * i := by
    have h2 := even_iff_two_dvd.mp he
    have hmod : x % 8 = 0 ∨ x % 8 = 2 ∨ x % 8 = 4 ∨ x % 8 = 6 := by omega
    rcases hmod with hx | hx | hx | hx
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩
    · exact ⟨3, by decide, by omega⟩
  obtain ⟨i, hi, hd⟩ := hex
  have hx := h.1
  have hnot : x + 6 * i ≠ 8 := by
    intro heq
    have hbad : (¬ IsStart 2) ∧ (¬ IsStart 8) := by unfold IsStart; decide +kernel
    have hx2 : x = 2 ∨ x = 8 := by omega
    rcases hx2 with rfl | rfl
    · exact hbad.1 h
    · exact hbad.2 h
  have hb := eight_dvd_totient_of_eight_dvd (by omega : 0 < x + 6 * i) hd hnot
  rwa [totient_at h hi] at hb

theorem three_dvd_common_totient_of_three_dvd {x : ℕ} (h : IsStart x) (hx : 3 ∣ x) :
    3 ∣ Nat.totient x := by
  have hmod : x % 9 = 0 ∨ x % 9 = 3 ∨ x % 9 = 6 := by omega
  have hex : ∃ i : ℕ, i < 4 ∧ 9 ∣ x + 6 * i := by
    rcases hmod with hm | hm | hm
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩
  obtain ⟨i, hi, hd⟩ := hex
  have hb := (show 3 ∣ Nat.totient 9 by decide +kernel).trans (Nat.totient_dvd_of_dvd hd)
  rwa [totient_at h hi] at hb

theorem four_dvd_common_totient {x : ℕ} (h : IsStart x) : 4 ∣ Nat.totient x := by
  by_cases he : Even x
  · exact (by decide : 4 ∣ 8).trans (eight_dvd_common_totient_of_even h he)
  · have hodd := Nat.not_even_iff_odd.mp he
    have hmod : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    have hex : ∃ i : ℕ, i < 4 ∧ (x + 6 * i) % 8 = 5 := by
      rcases hmod with hx | hx | hx | hx
      · exact ⟨2, by decide, by omega⟩
      · exact ⟨3, by decide, by omega⟩
      · exact ⟨0, by decide, by omega⟩
      · exact ⟨1, by decide, by omega⟩
    obtain ⟨i, hi, hd⟩ := hex
    have hb := four_dvd_totient_of_five_mod_eight hd
    rwa [totient_at h hi] at hb

/-- A fifth term cannot have the same totient. -/
def H1 : Prop := ∀ x : ℕ, IsStart x → Nat.totient (x + 24) ≠ Nat.totient x

/-- The factor of three for starts coprime to three. -/
def H2 : Prop := ∀ x : ℕ, IsStart x → ¬ 3 ∣ x → 3 ∣ Nat.totient x

/-- The final factor of two for odd starts, after division by the known factor of four. -/
def H3 : Prop := ∀ x : ℕ, IsStart x → Odd x → Even (Nat.totient x / 4)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a339883.main := by
  intro h1 h2 h3
  refine ⟨h1, fun x hx => ?_⟩
  apply (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd
  · by_cases he : Even x
    · exact eight_dvd_common_totient_of_even hx he
    · have hfour := four_dvd_common_totient hx
      have htwo := even_iff_two_dvd.mp (h3 x hx (Nat.not_even_iff_odd.mp he))
      omega
  · by_cases hthree : 3 ∣ x
    · exact three_dvd_common_totient_of_three_dvd hx hthree
    · exact h2 x hx hthree

end OMA.R_oeis_a339883_R2
