import OMAStatements.S_oeis_a268867

-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a268867_R1

/-- A lower-bound sieve at the left endpoint of a dyadic interval. -/
def H1 : Prop := ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, ∃ m ≥ M,
  let X := 2 ^ m
  let sifted := (Finset.Ico X (2 * X)).filter fun k =>
    X < (k ^ 2 + 1).minFac ∧ X < ((k + 2) ^ 2 + 1).minFac
  X / (C * (m + 1) ^ 2) < sifted.card

/-- Divisors in the remaining balanced-factor range contribute o(X / (log X)^2).
The sum counts a surviving index once for each prime divisor in the range. -/
def H2 : Prop := ∀ C : ℕ, 0 < C → ∃ M : ℕ, ∀ m ≥ M,
  let X := 2 ^ m
  let sifted := (Finset.Ico X (2 * X)).filter fun k =>
    X < (k ^ 2 + 1).minFac ∧ X < ((k + 2) ^ 2 + 1).minFac
  let primes := (Finset.Ioc X (2 * X + 2)).filter Nat.Prime
  (∑ p ∈ primes, (sifted.filter fun k => p ∣ (k ^ 2 + 1) * ((k + 2) ^ 2 + 1)).card)
    ≤ X / (C * (m + 1) ^ 2)

lemma small_divisor {a : ℕ} (ha : 0 < a) (h : ¬ (a ^ 2 + 1).Prime) :
    (a ^ 2 + 1).minFac.Prime ∧ (a ^ 2 + 1).minFac ≤ a := by
  have hsq := Nat.minFac_sq_le_self (show 0 < a ^ 2 + 1 by positivity) h
  refine ⟨Nat.minFac_prime (by nlinarith), ?_⟩
  by_contra! hlarge
  have hb : a + 1 ≤ (a ^ 2 + 1).minFac := hlarge
  have := Nat.pow_le_pow_left hb 2
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268867.main := by
  rintro ⟨C, hC, hlo⟩ hhi
  obtain ⟨M, hM⟩ := hhi C hC
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨m, hm, hmass⟩ := hlo (max b M)
  let X := 2 ^ m
  let sifted := (Finset.Ico X (2 * X)).filter fun k =>
    X < (k ^ 2 + 1).minFac ∧ X < ((k + 2) ^ 2 + 1).minFac
  let primes := (Finset.Ioc X (2 * X + 2)).filter Nat.Prime
  let hits := fun p : ℕ => sifted.filter fun k => p ∣ (k ^ 2 + 1) * ((k + 2) ^ 2 + 1)
  have hsmall : (primes.biUnion hits).card < sifted.card :=
    (Finset.card_biUnion_le.trans (hM m ((le_max_right b M).trans hm))).trans_lt hmass
  obtain ⟨k, hk, hclean⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  obtain ⟨hI, hleft, hright⟩ := Finset.mem_filter.mp hk
  obtain ⟨hklo, hkhi⟩ := Finset.mem_Ico.mp hI
  have hbk : b < k := ((le_max_left b M).trans hm).trans_lt (m.lt_two_pow_self.trans_le hklo)
  have avoid (p : ℕ) (hp : p.Prime) (hlo : X < p) (hhi : p ≤ 2 * X + 2)
      (hd : p ∣ (k ^ 2 + 1) * ((k + 2) ^ 2 + 1)) : False :=
    hclean (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo,hhi⟩, hp⟩,
      Finset.mem_filter.mpr ⟨hk, hd⟩⟩)
  refine ⟨k, ⟨?_, ?_⟩, hbk⟩
  · by_contra hn
    obtain ⟨hp, hb⟩ := small_divisor (show 0 < k by omega) hn
    exact avoid _ hp hleft (by omega) (dvd_mul_of_dvd_left (Nat.minFac_dvd _) _)
  · by_contra hn
    obtain ⟨hp, hb⟩ := small_divisor (show 0 < k + 2 by omega) hn
    exact avoid _ hp hright (by omega) (dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)

end OMA.R_oeis_a268867_R1
