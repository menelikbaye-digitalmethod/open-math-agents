import OMAReductions.R_Erdos1057_erdos_1057_R1

/-!
# Reduction of `Erdos1057.erdos_1057.R1.H2`

Splits the pure-`ℕ` dyadic Carmichael power-lower-bound hypothesis
`∀ K ≥ 1, ∃ M, ∀ m ≥ M, 2 ^ (m * (K - 1)) ≤ ((Iic (2 ^ m)).filter IsCarmichael).card ^ K`
by discharging `K = 1` directly using the smallest Carmichael number `561 = 3 * 11 * 17`
(for `m ≥ 10`, `561 ≤ 2 ^ m`, so the filtered cardinality is at least `1`), and splitting
`2 ≤ K` into:
1. `H1`: the `K = 2` case (`2 ^ m ≤ card ^ 2` for sufficiently large `m`);
2. `H2`: the `3 ≤ K` cases (`2 ^ (m * (K - 1)) ≤ card ^ K` for sufficiently large `m`).
-/

namespace OMA.R_Erdos1057_erdos_1057_R1_H2_R1

open scoped Classical

private lemma prime_dvd_pow_sub_one {p n b : ℕ} (hp : p.Prime) (hdvd : p ∣ n)
    (hpow : p - 1 ∣ n - 1) (hb1 : 1 ≤ b) (hb : Nat.Coprime n b) :
    p ∣ b ^ (n - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hpow
  have hb0 : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hpb
    have hg := Nat.dvd_gcd hdvd hpb
    rw [hb.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have h1 : 1 ≤ b ^ (n - 1) := Nat.one_le_pow (n - 1) b hb1
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, hk, pow_mul,
    ZMod.pow_card_sub_one_eq_one hb0, one_pow, Nat.cast_one, sub_self]

private lemma isCarmichael_561 : IsCarmichael 561 := by
  intro b hb1 hb
  refine ⟨?_, fun hp => by have := hp.eq_one_or_self_of_dvd 3 (by norm_num); omega, by norm_num⟩
  unfold Nat.ProbablePrime
  have h3 := prime_dvd_pow_sub_one (by norm_num) (by norm_num : 3 ∣ 561) (by norm_num) hb1 hb
  have h11 := prime_dvd_pow_sub_one (by norm_num) (by norm_num : 11 ∣ 561) (by norm_num) hb1 hb
  have h17 := prime_dvd_pow_sub_one (by norm_num) (by norm_num : 17 ∣ 561) (by norm_num) hb1 hb
  have h187 := (by norm_num : Nat.Coprime 11 17).mul_dvd_of_dvd_of_dvd h11 h17
  exact (by norm_num : Nat.Coprime 3 (11 * 17)).mul_dvd_of_dvd_of_dvd h3 h187

/-- Dyadic quadratic lower bound (`K = 2`): eventually `2 ^ m ≤ C(2 ^ m) ^ 2`. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ m ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ 2

/-- Higher dyadic power lower bounds (`K ≥ 3`): for every `K ≥ 3`, eventually
`2 ^ (m * (K - 1)) ≤ C(2 ^ m) ^ K`. -/
def H2 : Prop :=
  ∀ K : ℕ, 3 ≤ K → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    2 ^ (m * (K - 1)) ≤ (((Finset.Iic (2 ^ m)).filter IsCarmichael).card) ^ K

theorem main : H1 → H2 → OMA.R_Erdos1057_erdos_1057_R1.H2 := by
  intro h1 h2 K hK
  rcases (show K = 1 ∨ K = 2 ∨ 3 ≤ K by omega) with rfl | rfl | hK3
  · refine ⟨10, fun m hm => ?_⟩
    have h561 : 561 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
    have hmem : 561 ∈ (Finset.Iic (2 ^ m)).filter IsCarmichael :=
      Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr h561, isCarmichael_561⟩
    have hpos : 1 ≤ ((Finset.Iic (2 ^ m)).filter IsCarmichael).card :=
      Finset.card_pos.mpr ⟨561, hmem⟩
    simpa using hpos
  · rcases h1 with ⟨M, hM⟩
    exact ⟨M, fun m hm => by simpa using hM m hm⟩
  · exact h2 K hK3

end OMA.R_Erdos1057_erdos_1057_R1_H2_R1
