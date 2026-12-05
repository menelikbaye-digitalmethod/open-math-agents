import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `BealConjecture.beal_conjecture.R3.H1.R1.H1`

We derive full pairwise coprimality, base bounds `2 ≤ c` and `2 ≤ max a b`, exponent ordering,
unique-even parity partition, and the mod-8 local obstructions (`x^2 ≡ 1 (mod 8)` for odd `x`,
hence `x^k ≡ x (mod 8)` for odd `k` and `x^4 ≡ 1 (mod 8)`, while `8 ∣ x^k` for even `x` and `k ≥ 3`).
-/

private lemma exp_ge_three {k : ℕ} (hk : k = 4 ∨ (k.Prime ∧ Odd k)) : 3 ≤ k := by
  rcases hk with rfl | ⟨hp, ho⟩
  · omega
  · have h2 := hp.two_le
    have hodd := Nat.odd_iff.mp ho
    omega

private lemma odd_sq_mod_eight {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  have hodd : x % 2 = 1 := Nat.odd_iff.mp hx
  have hlt : x % 8 < 8 := Nat.mod_lt x (by decide)
  rw [Nat.pow_mod]
  have hcase : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases hcase with h | h | h | h <;> rw [h]

private lemma odd_pow_four_mod_eight {x : ℕ} (hx : Odd x) : x ^ 4 % 8 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Nat.pow_mod, odd_sq_mod_eight hx]

private lemma odd_pow_odd_mod_eight {x k : ℕ} (hx : Odd x) (hk : Odd k) :
    x ^ k % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, odd_sq_mod_eight hx]
  simp [one_pow]

private lemma eight_dvd_even_pow {x k : ℕ} (hx : Even x) (hk : 3 ≤ k) : 8 ∣ x ^ k := by
  obtain ⟨t, rfl⟩ := hx
  have h2 : 2 ∣ t + t := ⟨t, by ring⟩
  have h3 : 2 ^ 3 ∣ (t + t) ^ 3 := pow_dvd_pow_of_dvd h2 3
  exact h3.trans (pow_dvd_pow (t + t) hk)

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1.H1 := by
  intro a b c i j r ha hb _ hab hi hj hr hij heq
  have hi3 : 3 ≤ i := exp_ge_three hi
  have hj3 : 3 ≤ j := exp_ge_three hj
  have hr3 : 3 ≤ r := exp_ge_three hr
  have hcop_ac : a.Coprime c := by
    by_contra hnc
    obtain ⟨p, hp, hpa, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpai : p ∣ a ^ i := dvd_pow hpa (by omega)
    have hpcr : p ∣ c ^ r := dvd_pow hpc (by omega)
    have hpbj : p ∣ b ^ j := (Nat.dvd_add_iff_right hpai).mpr (heq.symm ▸ hpcr)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpa, hp.dvd_of_dvd_pow hpbj⟩) hab
  have hcop_bc : b.Coprime c := by
    by_contra hnc
    obtain ⟨p, hp, hpb, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hpbj : p ∣ b ^ j := dvd_pow hpb (by omega)
    have hpcr : p ∣ c ^ r := dvd_pow hpc (by omega)
    have hpai : p ∣ a ^ i := (Nat.dvd_add_iff_left hpbj).mpr (heq.symm ▸ hpcr)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hp.dvd_of_dvd_pow hpai, hpb⟩) hab
  have hc2 : 2 ≤ c := by
    have ha1 : 1 ≤ a ^ i := Nat.one_le_pow i a ha
    have hb1 : 1 ≤ b ^ j := Nat.one_le_pow j b hb
    by_contra hclt
    have hc1 : c = 1 := by omega
    rw [hc1, one_pow] at heq
    omega
  have hmax2 : 2 ≤ max a b := by
    by_contra hlt
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    rw [ha1, hb1, one_pow, one_pow] at heq
    have hc8 : 8 ≤ c ^ r :=
      (Nat.pow_le_pow_left hc2 3).trans (Nat.pow_le_pow_right (by omega) hr3)
    omega
  have hexp1 : j = 4 → i = 3 := by
    intro hj4
    rcases hi with rfl | ⟨_, _⟩
    · omega
    · omega
  have hexp2 : i = 4 → j.Prime ∧ 5 ≤ j := by
    intro hi4
    rcases hj with rfl | ⟨hjp, hjo⟩
    · omega
    · exact ⟨hjp, by omega⟩
  have hpar : (Even a ∧ Odd b ∧ Odd c) ∨ (Odd a ∧ Even b ∧ Odd c) ∨ (Odd a ∧ Odd b ∧ Even c) := by
    rcases Nat.even_or_odd a with hae | hao <;> rcases Nat.even_or_odd b with hbe | hbo
    · exfalso
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2, Nat.prime_two,
        even_iff_two_dvd.mp hae, even_iff_two_dvd.mp hbe⟩) hab
    · left
      refine ⟨hae, hbo, ?_⟩
      have hcr_odd : Odd (c ^ r) := by
        rw [← heq]
        exact (hae.pow_of_ne_zero (by omega)).add_odd (hbo.pow)
      exact (Nat.odd_pow_iff (by omega)).mp hcr_odd
    · right; left
      refine ⟨hao, hbe, ?_⟩
      have hcr_odd : Odd (c ^ r) := by
        rw [← heq]
        exact (hao.pow).add_even (hbe.pow_of_ne_zero (by omega))
      exact (Nat.odd_pow_iff (by omega)).mp hcr_odd
    · right; right
      refine ⟨hao, hbo, ?_⟩
      have hcr_even : Even (c ^ r) := by
        rw [← heq]
        exact hao.pow.add_odd hbo.pow
      exact (Nat.even_pow.mp hcr_even).1
  have hmodc : Even c → (i = 4 → b % 8 = 7) ∧ (j = 4 → a % 8 = 7) ∧ (Odd i → Odd j → 8 ∣ a + b) := by
    intro hce
    have hao : Odd a := by
      rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨hao, _, _⟩
      · exact absurd hce (Nat.not_even_iff_odd.mpr hco)
      · exact absurd hce (Nat.not_even_iff_odd.mpr hco)
      · exact hao
    have hbo : Odd b := by
      rcases hpar with ⟨_, _, hco⟩ | ⟨_, _, hco⟩ | ⟨_, hbo, _⟩
      · exact absurd hce (Nat.not_even_iff_odd.mpr hco)
      · exact absurd hce (Nat.not_even_iff_odd.mpr hco)
      · exact hbo
    have h8 : (a ^ i + b ^ j) % 8 = 0 := by
      rw [heq]
      exact Nat.dvd_iff_mod_eq_zero.mp (eight_dvd_even_pow hce hr3)
    refine ⟨?_, ?_, ?_⟩
    · intro hi4
      have hjo : Odd j := by
        rcases hj with rfl | ⟨_, hjo⟩
        · omega
        · exact hjo
      rw [Nat.add_mod, hi4, odd_pow_four_mod_eight hao, odd_pow_odd_mod_eight hbo hjo] at h8
      omega
    · intro hj4
      have hi3' : i = 3 := hexp1 hj4
      have hio : Odd i := by rw [hi3']; exact ⟨1, rfl⟩
      rw [Nat.add_mod, hj4, odd_pow_four_mod_eight hbo, odd_pow_odd_mod_eight hao hio] at h8
      omega
    · intro hio hjo
      rw [Nat.add_mod, odd_pow_odd_mod_eight hao hio, odd_pow_odd_mod_eight hbo hjo, ← Nat.add_mod] at h8
      exact Nat.dvd_iff_mod_eq_zero.mpr h8
  have hmodr : r = 4 → (Even a → Odd j → b % 8 = 1) ∧ (Even b → Odd i → a % 8 = 1) := by
    intro hr4
    refine ⟨?_, ?_⟩
    · intro hae hjo
      have hbo : Odd b := by
        rcases hpar with ⟨_, hbo, _⟩ | ⟨hao, _, _⟩ | ⟨hao, _, _⟩
        · exact hbo
        · exact absurd hae (Nat.not_even_iff_odd.mpr hao)
        · exact absurd hae (Nat.not_even_iff_odd.mpr hao)
      have hco : Odd c := by
        rcases hpar with ⟨_, _, hco⟩ | ⟨hao, _, _⟩ | ⟨hao, _, _⟩
        · exact hco
        · exact absurd hae (Nat.not_even_iff_odd.mpr hao)
        · exact absurd hae (Nat.not_even_iff_odd.mpr hao)
      have h8a : a ^ i % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (eight_dvd_even_pow hae hi3)
      have hmod := congrArg (· % 8) heq
      rw [Nat.add_mod, h8a, odd_pow_odd_mod_eight hbo hjo, hr4, odd_pow_four_mod_eight hco] at hmod
      omega
    · intro hbe hio
      have hao : Odd a := by
        rcases hpar with ⟨_, hbo, _⟩ | ⟨hao, _, _⟩ | ⟨_, hbo, _⟩
        · exact absurd hbe (Nat.not_even_iff_odd.mpr hbo)
        · exact hao
        · exact absurd hbe (Nat.not_even_iff_odd.mpr hbo)
      have hco : Odd c := by
        rcases hpar with ⟨_, hbo, _⟩ | ⟨_, _, hco⟩ | ⟨_, hbo, _⟩
        · exact absurd hbe (Nat.not_even_iff_odd.mpr hbo)
        · exact hco
        · exact absurd hbe (Nat.not_even_iff_odd.mpr hbo)
      have h8b : b ^ j % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (eight_dvd_even_pow hbe hj3)
      have hmod := congrArg (· % 8) heq
      rw [Nat.add_mod, h8b, odd_pow_odd_mod_eight hao hio, hr4, odd_pow_four_mod_eight hco] at hmod
      omega
  exact ⟨⟨hcop_ac, hcop_bc⟩, ⟨hc2, hmax2⟩, ⟨hexp1, hexp2⟩, hpar, hmodc, hmodr⟩
