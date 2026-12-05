import OMAStatements.S_oeis_a256438

-- Reduction oeis-a256438.R1 of A256438: Numbers m such that sigma(sigma(m-1)) = 2*(m-1).
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- sigma(sigma(n)) = 2n means n is superperfect. The even case is proved here (the Suryanarayana-Kanold
-- characterization: n = 2^k with 2^(k+1) - 1 prime), so what remains is exactly the nonexistence of odd
-- superperfect numbers, split into the square case (open) and the non-square case (Kanold 1969: an odd
-- superperfect number must be a perfect square).

open ArithmeticFunction

namespace OMA.R_oeis_a256438_R1
/-- No odd perfect square is superperfect. -/
def H1 : Prop := ∀ n : ℕ, Odd n → IsSquare n → sigma 1 (sigma 1 n) ≠ 2 * n

/-- No odd non-square is superperfect (Kanold: an odd superperfect number is a square). -/
def H2 : Prop := ∀ n : ℕ, Odd n → ¬ IsSquare n → sigma 1 (sigma 1 n) ≠ 2 * n

lemma sigma_ge_add (x d : ℕ) (hx : x ≠ 0) (hd : d ∣ x) (hne : d ≠ x) :
    x + d ≤ sigma 1 x := by
  rw [sigma_one_apply]
  have hsub : ({x, d} : Finset ℕ) ⊆ x.divisors := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Nat.mem_divisors_self _ hx
    · exact Nat.mem_divisors.mpr ⟨hd, hx⟩
  calc x + d = ∑ y ∈ ({x, d} : Finset ℕ), y := by
        rw [Finset.sum_pair (Ne.symm hne)]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

lemma sigma_two_pow (k : ℕ) : sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
  simp

lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at this
  rw [this, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

lemma prime_of_sigma {x : ℕ} (_hx : 2 ≤ x) (h : sigma 1 x = x + 1) : x.Prime := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.sum_properDivisors_eq_one_iff_prime.mp (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256438.main := by
  intro h1 h2 m hm
  constructor
  · intro hss
    set n := m - 1 with hn
    have hn0 : n ≠ 0 := by omega
    obtain ⟨k, u, hu, hnu⟩ := Nat.exists_eq_two_pow_mul_odd hn0
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [pow_zero, one_mul] at hnu
      have hodd : Odd n := hnu ▸ hu
      by_cases hsq : IsSquare n
      · exact absurd hss (h1 n hodd hsq)
      · exact absurd hss (h2 n hodd hsq)
    have hcop : Nat.Coprime (2 ^ k) u := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hu)
    have hsig : sigma 1 n = (2 ^ (k + 1) - 1) * sigma 1 u := by
      rw [hnu, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_two_pow]
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hsu : u ≤ sigma 1 u := by
      have := sigma_ge_add u 1 hu0 (one_dvd u)
      by_cases hu1 : u = 1
      · subst hu1; simp
      · have := this (Ne.symm hu1); omega
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    set M := 2 ^ (k + 1) - 1 with hM
    have hM3 : 3 ≤ M := by omega
    have hs0 : sigma 1 u ≠ 0 := by omega
    -- sigma(M * s) ≥ M * s + s
    have hbig : M * sigma 1 u + sigma 1 u ≤ sigma 1 (sigma 1 n) := by
      rw [hsig]
      apply sigma_ge_add _ _ (by positivity) (dvd_mul_left _ _)
      intro heq
      have : 1 * sigma 1 u = M * sigma 1 u := by rw [one_mul]; exact heq
      have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs0) this
      omega
    have hu1 : u = 1 := by
      by_contra hne
      have := sigma_ge_add u 1 hu0 (one_dvd u) (Ne.symm hne)
      -- (M+1) * s > 2^(k+1) * u
      have hMs : M * sigma 1 u + sigma 1 u = 2 ^ (k + 1) * sigma 1 u := by
        rw [hM]; have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
      have : 2 ^ (k + 1) * (u + 1) ≤ 2 ^ (k + 1) * sigma 1 u :=
        Nat.mul_le_mul_left _ (by omega)
      have h2n : 2 * n = 2 ^ (k + 1) * u := by rw [hnu, hpow]; ring
      nlinarith
    subst hu1
    refine ⟨k, by omega, ?_⟩
    rw [sigma_two_pow]
    simp only [mul_one] at hnu
    have hsM : sigma 1 n = M := by rw [hsig]; simp
    rw [hsM] at hss
    exact prime_of_sigma (by omega) (by rw [hss, hnu]; omega)
  · rintro ⟨k, rfl, hp⟩
    have h1 : 2 ^ k + 1 - 1 = 2 ^ k := by omega
    rw [h1, sigma_prime hp, sigma_two_pow]
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    rw [pow_succ]; omega


end OMA.R_oeis_a256438_R1
