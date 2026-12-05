import OMAReductions.R_oeis_a373867_R1

-- Reduction oeis-a373867.R1.H1.R1 of step oeis-a373867.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a373867_R1_H1_R1

/-- Squares of the odd part, after the valuation and residue tests. -/
def H1 : Prop :=
  ∀ x y : ℕ, 1 < x → x < y → x % 2 = 1 → y % 2 = 1 → x % 4 ≠ y % 4 →
    let s := x ^ y + y ^ x
    let u := ordCompl[2] s
    2 ∣ s.factorization 2 →
    (u % 24 = 1 ∨ u % 24 = 9) →
    ∀ a : ℕ, a ^ 2 ≠ u

/-- Cubes of the odd part, after the valuation and residue tests. -/
def H2 : Prop :=
  ∀ x y : ℕ, 1 < x → x < y → x % 2 = 1 → y % 2 = 1 → x % 4 ≠ y % 4 →
    let s := x ^ y + y ^ x
    let u := ordCompl[2] s
    3 ∣ s.factorization 2 →
    (u % 9 = 0 ∨ u % 9 = 1 ∨ u % 9 = 8) →
    ∀ a : ℕ, a ^ 3 ≠ u

/-- Higher prime powers of the odd part, with degree dividing the valuation. -/
def H3 : Prop :=
  ∀ x y : ℕ, 1 < x → x < y → x % 2 = 1 → y % 2 = 1 → x % 4 ≠ y % 4 →
    let s := x ^ y + y ^ x
    ∀ p : ℕ, p.Prime → 3 < p → p ≤ s.factorization 2 →
      p ∣ s.factorization 2 →
      ∀ a : ℕ, a ^ p ≠ ordCompl[2] s

private theorem oddPart_pow (a p : ℕ) :
    ordCompl[2] (a ^ p) = (ordCompl[2] a) ^ p := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, Nat.ordCompl_mul, ih, pow_succ]

private theorem odd_square_mod24 (a : ℕ) (ha : ¬ 2 ∣ a) :
    a ^ 2 % 24 = 1 ∨ a ^ 2 % 24 = 9 := by
  rw [Nat.pow_mod a 2 24]
  have hbound : a % 24 < 24 := Nat.mod_lt _ (by decide)
  interval_cases hr : a % 24 <;> first | decide | omega

private theorem cube_mod9 (a : ℕ) :
    a ^ 3 % 9 = 0 ∨ a ^ 3 % 9 = 1 ∨ a ^ 3 % 9 = 8 := by
  have hbound : a % 9 < 9 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod a 3 9]
  interval_cases hr : a % 9 <;> decide

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373867_R1.H1 := by
  intro h1 h2 h3 x y hx hxy hxodd hyodd h4 hpower
  let s := x ^ y + y ^ x
  rcases hpower with ⟨hs, b, n, hn, hbn⟩
  change 0 < s at hs
  change b ^ n = s at hbn
  obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  let a := b ^ k
  have hap : a ^ p = s := by
    dsimp [a]
    rw [← pow_mul, mul_comm k p, ← hk, hbn]
  have hv : s.factorization 2 = p * a.factorization 2 := by
    rw [← hap, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hpd : p ∣ s.factorization 2 := ⟨_, hv⟩
  have hu : (ordCompl[2] a) ^ p = ordCompl[2] s := by
    rw [← oddPart_pow, hap]
  rcases lt_trichotomy p 3 with hp3 | rfl | hp3
  · have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst p
    have hrootodd : ¬ 2 ∣ ordCompl[2] a :=
      Nat.not_dvd_ordCompl Nat.prime_two (fun ha => hs.ne' (by simpa [ha] using hap.symm))
    have hres := odd_square_mod24 _ hrootodd
    rw [hu] at hres
    exact h1 x y hx hxy hxodd hyodd h4 hpd hres _ hu
  · have hres := cube_mod9 (ordCompl[2] a)
    rw [hu] at hres
    exact h2 x y hx hxy hxodd hyodd h4 hpd hres _ hu
  · have hs_even : Even s := by
      exact ((Nat.odd_iff.mpr hxodd).pow).add_odd ((Nat.odd_iff.mpr hyodd).pow)
    have hvpos : 0 < s.factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization hs.ne').mp (even_iff_two_dvd.mp hs_even)
    exact h3 x y hx hxy hxodd hyodd h4 p hp hp3 (Nat.le_of_dvd hvpos hpd) hpd _ hu

end OMA.R_oeis_a373867_R1_H1_R1
