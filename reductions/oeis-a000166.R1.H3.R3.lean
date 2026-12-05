import OMAReductions.R_oeis_a000166_R1

-- Reduction oeis-a000166.R1.H3.R3 of step oeis-a000166.R1.H3
-- Credit: @joe-salamy
--
-- The eleven-adic filter for odd prime exponents.  For every n >= 2 with 121
-- dividing n - 1, the multiplicity of 11 in D n is exactly one more than in n - 1
-- (proved by running the signed recurrence in ZMod 121, where the sequence is
-- 242-periodic, and evaluating the cofactor D (n - 1) + D (n - 2) modulo 121).
-- Hence if D n is a k-th power then k divides that multiplicity, so at these
-- indices a prime exponent k must divide the multiplicity of 11 in n - 1 plus
-- one.  This splits H3 into the indices not divisible by 121 and the indices
-- where k divides that multiplicity.

namespace OMA.R_oeis_a000166_R1_H3_R3

namespace Lift

theorem natCast_eq_of_mod {a b : ℕ} (h : a % 121 = b % 121) : (a : ZMod 121) = b :=
  (ZMod.natCast_eq_natCast_iff a b 121).mpr h

theorem d242_mod : numDerangements 242 % 121 = 1 := by decide +kernel
theorem d243_mod : numDerangements 243 % 121 = 0 := by decide +kernel

theorem d242 : (numDerangements 242 : ZMod 121) = 1 := natCast_eq_of_mod (by rw [d242_mod])
theorem d243 : (numDerangements 243 : ZMod 121) = 0 := natCast_eq_of_mod (by rw [d243_mod])

theorem period (n : ℕ) : (numDerangements (n + 242) : ZMod 121) = numDerangements n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [show (0 + 242 : ℕ) = 242 from rfl]; simpa only [numDerangements_zero, Nat.cast_one] using d242
  | one => rw [show (1 + 242 : ℕ) = 243 from rfl]; simpa only [numDerangements_one, Nat.cast_zero] using d243
  | more n ih1 ih2 =>
    have e1 : numDerangements (n + 2 + 242) = numDerangements ((n + 242) + 2) := by
      rw [show n + 2 + 242 = (n + 242) + 2 by omega]
    have e2 : numDerangements ((n + 1) + 242) = numDerangements ((n + 242) + 1) := by
      rw [show (n + 1) + 242 = (n + 242) + 1 by omega]
    have ih2' : (numDerangements ((n + 242) + 1) : ZMod 121) = numDerangements (n + 1) := by
      rw [← e2]; exact ih2
    have h242' : ((242 : ℕ) : ZMod 121) = 0 := by
      have h : (242 : ZMod 121) = 0 := by decide
      exact h
    have hcast : ((n : ZMod 121) + ((242 : ℕ) : ZMod 121) + ((1 : ℕ) : ZMod 121)) =
        ((n : ZMod 121) + ((1 : ℕ) : ZMod 121)) := by rw [h242']; ring
    rw [e1, numDerangements_add_two (n + 242), numDerangements_add_two n]
    simp only [Nat.cast_mul, Nat.cast_add]
    rw [hcast, ih1, ih2']

theorem period_mul (n k : ℕ) : (numDerangements (n + 242 * k) : ZMod 121) = numDerangements n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : n + 242 * (k + 1) = (n + 242 * k) + 242 := by ring
    rw [e, period, ih]

theorem period_mod (n : ℕ) : (numDerangements n : ZMod 121) = numDerangements (n % 242) := by
  have h := period_mul (n % 242) (n / 242)
  rw [← h, Nat.mod_add_div]

theorem d0_d241 : (numDerangements 0 + numDerangements 241) % 121 = 110 := by decide +kernel
theorem d121_d120 : (numDerangements 121 + numDerangements 120) % 121 = 11 := by decide +kernel

theorem res_mod (n : ℕ) (_hn : 2 ≤ n) (h : 121 ∣ n - 1) :
    (n - 1) % 242 = 0 ∨ (n - 1) % 242 = 121 := by
  have hm : (n - 1) % 242 % 121 = 0 := by
    rw [Nat.mod_mod_of_dvd (n - 1) (by norm_num : 121 ∣ 242), Nat.mod_eq_zero_of_dvd h]
  have hlt : (n - 1) % 242 < 242 := Nat.mod_lt _ (by norm_num)
  omega

theorem C_mod (n : ℕ) (hn : 2 ≤ n) (h : 121 ∣ n - 1) :
    (numDerangements (n - 1) + numDerangements (n - 2)) % 121 = 11 ∨
      (numDerangements (n - 1) + numDerangements (n - 2)) % 121 = 110 := by
  rcases res_mod n hn h with hr | hr
  · right
    have h1 : (numDerangements (n - 1) : ZMod 121) = 1 := by
      have := period_mod (n - 1)
      rw [hr] at this
      rw [this, show numDerangements 0 = 1 from rfl]; norm_num
    have h2 : (numDerangements (n - 2) : ZMod 121) = (numDerangements 241 : ZMod 121) := by
      have := period_mod (n - 2)
      have e : (n - 2) % 242 = 241 := by omega
      rw [e] at this
      rw [this]
    have hc : ((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ZMod 121) =
        ((numDerangements 0 + numDerangements 241 : ℕ) : ZMod 121) := by
      simp only [Nat.cast_add]
      rw [h1, h2]
      rfl
    have hnat := (ZMod.natCast_eq_natCast_iff (numDerangements (n - 1) + numDerangements (n - 2))
      (numDerangements 0 + numDerangements 241) 121).mp hc
    rw [hnat, d0_d241]
  · left
    have h1 : (numDerangements (n - 1) : ZMod 121) = (numDerangements 121 : ZMod 121) := by
      have := period_mod (n - 1)
      rw [hr] at this
      rw [this]
    have h2 : (numDerangements (n - 2) : ZMod 121) = (numDerangements 120 : ZMod 121) := by
      have := period_mod (n - 2)
      have e : (n - 2) % 242 = 120 := by omega
      rw [e] at this
      rw [this]
    have hc : ((numDerangements (n - 1) + numDerangements (n - 2) : ℕ) : ZMod 121) =
        ((numDerangements 121 + numDerangements 120 : ℕ) : ZMod 121) := by
      simp only [Nat.cast_add]
      rw [h1, h2]
    have hnat := (ZMod.natCast_eq_natCast_iff (numDerangements (n - 1) + numDerangements (n - 2))
      (numDerangements 121 + numDerangements 120) 121).mp hc
    rw [hnat, d121_d120]

theorem C_ne_zero (n : ℕ) (hn : 2 ≤ n) (h : 121 ∣ n - 1) :
    numDerangements (n - 1) + numDerangements (n - 2) ≠ 0 := by
  intro h0
  have hC := C_mod n hn h
  rw [h0, Nat.zero_mod] at hC
  omega

theorem v11_law (n : ℕ) (hn : 2 ≤ n) (h : 121 ∣ n - 1) :
    (numDerangements n).factorization 11 = (n - 1).factorization 11 + 1 := by
  have hne : n - 1 ≠ 0 := by omega
  have hCne := C_ne_zero n hn h
  have hCmod := C_mod n hn h
  have hp : Nat.Prime 11 := by norm_num
  have h11 : 11 ∣ numDerangements (n - 1) + numDerangements (n - 2) := by
    have hmod : (numDerangements (n - 1) + numDerangements (n - 2)) % 11 = 0 := by
      rcases hCmod with h' | h'
      · rw [← Nat.mod_mod_of_dvd _ (by norm_num : 11 ∣ 121), h']
      · rw [← Nat.mod_mod_of_dvd _ (by norm_num : 11 ∣ 121), h']
    exact Nat.dvd_of_mod_eq_zero hmod
  have h121 : ¬ 121 ∣ numDerangements (n - 1) + numDerangements (n - 2) := by
    intro hd
    have h0 : (numDerangements (n - 1) + numDerangements (n - 2)) % 121 = 0 :=
      Nat.mod_eq_zero_of_dvd hd
    rcases hCmod with h' | h' <;> omega
  have hCval : (numDerangements (n - 1) + numDerangements (n - 2)).factorization 11 = 1 := by
    have hge : 1 ≤ (numDerangements (n - 1) + numDerangements (n - 2)).factorization 11 :=
      (hp.pow_dvd_iff_le_factorization hCne).mp (by simpa using h11)
    have hlt : (numDerangements (n - 1) + numDerangements (n - 2)).factorization 11 < 2 := by
      by_contra hc
      have h2le : 2 ≤ (numDerangements (n - 1) + numDerangements (n - 2)).factorization 11 := by omega
      exact h121 (by simpa using (hp.pow_dvd_iff_le_factorization hCne).mpr h2le)
    omega
  have hD : numDerangements n = (n - 1) * (numDerangements (n - 1) + numDerangements (n - 2)) := by
    have h2 := numDerangements_add_two (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h2
    rw [h2, add_comm (numDerangements (n - 1)) (numDerangements (n - 2))]
  rw [hD, Nat.factorization_mul hne hCne, Finsupp.add_apply, hCval]

theorem not_square (n a : ℕ) (hn : 2 ≤ n) (h : 121 ∣ n - 1)
    (he : Even ((n - 1).factorization 11)) (ha : numDerangements n = a ^ 2) : False := by
  have hlaw := v11_law n hn h
  rw [ha, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hlaw
  rcases he with ⟨m, hm⟩
  omega


theorem good71 : ∀ p : Fin 72, (p : ℕ).Prime → (p : ℕ) ≠ 3 → (p : ℕ) ≠ 11 →
    ¬ ((-1 : ℤ) ^ ((p : ℕ) - 1) * (numDerangements ((p : ℕ) - 1) : ℤ)) ≡ 1 [ZMOD ((p : ℕ) : ℤ)] := by
  decide +kernel

theorem linear_filter {n a k : ℕ} (hn : 2 < n) (ha : numDerangements n = a ^ k) :
    ∀ p : ℕ, p ≤ 71 → p.Prime → p ≠ 3 → p ≠ 11 → p ∣ n - 1 → k ∣ (n - 1).factorization p := by
  intro p hp71 hpp h3 h11 hd
  exact A000166.power_exponent_dvd_inherited_factorization hn hpp hd
    (good71 ⟨p, by omega⟩ hpp h3 h11) ha

theorem linear_filter_sq {n a : ℕ} (hn : 2 < n) (ha : numDerangements n = a ^ 2) :
    ∀ p : ℕ, p ≤ 71 → p.Prime → p ≠ 3 → p ≠ 11 → p ∣ n - 1 → p ^ 2 ∣ n - 1 := by
  intro p hp71 hpp h3 h11 hd
  have hdiv : 2 ∣ (n - 1).factorization p := linear_filter hn ha p hp71 hpp h3 h11 hd
  have hne : n - 1 ≠ 0 := by omega
  have hpos : 1 ≤ (n - 1).factorization p :=
    (hpp.pow_dvd_iff_le_factorization hne).mp (by simpa using hd)
  refine (hpp.pow_dvd_iff_le_factorization hne).mpr ?_
  omega

end Lift


namespace Lift1

theorem natCast_eq_of_mod {a b : ℕ} (h : a % 1331 = b % 1331) : (a : ZMod 1331) = b :=
  (ZMod.natCast_eq_natCast_iff a b 1331).mpr h

theorem d2662_mod : numDerangements 2662 % 1331 = 1 := by decide +kernel
theorem d2663_mod : numDerangements 2663 % 1331 = 0 := by decide +kernel

theorem d2662 : (numDerangements 2662 : ZMod 1331) = 1 := natCast_eq_of_mod (by rw [d2662_mod])
theorem d2663 : (numDerangements 2663 : ZMod 1331) = 0 := natCast_eq_of_mod (by rw [d2663_mod])

theorem period (n : ℕ) : (numDerangements (n + 2662) : ZMod 1331) = numDerangements n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [show (0 + 2662 : ℕ) = 2662 from rfl]; simpa only [numDerangements_zero, Nat.cast_one] using d2662
  | one => rw [show (1 + 2662 : ℕ) = 2663 from rfl]; simpa only [numDerangements_one, Nat.cast_zero] using d2663
  | more n ih1 ih2 =>
    have e1 : numDerangements (n + 2 + 2662) = numDerangements ((n + 2662) + 2) := by
      rw [show n + 2 + 2662 = (n + 2662) + 2 by omega]
    have e2 : numDerangements ((n + 1) + 2662) = numDerangements ((n + 2662) + 1) := by
      rw [show (n + 1) + 2662 = (n + 2662) + 1 by omega]
    have ih2' : (numDerangements ((n + 2662) + 1) : ZMod 1331) = numDerangements (n + 1) := by
      rw [← e2]; exact ih2
    have h2662' : ((2662 : ℕ) : ZMod 1331) = 0 := by
      have h : (2662 : ZMod 1331) = 0 := by decide
      exact h
    have hcast : ((n : ZMod 1331) + ((2662 : ℕ) : ZMod 1331) + ((1 : ℕ) : ZMod 1331)) =
        ((n : ZMod 1331) + ((1 : ℕ) : ZMod 1331)) := by rw [h2662']; ring
    rw [e1, numDerangements_add_two (n + 2662), numDerangements_add_two n]
    simp only [Nat.cast_mul, Nat.cast_add]
    rw [hcast, ih1, ih2']

theorem period_mul (n k : ℕ) : (numDerangements (n + 2662 * k) : ZMod 1331) = numDerangements n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : n + 2662 * (k + 1) = (n + 2662 * k) + 2662 := by ring
    rw [e, period, ih]

theorem period_mod (n : ℕ) : (numDerangements n : ZMod 1331) = numDerangements (n % 2662) := by
  have h := period_mul (n % 2662) (n / 2662)
  rw [← h, Nat.mod_add_div]

theorem table : ∀ r : Fin 22, (44 + 121 * (r : ℕ)) % 1331 ≠ 649 →
    (numDerangements (44 + 121 * (r : ℕ)) + numDerangements (44 + 121 * (r : ℕ) - 1)) % 121 = 0 ∧
    (numDerangements (44 + 121 * (r : ℕ)) + numDerangements (44 + 121 * (r : ℕ) - 1)) % 1331 ≠ 0 := by
  decide +kernel

theorem C_mod (n : ℕ) (hn : 2 ≤ n) (h44 : (n - 1) % 121 = 44) (h649 : (n - 1) % 1331 ≠ 649) :
    (numDerangements (n - 1) + numDerangements (n - 2)) % 121 = 0 ∧
    (numDerangements (n - 1) + numDerangements (n - 2)) % 1331 ≠ 0 := by
  set a := (n - 1) % 2662 with ha
  have ha44 : a % 121 = 44 := by
    rw [ha, Nat.mod_mod_of_dvd (n - 1) (by norm_num : 121 ∣ 2662)]; exact h44
  have haeq : a = 44 + 121 * ((a - 44) / 121) := by omega
  have hr : (a - 44) / 121 < 22 := by omega
  have ha1331 : a % 1331 ≠ 649 := by
    rw [ha, Nat.mod_mod_of_dvd (n - 1) (by norm_num : 1331 ∣ 2662)]; exact h649
  rw [haeq] at ha1331
  have ht := table ⟨(a - 44) / 121, hr⟩ ha1331
  have e1 : (numDerangements (n - 1) : ZMod 1331) = numDerangements (44 + 121 * ((a - 44) / 121)) := by
    rw [← haeq]; exact period_mod (n - 1)
  have e2 : (numDerangements (n - 2) : ZMod 1331) = numDerangements ((44 + 121 * ((a - 44) / 121)) - 1) := by
    have h2 : (n - 2) % 2662 = (44 + 121 * ((a - 44) / 121)) - 1 := by rw [← haeq]; omega
    rw [← h2]; exact period_mod (n - 2)
  have hz : (((numDerangements (n - 1) + numDerangements (n - 2) : ℕ)) : ZMod 1331) =
      (((numDerangements (44 + 121 * ((a - 44) / 121)) +
        numDerangements ((44 + 121 * ((a - 44) / 121)) - 1) : ℕ)) : ZMod 1331) := by
    simp only [Nat.cast_add]
    rw [e1, e2]
  have hmod : (numDerangements (n - 1) + numDerangements (n - 2)) % 1331 =
      (numDerangements (44 + 121 * ((a - 44) / 121)) +
        numDerangements ((44 + 121 * ((a - 44) / 121)) - 1)) % 1331 :=
    (ZMod.natCast_eq_natCast_iff _ _ 1331).mp hz
  constructor
  · rw [← Nat.mod_mod_of_dvd (numDerangements (n - 1) + numDerangements (n - 2))
      (by norm_num : 121 ∣ 1331), hmod,
      Nat.mod_mod_of_dvd (numDerangements (44 + 121 * ((a - 44) / 121)) +
        numDerangements ((44 + 121 * ((a - 44) / 121)) - 1)) (by norm_num : 121 ∣ 1331)]
    exact ht.1
  · rw [hmod]; exact ht.2

theorem v11_law_44 (n : ℕ) (hn : 2 ≤ n) (h44 : (n - 1) % 121 = 44) (h649 : (n - 1) % 1331 ≠ 649) :
    (numDerangements n).factorization 11 = 3 := by
  have hCne : numDerangements (n - 1) + numDerangements (n - 2) ≠ 0 := by
    intro h0
    have hC := C_mod n hn h44 h649
    rw [h0, Nat.zero_mod] at hC
    omega
  have hCmod := C_mod n hn h44 h649
  have hp : Nat.Prime 11 := by norm_num
  have hdvd121 : 121 ∣ numDerangements (n - 1) + numDerangements (n - 2) :=
    Nat.dvd_of_mod_eq_zero hCmod.1
  have hndvd1331 : ¬ 1331 ∣ numDerangements (n - 1) + numDerangements (n - 2) := by
    intro hd
    exact hCmod.2 (Nat.mod_eq_zero_of_dvd hd)
  have hCval : (numDerangements (n - 1) + numDerangements (n - 2)).factorization 11 = 2 := by
    have hge : 2 ≤ (numDerangements (n - 1) + numDerangements (n - 2)).factorization 11 :=
      (hp.pow_dvd_iff_le_factorization hCne).mp (by simpa using hdvd121)
    have hlt : (numDerangements (n - 1) + numDerangements (n - 2)).factorization 11 < 3 := by
      by_contra hc
      have h3 : 11 ^ 3 ∣ numDerangements (n - 1) + numDerangements (n - 2) :=
        (hp.pow_dvd_iff_le_factorization (k := 3) hCne).mpr (by omega)
      exact hndvd1331 (by simpa using h3)
    omega
  have hne : n - 1 ≠ 0 := by omega
  have hv1 : (n - 1).factorization 11 = 1 := by
    have h11 : 11 ∣ n - 1 := by
      exact Nat.dvd_of_mod_eq_zero
        (by rw [← Nat.mod_mod_of_dvd (n - 1) (by norm_num : 11 ∣ 121), h44])
    have h121 : ¬ 121 ∣ n - 1 := by
      intro hd
      have h0 : (n - 1) % 121 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega
    have hge : 1 ≤ (n - 1).factorization 11 := (hp.pow_dvd_iff_le_factorization hne).mp (by simpa using h11)
    have hlt : (n - 1).factorization 11 < 2 := by
      by_contra hc
      have h2 : 11 ^ 2 ∣ n - 1 := (hp.pow_dvd_iff_le_factorization (k := 2) hne).mpr (by omega)
      exact h121 (by simpa using h2)
    omega
  have hD : numDerangements n = (n - 1) * (numDerangements (n - 1) + numDerangements (n - 2)) := by
    have h2 := numDerangements_add_two (n - 2)
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h2
    rw [h2, add_comm (numDerangements (n - 1)) (numDerangements (n - 2))]
  rw [hD, Nat.factorization_mul hne hCne, Finsupp.add_apply, hv1, hCval]

theorem not_square_44 (n a : ℕ) (hn : 2 ≤ n) (h44 : (n - 1) % 121 = 44) (h649 : (n - 1) % 1331 ≠ 649)
    (ha : numDerangements n = a ^ 2) : False := by
  have hlaw := v11_law_44 n hn h44 h649
  rw [ha, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hlaw
  omega

theorem prime_eq_three {k : ℕ} (hk : k.Prime) (hd : k ∣ 3) : k = 3 := by
  have h3 : Nat.Prime 3 := by norm_num
  rcases (Nat.dvd_prime h3).mp hd with h | h
  · have := hk.two_le; omega
  · exact h

end Lift1


/-- The odd prime exponent candidates with 121 not dividing n - 1. -/
def H1 : Prop :=
  ∀ n a k : ℕ, 10000 < n → 1 < a → k.Prime → Odd k →
    (Odd n → n % 8 = 1 ∧ k ∣ (n - 1).factorization 2) →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ p : ℕ, p ≤ 71 → p.Prime → p ≠ 3 → p ≠ 11 → p ∣ n - 1 → k ∣ (n - 1).factorization p) →
    ¬ ((n - 1) % 121 = 44 ∧ (n - 1) % 1331 ≠ 649 ∧ k ≠ 3) →
    ¬ 121 ∣ n - 1 → numDerangements n ≠ a ^ k

/-- The odd prime exponent candidates with 121 dividing n - 1 and k dividing the
multiplicity of 11 in n - 1 plus one. -/
def H2 : Prop :=
  ∀ n a k : ℕ, 10000 < n → 1 < a → k.Prime → Odd k →
    (Odd n → n % 8 = 1 ∧ k ∣ (n - 1).factorization 2) →
    ¬ (n % 9 = 4 ∨ n % 9 = 7) →
    (∀ p : ℕ, p ≤ 71 → p.Prime →
      p ∣ numDerangements (n % p) → p ^ 2 ∣ numDerangements (n % p ^ 2)) →
    (∀ p : ℕ, (p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29) →
      p ∣ n - 1 → p ^ 2 ∣ n - 1) →
    (∀ p : ℕ, p ≤ 71 → p.Prime → p ≠ 3 → p ≠ 11 → p ∣ n - 1 → k ∣ (n - 1).factorization p) →
    121 ∣ n - 1 → k ∣ ((n - 1).factorization 11 + 1) → numDerangements n ≠ a ^ k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1.H3 := by
  intro h1 h2 n a k hlarge ha hk hko hidx h9 hres hlin hpow
  have hlin71 : ∀ p : ℕ, p ≤ 71 → p.Prime → p ≠ 3 → p ≠ 11 → p ∣ n - 1 → k ∣ (n - 1).factorization p :=
    fun p hp71 hpp h3 h11 hd => Lift.linear_filter (by omega) hpow p hp71 hpp h3 h11 hd
  by_cases h121 : 121 ∣ n - 1
  · by_cases hdvd : k ∣ (n - 1).factorization 11 + 1
    · exact h2 n a k hlarge ha hk hko hidx h9 hres hlin hlin71 h121 hdvd hpow
    · have hlaw := Lift.v11_law n (by omega) h121
      have hdvd2 : k ∣ (numDerangements n).factorization 11 := by
        rw [hpow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        exact dvd_mul_right k _
      rw [hlaw] at hdvd2
      exact hdvd hdvd2
  · by_cases hcls : (n - 1) % 121 = 44 ∧ (n - 1) % 1331 ≠ 649 ∧ k ≠ 3
    · have hlaw := Lift1.v11_law_44 n (by omega) hcls.1 hcls.2.1
      have hdvd3 : k ∣ 3 := by
        have hd : k ∣ (numDerangements n).factorization 11 := by
          rw [hpow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
          exact dvd_mul_right k _
        rwa [hlaw] at hd
      exact hcls.2.2 (Lift1.prime_eq_three hk hdvd3)
    · exact h1 n a k hlarge ha hk hko hidx h9 hres hlin hlin71 hcls h121 hpow

end OMA.R_oeis_a000166_R1_H3_R3
