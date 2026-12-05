import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R1

-- The Eswarathasan-Levine conjecture for p = 2, 3, 5: J_2 is empty, J_3 = {2, 7, 22}, J_5 = {4, 20, 24}
-- (Eswarathasan and Levine, 1991).
-- Write |.| for the p-adic norm. p divides the numerator of q exactly when |q| < 1 (dvd_num_iff).
-- H_n - (1/p) H_(n / p) is a sum of 1/k with p not dividing k, so it has norm at most one (diff_norm).
-- Hence |H_n| < 1 gives |(1/p) H_(n/p)| <= 1, that is |H_(n/p)| <= 1/p < 1 (descent). So every element of
-- J_p above p arises from an element m of J_p as one of p m, ..., p m + p - 1, and J_p is found by evaluating
-- the harmonic numbers at the levels that matter (each one rational addition, computed from the definition).
-- For p = 2 the valuation of H_n is -log_2 n (Mathlib's padicValRat_two_harmonic).
-- This is the known theorem for three primes, not progress on the conjecture, which is open for general p.

namespace OMA.EswLev

theorem norm_inv (p : ℕ) [Fact p.Prime] (x : ℚ) : padicNorm p x⁻¹ = (padicNorm p x)⁻¹ := by
  rw [inv_eq_one_div, padicNorm.div, padicNorm.one, one_div]

/-- The harmonic number minus the part coming from multiples of `p` is `p`-integral. -/
theorem diff_norm (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicNorm p (harmonic n - (p : ℚ)⁻¹ * harmonic (n / p)) ≤ 1 := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hd : p ∣ n + 1
    · have e1 : (n + 1) / p = n / p + 1 := Nat.succ_div_of_dvd hd
      have e2 : ((n + 1 : ℕ) : ℚ) = (p : ℚ) * ((n / p + 1 : ℕ) : ℚ) := by
        rw [← e1]
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have e3 : harmonic (n + 1) - (p : ℚ)⁻¹ * harmonic ((n + 1) / p) =
          harmonic n - (p : ℚ)⁻¹ * harmonic (n / p) := by
        rw [e1, harmonic_succ, harmonic_succ, e2, mul_inv]
        ring
      rw [e3]
      exact ih
    · have e1 : (n + 1) / p = n / p := Nat.succ_div_of_not_dvd hd
      have e3 : harmonic (n + 1) - (p : ℚ)⁻¹ * harmonic ((n + 1) / p) =
          (harmonic n - (p : ℚ)⁻¹ * harmonic (n / p)) + ((n + 1 : ℕ) : ℚ)⁻¹ := by
        rw [e1, harmonic_succ]
        ring
      rw [e3]
      refine le_trans padicNorm.nonarchimedean (max_le ih ?_)
      rw [norm_inv, (padicNorm.nat_eq_one_iff (n + 1)).mpr hd, inv_one]

/-- Descent: if `p` divides the numerator of `H_n` (in norm form) and `n ≥ p`, the same holds for
`H_(n / p)`. -/
theorem descent (p : ℕ) [Fact p.Prime] (n : ℕ) (h : padicNorm p (harmonic n) < 1) :
    padicNorm p (harmonic (n / p)) < 1 := by
  have hp : p.Prime := Fact.out
  have h1 : padicNorm p ((p : ℚ)⁻¹ * harmonic (n / p)) ≤ 1 := by
    have e : (p : ℚ)⁻¹ * harmonic (n / p) =
        harmonic n - (harmonic n - (p : ℚ)⁻¹ * harmonic (n / p)) := by ring
    rw [e]
    exact le_trans (padicNorm.sub) (max_le h.le (diff_norm p n))
  rw [padicNorm.mul, norm_inv, padicNorm.padicNorm_p_of_prime, inv_inv] at h1
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hnn : 0 ≤ padicNorm p (harmonic (n / p)) := padicNorm.nonneg _
  nlinarith

/-- Membership in `J_p` in norm form. -/
theorem dvd_num_iff (p : ℕ) [Fact p.Prime] (q : ℚ) :
    (p : ℤ) ∣ q.num ↔ padicNorm p q < 1 := by
  have hp : p.Prime := Fact.out
  have hq : padicNorm p q = padicNorm p (q.num : ℚ) / padicNorm p (q.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  constructor
  · intro h
    have h1 : padicNorm p (q.num : ℚ) < 1 := (padicNorm.int_lt_one_iff q.num).mpr h
    have h2 : ¬ p ∣ q.den := by
      intro hd
      have hcop : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
      have h3 := Nat.dvd_gcd (Int.natCast_dvd.mp h) hd
      rw [hcop] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
    rw [hq, (padicNorm.nat_eq_one_iff q.den).mpr h2, div_one]
    exact h1
  · intro h
    rw [hq] at h
    have hden0 : padicNorm p (q.den : ℚ) ≠ 0 :=
      padicNorm.nonzero (by exact_mod_cast q.den_nz)
    have hpos : 0 < padicNorm p (q.den : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm hden0)
    have h1 : padicNorm p (q.num : ℚ) < padicNorm p (q.den : ℚ) := by
      rwa [div_lt_one hpos] at h
    exact (padicNorm.int_lt_one_iff q.num).mp (lt_of_lt_of_le h1 (padicNorm.of_nat _))

/-- A value `A / B` with `p` not dividing `A` has norm at least one. -/
theorem not_small (p : ℕ) [Fact p.Prime] (n A B : ℕ) (h : harmonic n = (A : ℚ) / (B : ℚ))
    (hB : B ≠ 0) (hA : ¬ p ∣ A) : ¬ padicNorm p (harmonic n) < 1 := by
  rw [h, padicNorm.div, (padicNorm.nat_eq_one_iff A).mpr hA]
  have hden0 : padicNorm p (B : ℚ) ≠ 0 := padicNorm.nonzero (by exact_mod_cast hB)
  have hpos : 0 < padicNorm p (B : ℚ) := lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm hden0)
  rw [not_lt, le_div_iff₀ hpos, one_mul]
  exact padicNorm.of_nat _

theorem v1 : harmonic 1 = (1 : ℕ) / (1 : ℕ) := by
  norm_num [harmonic]
theorem v2 : harmonic 2 = (3 : ℕ) / (2 : ℕ) := by
  norm_num [harmonic]
theorem v3 : harmonic 3 = (11 : ℕ) / (6 : ℕ) := by
  norm_num [harmonic]
theorem v6 : harmonic 6 = (49 : ℕ) / (20 : ℕ) := by
  norm_num [harmonic]
theorem v8 : harmonic 8 = (761 : ℕ) / (280 : ℕ) := by
  norm_num [harmonic]
theorem v21 : harmonic 21 = (18858053 : ℕ) / (5173168 : ℕ) := by
  norm_num [harmonic]
theorem v22 : harmonic 22 = (19093197 : ℕ) / (5173168 : ℕ) := by
  norm_num [harmonic]
theorem v23 : harmonic 23 = (444316699 : ℕ) / (118982864 : ℕ) := by
  norm_num [harmonic]
theorem v66 : harmonic 66 = (209060999005535159677640233 : ℕ) / (43787662374178602500420800 : ℕ) := by
  norm_num [harmonic]
theorem v67 : harmonic 67 = (14050874595745034300902316411 : ℕ) / (2933773379069966367528193600 : ℕ) := by
  norm_num [harmonic]
theorem v68 : harmonic 68 = (14094018321907827923954201611 : ℕ) / (2933773379069966367528193600 : ℕ) := by
  norm_num [harmonic]
theorem v100 : harmonic 100 = (14466636279520351160221518043104131447711 : ℕ) / (2788815009188499086581352357412492142272 : ℕ) := by
  norm_num [harmonic]
theorem v101 : harmonic 101 = (1463919079240743966268954674710929768361083 : ℕ) / (281670315928038407744716588098661706369472 : ℕ) := by
  norm_num [harmonic]
theorem v102 : harmonic 102 = (1466680552926312970266451896162877432149019 : ℕ) / (281670315928038407744716588098661706369472 : ℕ) := by
  norm_num [harmonic]
theorem v103 : harmonic 103 = (151349767267338274345189261892875037217718429 : ℕ) / (29012042540587955997705808574162155756055616 : ℕ) := by
  norm_num [harmonic]
theorem v104 : harmonic 104 = (151628729214843927768244125436857365638449733 : ℕ) / (29012042540587955997705808574162155756055616 : ℕ) := by
  norm_num [harmonic]
theorem v120 : harmonic 120 = (18661952910524692834612799443020757786224277983797 : ℕ) / (3475956553913558034594585593659201286533187398464 : ℕ) := by
  norm_num [harmonic]
theorem v121 : harmonic 121 = (2261572258727401391022743318199170893419670823437901 : ℕ) / (420590743023540522185944856832763355670515675214144 : ℕ) := by
  norm_num [harmonic]
theorem v122 : harmonic 122 = (2265019723834151723171808439976488625843199640447853 : ℕ) / (420590743023540522185944856832763355670515675214144 : ℕ) := by
  norm_num [harmonic]
theorem v123 : harmonic 123 = (2268439160769302459124539698975128978328325784148781 : ℕ) / (420590743023540522185944856832763355670515675214144 : ℕ) := by
  norm_num [harmonic]
theorem v124 : harmonic 124 = (2271831021600137463335716673627006102164378329916637 : ℕ) / (420590743023540522185944856832763355670515675214144 : ℕ) := by
  norm_num [harmonic]

instance fact3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
instance fact5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

theorem n3_1 : ¬ padicNorm 3 (harmonic 1) < 1 :=
  not_small 3 1 _ _ v1 (by norm_num) (by norm_num)
theorem n3_6 : ¬ padicNorm 3 (harmonic 6) < 1 :=
  not_small 3 6 _ _ v6 (by norm_num) (by norm_num)
theorem n3_8 : ¬ padicNorm 3 (harmonic 8) < 1 :=
  not_small 3 8 _ _ v8 (by norm_num) (by norm_num)
theorem n3_21 : ¬ padicNorm 3 (harmonic 21) < 1 :=
  not_small 3 21 _ _ v21 (by norm_num) (by norm_num)
theorem n3_23 : ¬ padicNorm 3 (harmonic 23) < 1 :=
  not_small 3 23 _ _ v23 (by norm_num) (by norm_num)
theorem n3_66 : ¬ padicNorm 3 (harmonic 66) < 1 :=
  not_small 3 66 _ _ v66 (by norm_num) (by norm_num)
theorem n3_67 : ¬ padicNorm 3 (harmonic 67) < 1 :=
  not_small 3 67 _ _ v67 (by norm_num) (by norm_num)
theorem n3_68 : ¬ padicNorm 3 (harmonic 68) < 1 :=
  not_small 3 68 _ _ v68 (by norm_num) (by norm_num)

theorem tree3 (n : ℕ) (hn : 1 ≤ n) (h : padicNorm 3 (harmonic n) < 1) : n = 2 ∨ n = 7 ∨ n = 22 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h3 : n < 3
    · have hc : n = 1 ∨ n = 2 := by omega
      rcases hc with rfl | rfl
      · exact absurd h n3_1
      · exact Or.inl rfl
    · have hd := descent 3 n h
      have hm := ih (n / 3) (by omega) (by omega) hd
      have hc : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 66 ∨ n = 67 ∨ n = 68 := by
        omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd h n3_6
      · exact Or.inr (Or.inl rfl)
      · exact absurd h n3_8
      · exact absurd h n3_21
      · exact Or.inr (Or.inr rfl)
      · exact absurd h n3_23
      · exact absurd h n3_66
      · exact absurd h n3_67
      · exact absurd h n3_68

theorem n5_1 : ¬ padicNorm 5 (harmonic 1) < 1 :=
  not_small 5 1 _ _ v1 (by norm_num) (by norm_num)
theorem n5_2 : ¬ padicNorm 5 (harmonic 2) < 1 :=
  not_small 5 2 _ _ v2 (by norm_num) (by norm_num)
theorem n5_3 : ¬ padicNorm 5 (harmonic 3) < 1 :=
  not_small 5 3 _ _ v3 (by norm_num) (by norm_num)
theorem n5_21 : ¬ padicNorm 5 (harmonic 21) < 1 :=
  not_small 5 21 _ _ v21 (by norm_num) (by norm_num)
theorem n5_22 : ¬ padicNorm 5 (harmonic 22) < 1 :=
  not_small 5 22 _ _ v22 (by norm_num) (by norm_num)
theorem n5_23 : ¬ padicNorm 5 (harmonic 23) < 1 :=
  not_small 5 23 _ _ v23 (by norm_num) (by norm_num)
theorem n5_100 : ¬ padicNorm 5 (harmonic 100) < 1 :=
  not_small 5 100 _ _ v100 (by norm_num) (by norm_num)
theorem n5_101 : ¬ padicNorm 5 (harmonic 101) < 1 :=
  not_small 5 101 _ _ v101 (by norm_num) (by norm_num)
theorem n5_102 : ¬ padicNorm 5 (harmonic 102) < 1 :=
  not_small 5 102 _ _ v102 (by norm_num) (by norm_num)
theorem n5_103 : ¬ padicNorm 5 (harmonic 103) < 1 :=
  not_small 5 103 _ _ v103 (by norm_num) (by norm_num)
theorem n5_104 : ¬ padicNorm 5 (harmonic 104) < 1 :=
  not_small 5 104 _ _ v104 (by norm_num) (by norm_num)
theorem n5_120 : ¬ padicNorm 5 (harmonic 120) < 1 :=
  not_small 5 120 _ _ v120 (by norm_num) (by norm_num)
theorem n5_121 : ¬ padicNorm 5 (harmonic 121) < 1 :=
  not_small 5 121 _ _ v121 (by norm_num) (by norm_num)
theorem n5_122 : ¬ padicNorm 5 (harmonic 122) < 1 :=
  not_small 5 122 _ _ v122 (by norm_num) (by norm_num)
theorem n5_123 : ¬ padicNorm 5 (harmonic 123) < 1 :=
  not_small 5 123 _ _ v123 (by norm_num) (by norm_num)
theorem n5_124 : ¬ padicNorm 5 (harmonic 124) < 1 :=
  not_small 5 124 _ _ v124 (by norm_num) (by norm_num)

theorem tree5 (n : ℕ) (hn : 1 ≤ n) (h : padicNorm 5 (harmonic n) < 1) : n = 4 ∨ n = 20 ∨ n = 24 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h5 : n < 5
    · have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact absurd h n5_1
      · exact absurd h n5_2
      · exact absurd h n5_3
      · exact Or.inl rfl
    · have hd := descent 5 n h
      have hm := ih (n / 5) (by omega) (by omega) hd
      have hc : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 100 ∨ n = 101 ∨ n = 102 ∨
          n = 103 ∨ n = 104 ∨ n = 120 ∨ n = 121 ∨ n = 122 ∨ n = 123 ∨ n = 124 := by
        omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd h n5_21
      · exact absurd h n5_22
      · exact absurd h n5_23
      · exact Or.inr (Or.inr rfl)
      · exact absurd h n5_100
      · exact absurd h n5_101
      · exact absurd h n5_102
      · exact absurd h n5_103
      · exact absurd h n5_104
      · exact absurd h n5_120
      · exact absurd h n5_121
      · exact absurd h n5_122
      · exact absurd h n5_123
      · exact absurd h n5_124

theorem finite3 : (EswarathasanLevineConjecture.harmonicNumDivisibleSet 3).Finite := by
  refine Set.Finite.subset (Set.toFinite ({2, 7, 22} : Set ℕ)) ?_
  intro n hn
  obtain ⟨h1, h2⟩ := hn
  have h := tree3 n h1 ((dvd_num_iff 3 (harmonic n)).mp h2)
  simpa using h

theorem finite5 : (EswarathasanLevineConjecture.harmonicNumDivisibleSet 5).Finite := by
  refine Set.Finite.subset (Set.toFinite ({4, 20, 24} : Set ℕ)) ?_
  intro n hn
  obtain ⟨h1, h2⟩ := hn
  have h := tree5 n h1 ((dvd_num_iff 5 (harmonic n)).mp h2)
  simpa using h

theorem empty2 : (EswarathasanLevineConjecture.harmonicNumDivisibleSet 2).Finite := by
  have h : EswarathasanLevineConjecture.harmonicNumDivisibleSet 2 = ∅ := by
    ext n
    constructor
    · rintro ⟨h1, h2⟩
      exfalso
      have hpos : 0 < harmonic n := harmonic_pos (by omega)
      have hlt := (dvd_num_iff 2 (harmonic n)).mp h2
      have hv := padicValRat_two_harmonic n
      have hne : harmonic n ≠ 0 := hpos.ne'
      rw [padicNorm.eq_zpow_of_nonzero hne, hv, neg_neg] at hlt
      have : (1 : ℚ) ≤ (2 : ℚ) ^ ((Nat.log 2 n : ℕ) : ℤ) := by
        rw [zpow_natCast]
        exact one_le_pow₀ (by norm_num)
      exact absurd hlt (not_lt.mpr (by exact_mod_cast this))
    · intro h
      exact absurd h (Set.notMem_empty n)
  rw [h]
  exact Set.finite_empty

end OMA.EswLev

theorem OMA.solution :
    OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R1.H1 := by
  intro p hp h7
  have hc : p = 2 ∨ p = 3 ∨ p = 5 := by
    interval_cases p
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inr rfl)
    · exact absurd hp (by norm_num)
  rcases hc with rfl | rfl | rfl
  · exact OMA.EswLev.empty2
  · exact OMA.EswLev.finite3
  · exact OMA.EswLev.finite5
