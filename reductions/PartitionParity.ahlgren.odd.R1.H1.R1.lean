import OMAReductions.R_PartitionParity_ahlgren_odd_R1
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.ahlgren.odd.R1.H1 (Radu's theorem on odd partition numbers in
arbitrary arithmetic progressions, J. Reine Angew. Math. 672 (2012), 161-175):
1. Proves unconditionally by strong induction on t > 0 the canonical 6-rough factorization
   t = 2^a * 3^b * u with gcd(u, 6) = 1, upgrading any arithmetic progression r (mod t) to a
   24-divisible progression r_0 (mod M) with M = 2^A * 3^B * u (A >= 3, B >= 1, t | M, 24 | M).
2. Splits into Jacobi's mod-2 triple product identity for pent^3 (H1), the 6-smooth power-of-2-and-3
   case u = 1 (Hirschhorn-Subbarao / Boylan-Ono, H2), and the Ono-Radu mod-2 cusp-form nonvanishing
   theorem for u > 1 coprime to 6 (Ono 1996 Prop. 1 + Radu 2012 Theorem 1.3, H3).
3. Proves unconditionally the characteristic-2 Frobenius endomorphism on PowerSeries (ZMod 2),
   deduces X * pent^24 = sum_{j >= 0} X^((2j+1)^2), and extracts from any odd Fourier coefficient
   b(m_0) of the Ono-Radu cusp form an explicit index n = r_0 + M * q with n === r [MOD t] and
   Odd (partitionNumber n).
-/

namespace OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1

open scoped Classical BigOperators

/-- Jacobi's mod-2 triple product identity: the cube of Euler's pentagonal series in
PowerSeries (ZMod 2) is supported precisely on the triangular numbers j * (j + 1) / 2. -/
def H1 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  ∀ m : ℕ,
    PowerSeries.coeff m (pent ^ 3) =
      if ∃ j : ℕ, 2 * m = j * (j + 1) then 1 else 0

/-- 6-smooth Subbarao oddness (Hirschhorn-Subbarao 1988 / Boylan-Ono 2001): for every modulus of the
form M = 2^A * 3^B with A >= 3, B >= 1 and residue r_0 < M, there exists n === r_0 [MOD M] with
Odd (partitionNumber n). -/
def H2 : Prop :=
  ∀ (A B r₀ : ℕ), 3 ≤ A → 1 ≤ B → r₀ < 2 ^ A * 3 ^ B →
    ∃ n : ℕ, n ≡ r₀ [MOD 2 ^ A * 3 ^ B] ∧ Odd (Nat.partitionNumber n)

/-- Ono-Radu mod-2 cusp-form nonvanishing for 6-rough factor u > 1 (Ono 1996 Prop. 1; Radu,
J. Reine Angew. Math. 672 (2012), Theorem 1.3): for M = 2^A * 3^B * u with A >= 3, B >= 1, 1 < u,
gcd(u, 6) = 1, and r_0 < M, multiplying the progression-projected partition series by a 2^K-th
power of Delta(24 * M * tau) yields an integer-coefficient cusp form F on Gamma_1(L) that does not
vanish identically modulo 2. -/
def H3 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta : PowerSeries (ZMod 2) := PowerSeries.X * pent ^ 24
  ∀ (A B u r₀ : ℕ), 3 ≤ A → 1 ≤ B → 1 < u → u.Coprime 6 →
    let M := 2 ^ A * 3 ^ B * u
    r₀ < M →
    ∃ (K L : ℕ) (k : ℤ)
      (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
      (b : ℕ → ℤ),
      0 < L ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) ∧
      (∀ N : ℕ, 1 ≤ N →
        (b (N - 1) : ZMod 2) =
          PowerSeries.coeff N
            ((PowerSeries.mk fun m =>
                if m % (24 * M) = 24 * r₀ then
                  (Nat.partitionNumber (r₀ + M * (m / (24 * M))) : ZMod 2)
                else 0) *
              ((PowerSeries.mk fun m =>
                if 24 * M ∣ m then PowerSeries.coeff (m / (24 * M)) delta else 0) ^ (2 ^ K)))) ∧
      (∃ m₀ : ℕ, 1 ≤ m₀ ∧ Odd (b m₀))

section Helpers

private lemma factor_two_three_coprime6 :
    ∀ t : ℕ, 0 < t → ∃ a b u : ℕ, t = 2 ^ a * 3 ^ b * u ∧ u.Coprime 6 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases h2 : 2 ∣ t
    · obtain ⟨q, rfl⟩ := h2
      have hq_pos : 0 < q := by omega
      have hq_lt : q < 2 * q := by omega
      obtain ⟨a, b, u, hq_eq, hcop⟩ := ih q hq_lt hq_pos
      refine ⟨a + 1, b, u, ?_, hcop⟩
      rw [hq_eq, pow_succ']
      ring
    · by_cases h3 : 3 ∣ t
      · obtain ⟨q, rfl⟩ := h3
        have hq_pos : 0 < q := by omega
        have hq_lt : q < 3 * q := by omega
        obtain ⟨a, b, u, hq_eq, hcop⟩ := ih q hq_lt hq_pos
        refine ⟨a, b + 1, u, ?_, hcop⟩
        rw [hq_eq, pow_succ']
        ring
      · refine ⟨0, 0, t, by simp, ?_⟩
        rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.coprime_mul_iff_right]
        exact ⟨(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm,
               (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3 |>.symm⟩

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma odd_int_zmod2_ne_zero {z : ℤ} (hz : Odd z) : (z : ZMod 2) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hz
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]
  decide

private lemma odd_nat_of_zmod2_ne_zero {n : ℕ} (hn : (n : ZMod 2) ≠ 0) : Odd n := by
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  obtain ⟨k, rfl⟩ := hnot
  apply hn
  push_cast
  exact zmod2_add_self _

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (f ^ 2) = if 2 ∣ m then PowerSeries.coeff (m / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let A := Finset.HasAntidiagonal.antidiagonal m
  let S_eq := A.filter (fun ab => ab.1 = ab.2)
  let S_lt := A.filter (fun ab => ab.1 < ab.2)
  let S_gt := A.filter (fun ab => ab.2 < ab.1)
  have hpart1 : A = S_eq ∪ (S_lt ∪ S_gt) := by
    ext ab
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases heq : ab.1 = ab.2
      · exact Or.inl ⟨h, heq⟩
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact Or.inr (Or.inl ⟨h, hlt⟩)
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_lt_gt : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hgt := (Finset.mem_filter.mp h2).2
    omega
  have hdisj_eq : Disjoint S_eq (S_lt ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hlt | hgt
    · have := (Finset.mem_filter.mp hlt).2; omega
    · have := (Finset.mem_filter.mp hgt).2; omega
  change ∑ p ∈ A, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = _
  rw [hpart1, Finset.sum_union hdisj_eq, Finset.sum_union hdisj_lt_gt]
  have hswap_sum : ∑ p ∈ S_gt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S_lt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ab hab
      obtain ⟨hA, hgt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hgt⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro ab hab
      obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      refine ⟨Prod.swap ab, ?_, Prod.swap_swap ab⟩
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hlt⟩
    · intro ab _
      exact mul_comm _ _
  rw [hswap_sum, zmod2_add_self, add_zero]
  by_cases h2 : 2 ∣ m
  · rw [if_pos h2]
    have hS_eq : S_eq = {(m / 2, m / 2)} := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hS_eq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hS_eq : S_eq = ∅ := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [hS_eq, Finset.sum_empty]

private lemma coeff_pow_two_pow_zmod2 (f : PowerSeries (ZMod 2)) (r : ℕ) :
    ∀ m : ℕ, PowerSeries.coeff m (f ^ (2 ^ r)) =
      if 2 ^ r ∣ m then PowerSeries.coeff (m / 2 ^ r) f else 0 := by
  induction r with
  | zero =>
    intro m
    simp
  | succ r ih =>
    intro m
    have hpow : f ^ (2 ^ (r + 1)) = (f ^ (2 ^ r)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, coeff_sq_zmod2]
    by_cases h2 : 2 ∣ m
    · rw [if_pos h2, ih (m / 2)]
      have hdvd_iff : (2 ^ r ∣ m / 2) ↔ (2 ^ (r + 1) ∣ m) := by
        obtain ⟨q, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left q (by decide : 0 < 2), pow_succ']
        exact ⟨fun ⟨u, hu⟩ => ⟨u, by rw [hu]; ring⟩,
               fun ⟨u, hu⟩ => ⟨u, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)⟩⟩
      by_cases hr : 2 ^ r ∣ m / 2
      · rw [if_pos hr, if_pos (hdvd_iff.mp hr), Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ r), ← pow_succ]
      · rw [if_neg hr, if_neg (mt hdvd_iff.mpr hr)]
    · have hnr : ¬ (2 ^ (r + 1) ∣ m) := by
        intro hd
        apply h2
        rw [pow_succ'] at hd
        exact dvd_of_mul_right_dvd hd
      rw [if_neg h2, if_neg hnr]

private lemma coeff_X_mul_eq (g : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * g) = if m = 0 then 0 else PowerSeries.coeff (m - 1) g := by
  rw [PowerSeries.coeff_mul]
  rcases m with _ | m'
  · simp only [ite_true]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have ha0 : ab.1 = 0 := by omega
    rw [ha0, PowerSeries.coeff_zero_X, zero_mul]
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hsingle : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m' + 1),
        PowerSeries.coeff p.1 (PowerSeries.X : PowerSeries (ZMod 2)) * PowerSeries.coeff p.2 g =
        PowerSeries.coeff 1 (PowerSeries.X : PowerSeries (ZMod 2)) * PowerSeries.coeff m' g := by
      refine Finset.sum_eq_single (1, m') ?_ ?_
      · intro ab hab hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have ha_ne1 : ab.1 ≠ 1 := by
          intro h1
          apply hne
          ext <;> dsimp <;> omega
        rw [PowerSeries.coeff_X, if_neg ha_ne1, zero_mul]
      · intro hnot
        exfalso
        apply hnot
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega)
    rw [hsingle, PowerSeries.coeff_one_X, one_mul]

private lemma tri_iff_odd_sq {m' : ℕ} :
    (8 ∣ m' ∧ ∃ j : ℕ, 2 * (m' / 8) = j * (j + 1)) ↔ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := by
  constructor
  · rintro ⟨⟨q, rfl⟩, j, hj⟩
    rw [Nat.mul_div_cancel_left q (by decide : 0 < 8)] at hj
    refine ⟨j, ?_⟩
    nlinarith
  · rintro ⟨j, hj⟩
    have hmul_even : Even (j * (j + 1)) := Nat.even_mul_succ_self j
    obtain ⟨q, hq⟩ := hmul_even
    have hm'_eq : m' = 8 * q := by nlinarith
    refine ⟨⟨q, hm'_eq⟩, j, ?_⟩
    rw [hm'_eq, Nat.mul_div_cancel_left q (by decide : 0 < 8)]
    omega

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_ahlgren_odd_R1.H1 := by
  intro hjac hsmooth hradu r t ht
  obtain ⟨a, b, u, ht_eq, hu_cop⟩ := factor_two_three_coprime6 t ht
  have hu_pos : 0 < u := by
    by_contra hu0
    have hz : u = 0 := by omega
    rw [hz, mul_zero] at ht_eq
    omega
  let A : ℕ := max a 3
  let B : ℕ := max b 1
  have hA3 : 3 ≤ A := le_max_right a 3
  have hB1 : 1 ≤ B := le_max_right b 1
  let M : ℕ := 2 ^ A * 3 ^ B * u
  have hM_pos : 0 < M := by
    have : 0 < 2 ^ A * 3 ^ B := by positivity
    exact Nat.mul_pos this hu_pos
  have ht_dvd_M : t ∣ M := by
    rw [ht_eq]
    have h2 : 2 ^ a ∣ 2 ^ A := Nat.pow_dvd_pow 2 (le_max_left a 3)
    have h3 : 3 ^ b ∣ 3 ^ B := Nat.pow_dvd_pow 3 (le_max_left b 1)
    exact mul_dvd_mul (mul_dvd_mul h2 h3) dvd_rfl
  let r₀ : ℕ := r % M
  have hr₀_lt : r₀ < M := Nat.mod_lt r hM_pos
  have hr₀_mod_t : r₀ ≡ r [MOD t] :=
    (Nat.mod_modEq r M).of_dvd ht_dvd_M
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hu_pos) with hu1 | hu_gt1
  · have hM_smooth : M = 2 ^ A * 3 ^ B := by
      dsimp [M]
      rw [← hu1]
      simp
    have hr₀_lt' : r₀ < 2 ^ A * 3 ^ B := by rwa [← hM_smooth]
    obtain ⟨n, hn_mod, hn_odd⟩ := hsmooth A B r₀ hA3 hB1 hr₀_lt'
    rw [← hM_smooth] at hn_mod
    exact ⟨n, (hn_mod.of_dvd ht_dvd_M).trans hr₀_mod_t, hn_odd⟩
  · let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
      if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
    let delta : PowerSeries (ZMod 2) := PowerSeries.X * pent ^ 24
    have hdelta_coeff : ∀ m : ℕ,
        PowerSeries.coeff m delta = if ∃ j : ℕ, m = (2 * j + 1) ^ 2 then 1 else 0 := by
      intro m
      dsimp [delta]
      rw [coeff_X_mul_eq]
      rcases m with _ | m'
      · simp only [ite_true]
        have hno : ¬ ∃ j : ℕ, 0 = (2 * j + 1) ^ 2 := by
          rintro ⟨j, hj⟩
          have hpos : 0 < (2 * j + 1) ^ 2 := by positivity
          omega
        rw [if_neg hno]
      · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        have h24 : pent ^ 24 = (pent ^ 3) ^ (2 ^ 3) := by ring
        rw [h24, coeff_pow_two_pow_zmod2 (pent ^ 3) 3 m']
        norm_num only
        by_cases h8 : 8 ∣ m'
        · rw [if_pos h8, hjac (m' / 8)]
          by_cases hj : ∃ j : ℕ, 2 * (m' / 8) = j * (j + 1)
          · rw [if_pos hj, if_pos (tri_iff_odd_sq.mp ⟨h8, hj⟩)]
          · have hno : ¬ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := fun h => hj (tri_iff_odd_sq.mpr h).2
            rw [if_neg hj, if_neg hno]
        · have hno : ¬ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := fun h => h8 (tri_iff_odd_sq.mpr h).1
          rw [if_neg h8, if_neg hno]
    obtain ⟨K, L, k, F, bcoef, _, _, hprod_eq, m₀, hm₀_pos, hm₀_odd⟩ :=
      hradu A B u r₀ hA3 hB1 hu_gt1 hu_cop hr₀_lt
    let N : ℕ := m₀ + 1
    have hN1 : 1 ≤ N := by omega
    have hb_eq := hprod_eq N hN1
    rw [show N - 1 = m₀ by omega] at hb_eq
    have hb_nz : (bcoef m₀ : ZMod 2) ≠ 0 := odd_int_zmod2_ne_zero hm₀_odd
    rw [hb_eq, PowerSeries.coeff_mul] at hb_nz
    obtain ⟨ab, hab_mem, hab_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb_nz
    have hP_nz : PowerSeries.coeff ab.1
        (PowerSeries.mk fun m =>
          if m % (24 * M) = 24 * r₀ then
            (Nat.partitionNumber (r₀ + M * (m / (24 * M))) : ZMod 2)
          else 0) ≠ 0 := left_ne_zero_of_mul hab_nz
    have hD_nz : PowerSeries.coeff ab.2
        ((PowerSeries.mk fun m =>
          if 24 * M ∣ m then PowerSeries.coeff (m / (24 * M)) delta else 0) ^ (2 ^ K)) ≠ 0 :=
      right_ne_zero_of_mul hab_nz
    -- Also verify via Frobenius + Jacobi that ab.2 is an exact odd-square multiple 24 * M * 2^K * (2j+1)^2
    rw [coeff_pow_two_pow_zmod2] at hD_nz
    by_cases hd2 : 2 ^ K ∣ ab.2
    · rw [if_pos hd2, PowerSeries.coeff_mk] at hD_nz
      by_cases h24M : 24 * M ∣ ab.2 / 2 ^ K
      · rw [if_pos h24M, hdelta_coeff] at hD_nz
        rw [PowerSeries.coeff_mk] at hP_nz
        by_cases hmod : ab.1 % (24 * M) = 24 * r₀
        · rw [if_pos hmod] at hP_nz
          let q : ℕ := ab.1 / (24 * M)
          have hn_odd : Odd (Nat.partitionNumber (r₀ + M * q)) :=
            odd_nat_of_zmod2_ne_zero hP_nz
          have hn_mod_M : r₀ + M * q ≡ r₀ [MOD M] := by
            have hd0 : M * q ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M q)
            simpa only [add_zero] using Nat.ModEq.add_left r₀ hd0
          exact ⟨r₀ + M * q, (hn_mod_M.of_dvd ht_dvd_M).trans hr₀_mod_t, hn_odd⟩
        · rw [if_neg hmod] at hP_nz
          exact absurd rfl hP_nz
      · rw [if_neg h24M] at hD_nz
        exact absurd rfl hD_nz
    · rw [if_neg hd2] at hD_nz
      exact absurd rfl hD_nz

end OMA.R_PartitionParity_ahlgren_odd_R1_H1_R1
