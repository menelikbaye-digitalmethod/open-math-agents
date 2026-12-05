import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R3.H2
-- Credit: @archittyagi06

/-!
The offset case q+3=4z gives a second prime in the window. For the two
remaining shapes we strengthen the basic split with the budget cost
of the repeated prime 65537. When the exponent at 2 is 16 modulo 32,
that prime belongs to S and every z in S is at least 40422. Thus the
shape q+1=4z cannot occur, and the shape q+1=2z has a larger lower bound.

PR 46892 gives the basic two-shape split. The pair-budget proof and the
forcing of 65537 are adapted from the merged parent (PR 41326).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

private theorem pair_budget (S : Finset ℕ) (hpos : ∀ z ∈ S, 0 < z)
    (hY : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    {p z : ℕ} (hp : p ∈ S) (hz : z ∈ S) (hne : p ≠ z) :
    25000 * (p + z + 5) ≤ p * z := by
  have hpq : (0 : ℚ) < p := by exact_mod_cast hpos p hp
  have hzq : (0 : ℚ) < z := by exact_mod_cast hpos z hz
  have hpair : (1 + 5 / (p : ℚ)) * (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 := by
    calc
      _ = ∏ x ∈ ({p, z} : Finset ℕ), (1 + 5 / (x : ℚ)) := by simp [hne]
      _ ≤ ∏ x ∈ S, (1 + 5 / (x : ℚ)) :=
        Finset.prod_le_prod_of_subset_of_one_le
          (Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hz⟩)
          (fun x _ => by positivity)
          (fun x _ _ => le_add_of_nonneg_right (by positivity))
      _ ≤ _ := hY
  have he : (1 + 5 / (p : ℚ)) * (1 + 5 / (z : ℚ)) =
      ((p : ℚ) + 5) * ((z : ℚ) + 5) / ((p : ℚ) * z) := by
    field_simp
  rw [he, div_le_iff₀ (mul_pos hpq hzq)] at hpair
  have hb : (25000 : ℚ) * ((p : ℚ) + z + 5) ≤ (p : ℚ) * z := by nlinarith
  exact_mod_cast hb

private theorem floor65537 (S : Finset ℕ)
    (hpos : ∀ z ∈ S, 0 < z)
    (hY : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (h65537 : 65537 ∈ S) : ∀ z ∈ S, 40422 ≤ z := by
  intro z hz
  by_cases he : z = 65537
  · omega
  · have hb := pair_budget S hpos hY h65537 hz (Ne.symm he)
    omega

private theorem liftTest {b d e q : ℕ} (hr : e % (2 * d) = d)
    (hq : q ∣ b ^ d + 1) : q ∣ b ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hr] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1
    (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hq.trans ht

private theorem prime65537 : Nat.Prime 65537 := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by decide, ?_⟩
  have cert : ∀ d : Fin 257, 2 ≤ (d : ℕ) → ¬ (d : ℕ) ∣ 65537 := by decide +kernel
  intro d hd hds
  exact cert ⟨d, lt_of_le_of_lt hds (Nat.sqrt_lt.mpr (by decide))⟩ hd

/-- A Fermat divisor outside the repeated kernel would be a simple prime whose
successor contains the forbidden square 3*3. -/
private theorem mem65537 {m : ℕ} {S P : Finset ℕ}
    (hge : ∀ z ∈ S, 25000 ≤ z)
    (fromTwo : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → c ∣ 2 ^ m + 1 → c ∈ P)
    (sq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, ¬ c * c ∣ p + 1)
    (hm : m % 32 = 16) : 65537 ∈ S := by
  by_contra hs
  have hp : 65537 ∈ P := fromTwo 65537 prime65537 (by decide) hs
    (liftTest (d := 16) hm (by decide))
  exact sq 3 (by decide) (by decide)
    (fun h => (by decide : ¬ 25000 ≤ 3) (hge 3 h)) 65537 hp (by decide)

private theorem quarterBound {q z : ℕ} (hq : q < 126943) (he : q + 1 = 4 * z) :
    z ≤ 31735 := by omega

private theorem survivingResidue {a : ℕ} (h16 : 16 ∣ a) (h32 : a % 64 ≠ 32)
    (hn16 : a % 32 ≠ 16) : 64 ∣ a := by omega

private theorem offsetImpossible {q z : ℕ} (hlo : 50000 < q) (hhi : q < 126943)
    (he : q + 3 = 4 * z) (hu : 2 * z - 1 < 126943 → 2 * z - 1 = q) : False := by
  have h := hu (by omega)
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      ∀ z ∈ S, z ≤ 63472 → q + 1 = 2 * z → z % 3 = 1 →
      (padicValNat 2 n % 32 = 16 → 40422 ≤ z) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    64 ∣ padicValNat 2 n →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      ∀ z ∈ S, z ≤ 31735 → q + 1 = 4 * z → z % 3 = 2 → padicValNat 2 n ≤ A

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967
    h48 hthin hge h8191 h7933 h16381 h19423 hexc extra window classified hsingle
  obtain ⟨q, ⟨hq, hqlarge, z, hz, hzcap, shape⟩, hu⟩ := hsingle
  have hqcap : q < 126943 := hq.2
  have hfloor (hm : padicValNat 2 n % 32 = 16) : 40422 ≤ z := by
    have hm2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
    obtain ⟨K, K', P, hP, hK, _, _, E, _⟩ := setup7 hn hS hm2
    obtain ⟨_, fromTwo, _, _, _, sq, _, _⟩ := facts hP hK E
    have h65537 := mem65537 hge fromTwo sq hm
    exact floor65537 S (fun x hx => lt_of_lt_of_le (by decide) (hge x hx))
      hthin h65537 z hz
  rcases shape with ⟨he, hr⟩ | ⟨he, hr⟩ | ⟨he, _, hmid⟩
  · exact (hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967
      h48 hthin hge h8191 h7933 h16381 h19423 hexc q hq hqlarge hu z hz hzcap he hr hfloor).trans
      (Nat.le_max_left _ _)
  · have hzcap' : z ≤ 31735 := quarterBound hqcap he
    have hm : padicValNat 2 n % 32 ≠ 16 :=
      fun h => (not_le_of_gt (lt_of_le_of_lt hzcap' (by decide))) (hfloor h)
    have h64 : 64 ∣ padicValNat 2 n := survivingResidue h16 h32 hm
    exact (hB n hn hns S hS ha hb h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967
      h48 hthin hge h8191 h7933 h16381 h19423 hexc h64 q hq hqlarge hu z hz hzcap' he hr).trans
      (Nat.le_max_right _ _)
  · exact (offsetImpossible hqlarge hqcap he (fun h => hu _ ⟨hmid, h⟩)).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R2
