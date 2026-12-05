import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R1.H2.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R1.H2
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1
  (find_least least_shape)

def H1 : Prop :=
  ∃ A : ℕ, ∀ a e : ℕ, 20 ≤ a → a % 8 = 4 → a.Coprime 4849845 →
    256 ≤ e → e % 256 = 0 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 1450 < p ∧ ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
    (∀ c ∈ ({5, 13, 67} : Finset ℕ), ∃! p, p ∈ S ∧ c ∣ p + 1) →
    (2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p →
    (∀ q : ℕ, q.Prime → q ∉ ({2, 5, 13, 17, 67} : Finset ℕ) →
      (q ∣ 2 ^ a + 1 → q ∈ S ∧ 8 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (q ∣ 17 ^ e + 1 → q ∈ S ∧ 512 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (∀ p ∈ S, q ∣ p + 1 → q ∈ S ∧ ¬ q ^ 2 ∣ p + 1) ∧
      (∀ p1 ∈ S, ∀ p2 ∈ S, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2)) →
    (∃ r ∈ ({1663, 1741, 6967} : Finset ℕ),
      r ∈ S ∧ (∀ p ∈ S, r ≤ p) ∧ (r = 6967 → 8191 ∈ S) ∧
      (∃! p, p ∈ S ∧ 2 * r ∣ p + 1) ∧
      (∃ M ∈ S, r < M ∧ (∀ p ∈ S, p ≤ M) ∧
        ((M ∣ 2 ^ a + 1 ∧ 8 ∣ M - 1) ∨ (M ∣ 17 ^ e + 1 ∧ 512 ∣ M - 1)))) →
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 4355 / 4352 → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ a e : ℕ, 20 ≤ a → a % 8 = 4 → a.Coprime 4849845 →
    256 ≤ e → e % 256 = 0 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 1450 < p ∧ ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
    (∀ c ∈ ({5, 13, 67} : Finset ℕ), ∃! p, p ∈ S ∧ c ∣ p + 1) →
    (2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p →
    (∀ q : ℕ, q.Prime → q ∉ ({2, 5, 13, 17, 67} : Finset ℕ) →
      (q ∣ 2 ^ a + 1 → q ∈ S ∧ 8 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (q ∣ 17 ^ e + 1 → q ∈ S ∧ 512 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (∀ p ∈ S, q ∣ p + 1 → q ∈ S ∧ ¬ q ^ 2 ∣ p + 1) ∧
      (∀ p1 ∈ S, ∀ p2 ∈ S, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2)) →
    (∃ r ∈ ({2719, 4159, 5119, 5779} : Finset ℕ),
      r ∈ S ∧ (∀ p ∈ S, r ≤ p) ∧
      (∃! p, p ∈ S ∧ 2 * r ∣ p + 1) ∧
      (∃ M ∈ S, r < M ∧ (∀ p ∈ S, p ≤ M) ∧
        ((M ∣ 2 ^ a + 1 ∧ 8 ∣ M - 1) ∨ (M ∣ 17 ^ e + 1 ∧ 512 ∣ M - 1)))) →
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 4355 / 4352 → a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ a e : ℕ, 20 ≤ a → a % 8 = 4 → a.Coprime 4849845 →
    256 ≤ e → e % 256 = 0 → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ 1450 < p ∧ ¬ 3 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
    (∀ c ∈ ({5, 13, 67} : Finset ℕ), ∃! p, p ∈ S ∧ c ∣ p + 1) →
    (2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p →
    (∀ q : ℕ, q.Prime → q ∉ ({2, 5, 13, 17, 67} : Finset ℕ) →
      (q ∣ 2 ^ a + 1 → q ∈ S ∧ 8 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (q ∣ 17 ^ e + 1 → q ∈ S ∧ 512 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (∀ p ∈ S, q ∣ p + 1 → q ∈ S ∧ ¬ q ^ 2 ∣ p + 1) ∧
      (∀ p1 ∈ S, ∀ p2 ∈ S, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2)) →
    (∃ r ∈ ({2143, 2311, 8191} : Finset ℕ),
      r ∈ S ∧ (∀ p ∈ S, r ≤ p) ∧
      (∃! p, p ∈ S ∧ 2 * r ∣ p + 1) ∧
      (∃ M ∈ S, r < M ∧ (∀ p ∈ S, p ≤ M) ∧
        ((M ∣ 2 ^ a + 1 ∧ 8 ∣ M - 1) ∨ (M ∣ 17 ^ e + 1 ∧ 512 ∣ M - 1)))) →
    (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 4355 / 4352 → a ≤ A

lemma composite_of_div {p : ℕ} {W : Finset ℕ}
    (h : ∃ d ∈ W, 1 < d ∧ d < p ∧ d ∣ p) : ¬ p.Prime := by
  obtain ⟨d, _, h1, h2, hd⟩ := h
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with eq | eq <;> omega

private theorem cutoff_12000 {p k j : ℕ} (hp : p.Prime) (ht : 12000 < p) (hj : j < 4)
    (eq : p + 1 = 2 ^ k * 17 ^ j) :
    (if j = 0 then 100000 else if j = 3 then 78000 else 200000) ≤ p := by
  let b : ℕ → ℕ := fun i => if i = 0 then 100000 else if i = 3 then 78000 else 200000
  change b j ≤ p
  by_contra! small
  have hcap : b j < 2 ^ 18 := by
    dsimp [b]
    split <;> first | decide | (split <;> decide)
  have hk : k < 18 := by
    by_contra! large
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) large
    have hprod := Nat.le_mul_of_pos_right (2 ^ k) (by positivity : 0 < 17 ^ j)
    omega
  have tab : ∀ k0 : Fin 18, ∀ j0 : Fin 4,
      let r := 2 ^ k0.val * 17 ^ j0.val - 1
      12000 < r → r < (if j0.val = 0 then 100000 else if j0.val = 3 then 78000 else 200000) →
      ∃ d ∈ ({3, 7, 13, 43, 71, 79, 179} : Finset ℕ), 1 < d ∧ d < r ∧ d ∣ r := by
    decide +kernel
  have h := tab ⟨k, hk⟩ ⟨j, hj⟩
  dsimp only at h
  have ep : 2 ^ k * 17 ^ j - 1 = p := by omega
  rw [ep] at h
  exact composite_of_div (h ht small) hp

private theorem list_6967_12000 {p : ℕ} (hp : p.Prime) (lo : 6967 < p) (hi : p ≤ 12000)
    (form : ∃ k j : ℕ, ∃ u v w : Fin 2,
      p + 1 = 2 ^ k * 17 ^ j * 5 ^ u.val * 13 ^ v.val * 67 ^ w.val) :
    p ∈ ({8191, 8839} : Finset ℕ) := by
  obtain ⟨k, j, u, v, w, eq⟩ := form
  have h2 : 2 ^ k ∣ p + 1 := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have h17 : 17 ^ j ∣ p + 1 := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hk : k < 14 := by
    by_contra! large
    have := Nat.pow_le_pow_right (n := 2) (by decide : 0 < 2) large
    have := Nat.le_of_dvd (Nat.succ_pos p) h2
    omega
  have hj : j < 4 := by
    by_contra! large
    have := Nat.pow_le_pow_right (n := 17) (by decide : 0 < 17) large
    have := Nat.le_of_dvd (Nat.succ_pos p) h17
    omega
  have tab : ∀ k0 : Fin 14, ∀ j0 : Fin 4, ∀ u0 v0 w0 : Fin 2,
      let r := 2 ^ k0.val * 17 ^ j0.val * 5 ^ u0.val * 13 ^ v0.val * 67 ^ w0.val - 1
      6967 < r → r ≤ 12000 →
      r ∈ ({8191, 8839} : Finset ℕ) ∨
        ∃ d ∈ ({2, 3, 5, 7, 11, 19, 23, 47} : Finset ℕ), 1 < d ∧ d < r ∧ d ∣ r := by
    decide +kernel
  have h := tab ⟨k, hk⟩ ⟨j, hj⟩ u v w
  dsimp only at h
  rw [← eq, Nat.add_sub_cancel] at h
  exact (h lo hi).resolve_right (fun bad => composite_of_div bad hp)

private theorem eight_dvd_of_two_seed {a q : ℕ} (ha8 : a % 8 = 4) (hq : q.Prime)
    (hd : q ∣ 2 ^ a + 1) : 8 ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have ha0 : a ≠ 0 := by omega
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    omega
  have : Fact q.Prime := ⟨hq⟩
  have hneg1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hz : (2 : ZMod q) = 0 := by linear_combination -h
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  have hz : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (2 : ZMod q) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have ha_eq : a = (a / 4) * 4 := by omega
  let x : ZMod q := (2 : ZMod q) ^ (a / 4)
  have hx4 : x ^ (2 ^ 2) = -1 := by
    dsimp [x]
    rw [← pow_mul, ← ha_eq]
    exact hn
  have hord : orderOf x = 2 ^ 3 := orderOf_eq_prime_pow (p := 2) (n := 2)
    (by rw [hx4]; exact hneg1) (by rw [pow_succ, pow_mul, hx4, neg_one_sq])
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx4
    norm_num at hx4
  have hdvd := ZMod.orderOf_dvd_card_sub_one hx0
  rwa [hord] at hdvd

private theorem five_twelve_dvd_of_17_seed {e q : ℕ} (he256 : e % 256 = 0)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 17 ^ e + 1) : 512 ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hneg1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have hz : (2 : ZMod q) = 0 := by linear_combination -h
    have hd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd2)
  have hz : ((17 ^ e + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (17 : ZMod q) ^ e = -1 := eq_neg_of_add_eq_zero_left hz
  have he_eq : e = (e / 256) * 256 := by omega
  let x : ZMod q := (17 : ZMod q) ^ (e / 256)
  have hx256 : x ^ (2 ^ 8) = -1 := by
    dsimp [x]
    rw [← pow_mul, ← he_eq]
    exact hn
  have hord : orderOf x = 2 ^ 9 := orderOf_eq_prime_pow (p := 2) (n := 8)
    (by rw [hx256]; exact hneg1) (by rw [pow_succ, pow_mul, hx256, neg_one_sq])
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hx256
    exact one_ne_zero (neg_eq_zero.mp hx256.symm)
  have hdvd := ZMod.orderOf_dvd_card_sub_one hx0
  rwa [hord] at hdvd

private theorem reconstruct_nat_balance {a e : ℕ} {S : Finset ℕ}
    (ha : 20 ≤ a) (he : 256 ≤ e)
    (hS : ∀ p ∈ S, p.Prime ∧ 1450 < p)
    (eqQ : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) = 4355 / 4352) :
    ((2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p) ∧
    ((2 ^ a + 1) * (1 + 17 ^ e) *
      (∏ p ∈ ({3, 5, 7, 13, 67} : Finset ℕ) ∪ S, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e *
      ∏ p ∈ ({3, 5, 7, 13, 67} : Finset ℕ) ∪ S, p) := by
  have hprod_S : ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ S, ((p : ℚ) + 1)) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hS p hp).1.ne_zero
    field_simp
  have h2q : (1 + 1 / (2 : ℚ) ^ a) = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by
    field_simp
  have h17q : (1 + 1 / (17 : ℚ) ^ e) = ((17 : ℚ) ^ e + 1) / (17 : ℚ) ^ e := by
    field_simp
  have hSp_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hS p hp).1.pos
  have eq_cleared : ((2 : ℚ) ^ a + 1) * ((17 : ℚ) ^ e + 1) * (∏ p ∈ S, ((p : ℚ) + 1)) * 4352 =
      4355 * (2 : ℚ) ^ a * (17 : ℚ) ^ e * ∏ p ∈ S, (p : ℚ) := by
    rw [h2q, h17q, hprod_S] at eqQ
    have hden_pos : (0 : ℚ) < (2 : ℚ) ^ a * (17 : ℚ) ^ e * ∏ p ∈ S, (p : ℚ) := by positivity
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff hden_pos.ne' (by norm_num)] at eqQ
    linarith
  have eq_nat_raw : (2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) * 4352 =
      4355 * 2 ^ a * 17 ^ e * ∏ p ∈ S, p := by
    have h1 : (∏ p ∈ S, ((p : ℚ) + 1)) = ↑(∏ p ∈ S, (p + 1)) := by push_cast; rfl
    have h2 : (∏ p ∈ S, (p : ℚ)) = ↑(∏ p ∈ S, p) := by push_cast; rfl
    rw [h1, h2] at eq_cleared
    exact_mod_cast eq_cleared
  have hpow2 : 2 ^ a = 256 * 2 ^ (a - 8) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add]
    congr 1
    omega
  have hpow17 : 17 ^ e = 17 * 17 ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  have e1 : (2 ^ a + 1) * (17 ^ e + 1) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4352)
    rw [eq_nat_raw, hpow2, hpow17]
    ring
  have hdisj : Disjoint ({3, 5, 7, 13, 67} : Finset ℕ) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    have hgt := (hS x hxS).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have e2 : (2 ^ a + 1) * (1 + 17 ^ e) *
      (∏ p ∈ ({3, 5, 7, 13, 67} : Finset ℕ) ∪ S, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e *
      ∏ p ∈ ({3, 5, 7, 13, 67} : Finset ℕ) ∪ S, p := by
    rw [Finset.prod_union hdisj, Finset.prod_union hdisj,
        show (∏ p ∈ ({3, 5, 7, 13, 67} : Finset ℕ), (p + 1)) = 182784 by decide,
        show (∏ p ∈ ({3, 5, 7, 13, 67} : Finset ℕ), p) = 91455 by decide,
        Nat.add_comm 1 (17 ^ e), pow_succ]
    calc (2 ^ a + 1) * (17 ^ e + 1) * (182784 * ∏ x ∈ S, (x + 1))
        = 42 * ((2 ^ a + 1) * (17 ^ e + 1) * (∏ x ∈ S, (x + 1)) * 4352) := by ring
      _ = 42 * (4355 * 2 ^ a * 17 ^ e * ∏ p ∈ S, p) := by rw [eq_nat_raw]
      _ = 2 ^ a * 2 * 17 ^ e * (91455 * ∏ x ∈ S, x) := by ring
  exact ⟨e1, e2⟩

set_option maxHeartbeats 1600000 in
theorem main :
    H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1.H2 := by
  classical
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun a e ha ha8 cop he he256 S hS hsupp hmin eqQ => ?_⟩
  obtain ⟨E_S, E_P⟩ := reconstruct_nat_balance ha he (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) eqQ
  let C0 : Finset ℕ := {3, 5, 7, 13, 67}
  let P := C0 ∪ S
  have hdisj : Disjoint C0 S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    have hgt := (hS x hxS).2.1
    simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpC | hpS
    · simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hpC
      rcases hpC with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hp1 := (hS p hpS).1
      have hpgt := (hS p hpS).2.1
      exact ⟨hp1, by omega⟩
  have hPS_eq : P \ C0 = S := Finset.union_sdiff_cancel_left hdisj
  obtain ⟨S1, S2, S3, S4, _, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 17)) E_P
  have hforest : ∀ q : ℕ, q.Prime → q ∉ ({2, 5, 13, 17, 67} : Finset ℕ) →
      (q ∣ 2 ^ a + 1 → q ∈ S ∧ 8 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (q ∣ 17 ^ e + 1 → q ∈ S ∧ 512 ∣ q - 1 ∧ ∀ p ∈ S, ¬ q ∣ p + 1) ∧
      (∀ p ∈ S, q ∣ p + 1 → q ∈ S ∧ ¬ q ^ 2 ∣ p + 1) ∧
      (∀ p1 ∈ S, ∀ p2 ∈ S, q ∣ p1 + 1 → q ∣ p2 + 1 → p1 = p2) := by
    intro q hq hqN
    have hq2 : q ≠ 2 := fun h => hqN (by simp [h])
    have hq17 : q ∉ ({17} : Finset ℕ) := fun h => hqN (by
      have := Finset.mem_singleton.mp h; simp [this])
    have not_in_C0 (hqP : q ∈ P) (hnot37 : q ≠ 3 ∧ q ≠ 7) : q ∈ S := by
      rcases Finset.mem_union.mp hqP with hC | hS'
      · exfalso
        simp only [C0, Finset.mem_insert, Finset.mem_singleton] at hC hqN
        tauto
      · exact hS'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hqd
      have hord8 := eight_dvd_of_two_seed ha8 hq hqd
      have hge9 : 9 ≤ q := by
        have := Nat.le_of_dvd (by have := hq.two_le; omega) hord8
        omega
      have hqS := not_in_C0 (S2 q hq hq2 hq17 hqd) ⟨by omega, by omega⟩
      exact ⟨hqS, hord8, fun p hp => S4 q hq hq2 hq17 hqd p (Finset.mem_union_right C0 hp)⟩
    · intro hqd
      have hord512 := five_twelve_dvd_of_17_seed he256 hq hq2 hqd
      have hge513 : 513 ≤ q := by
        have := Nat.le_of_dvd (by have := hq.two_le; omega) hord512
        omega
      have hqd' : q ∣ 1 + 17 ^ e := by rwa [Nat.add_comm]
      have hqS := not_in_C0 (S7 q hq hq2 hq17 hqd') ⟨by omega, by omega⟩
      exact ⟨hqS, hord512, fun p hp => S8 q hq hq2 hq17 hqd' p (Finset.mem_union_right C0 hp)⟩
    · intro p hp hqp
      have hpP := Finset.mem_union_right C0 hp
      have hqP := S1 q hq hq2 hq17 p hpP hqp
      have hnot3 : q ≠ 3 := fun h => (hS p hp).2.2.1 (h ▸ hqp)
      have hnot7 : q ≠ 7 := fun h => (hS p hp).2.2.2 (h ▸ hqp)
      refine ⟨not_in_C0 hqP ⟨hnot3, hnot7⟩, ?_⟩
      rw [sq]
      exact S6 q hq hq2 hq17 p hpP
    · intro p1 hp1 p2 hp2
      exact S3 q hq hq2 hq17 p1 (Finset.mem_union_right C0 hp1) p2 (Finset.mem_union_right C0 hp2)
  obtain ⟨r, hr_list, hrS, hr_least⟩ := hmin
  have hr_prime : r.Prime := (hS r hrS).1
  have hr_gt : 1450 < r := (hS r hrS).2.1
  have hr_no8 : ¬ 8 ∣ r - 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr_list
    rcases hr_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hr_not_2seed : ¬ r ∣ 2 ^ a + 1 := fun hd => hr_no8 (eight_dvd_of_two_seed ha8 hr_prime hd)
  have hr_not_17seed : ¬ r ∣ 17 ^ e + 1 := fun hd =>
    hr_no8 ((by decide : 8 ∣ 512).trans (five_twelve_dvd_of_17_seed he256 hr_prime (by omega) hd))
  have hr_parent : ∃! p, p ∈ S ∧ 2 * r ∣ p + 1 := by
    have hr_rhs : r ∣ 2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p :=
      (Finset.dvd_prod_of_mem (fun p => p) hrS).mul_left _
    rw [← E_S] at hr_rhs
    have hr_prod : r ∣ ∏ p ∈ S, (p + 1) :=
      (hr_prime.dvd_mul.mp hr_rhs).resolve_left fun h =>
        (hr_prime.dvd_mul.mp h).elim hr_not_2seed hr_not_17seed
    obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr_prime.prime _).mp hr_prod
    have hp_prime := (hS p hpS).1
    have hp2 : p ≠ 2 := by have := (hS p hpS).2.1; omega
    have h2_dvd : 2 ∣ p + 1 := by
      have hodd := hp_prime.eq_two_or_odd.resolve_left hp2
      omega
    have hcop2r : Nat.Coprime 2 r :=
      (Nat.coprime_primes Nat.prime_two hr_prime).mpr (by omega)
    have h2rp : 2 * r ∣ p + 1 := hcop2r.mul_dvd_of_dvd_of_dvd h2_dvd hrp
    have hrN : r ∉ ({2, 5, 13, 17, 67} : Finset ℕ) := by simp; omega
    refine ⟨p, ⟨hpS, h2rp⟩, fun p' hp' => ?_⟩
    exact (hforest r hr_prime hrN).2.2.2 p' hp'.1 p hpS
      ((dvd_mul_left r 2).trans hp'.2) hrp
  have hmax_witness : ∃ M ∈ S, r < M ∧ (∀ p ∈ S, p ≤ M) ∧
      ((M ∣ 2 ^ a + 1 ∧ 8 ∣ M - 1) ∨ (M ∣ 17 ^ e + 1 ∧ 512 ∣ M - 1)) := by
    have hne : S.Nonempty := ⟨r, hrS⟩
    let M := S.max' hne
    have hMS : M ∈ S := Finset.max'_mem S hne
    have hMp : M.Prime := (hS M hMS).1
    have hMgt : 1450 < M := (hS M hMS).2.1
    have hM_rhs : M ∣ 2 ^ (a - 8) * 17 ^ (e - 1) * 4355 * ∏ p ∈ S, p :=
      (Finset.dvd_prod_of_mem (fun p => p) hMS).mul_left _
    rw [← E_S] at hM_rhs
    have hM_not_prod : ¬ M ∣ ∏ p ∈ S, (p + 1) := by
      intro hd
      obtain ⟨p, hpS, hMp_dvd⟩ := (Prime.dvd_finsetProd_iff hMp.prime _).mp hd
      have hp_le : p ≤ M := Finset.le_max' S p hpS
      by_cases heq : p = M
      · subst heq
        exact hMp.not_dvd_one ((Nat.dvd_add_iff_right dvd_rfl).mpr hMp_dvd)
      · have hp_odd : p % 2 = 1 :=
          Nat.odd_iff.mp ((hS p hpS).1.odd_of_ne_two (by have := (hS p hpS).2.1; omega))
        have hM_odd : M % 2 = 1 :=
          Nat.odd_iff.mp (hMp.odd_of_ne_two (by omega))
        have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hMp_dvd
        omega
    have hM_seeds := (hMp.dvd_mul.mp hM_rhs).resolve_right hM_not_prod
    have hM_alt : (M ∣ 2 ^ a + 1 ∧ 8 ∣ M - 1) ∨ (M ∣ 17 ^ e + 1 ∧ 512 ∣ M - 1) := by
      rcases hMp.dvd_mul.mp hM_seeds with hd2 | hd17
      · exact Or.inl ⟨hd2, eight_dvd_of_two_seed ha8 hMp hd2⟩
      · exact Or.inr ⟨hd17, five_twelve_dvd_of_17_seed he256 hMp (by omega) hd17⟩
    have hM_8 : 8 ∣ M - 1 := by
      rcases hM_alt with ⟨_, h8⟩ | ⟨_, h512⟩
      · exact h8
      · exact (by decide : 8 ∣ 512).trans h512
    have hr_lt_M : r < M := lt_of_le_of_ne (Finset.le_max' S r hrS) (fun hEq => hr_no8 (hEq ▸ hM_8))
    exact ⟨M, hMS, hr_lt_M, fun p hp => Finset.le_max' S p hp, hM_alt⟩
  have hr_ne_8839 : r ≠ 8839 := by
    rintro rfl
    let C : Finset ℕ := insert 8839 C0
    let D : Finset ℕ := {67, 8839}
    let b (j : ℕ) : ℕ := if j = 0 then 100000 else if j = 3 then 78000 else 200000
    have hPC : P \ C = S.erase 8839 := by
      ext x
      simp only [P, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hC0S, hnot⟩
        push_neg at hnot
        exact ⟨hnot.1, hC0S.resolve_left hnot.2⟩
      · rintro ⟨hne, hxS⟩
        exact ⟨Or.inr hxS, fun h => h.elim hne (fun hC => Finset.disjoint_left.mp hdisj hC hxS)⟩
    have eq_rem : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
        ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = 7698769 / 7694336 := by
      rw [hPC]
      have hmul := Finset.mul_prod_erase S (fun p : ℕ => 1 + 1 / (p : ℚ)) hrS
      have hval : (1 + 1 / ((8839 : ℕ) : ℚ)) = 8840 / 8839 := by push_cast; norm_num
      rw [← hmul, hval] at eqQ
      linarith
    have hav : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D := by
      intro p hp c hc hcp
      rw [hPC] at hp
      obtain ⟨hp_ne, hpS⟩ := Finset.mem_erase.mp hp
      simp only [C, C0, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [D]
      · exact False.elim ((hS p hpS).2.2.1 hcp)
      · exfalso
        obtain ⟨_, _, huniq5⟩ := hsupp 5 (by simp)
        exact hp_ne (huniq5 p ⟨hpS, hcp⟩ ▸ (huniq5 8839 ⟨hrS, by norm_num⟩).symm)
      · exact False.elim ((hS p hpS).2.2.2 hcp)
      · exfalso
        obtain ⟨_, _, huniq13⟩ := hsupp 13 (by simp)
        exact hp_ne (huniq13 p ⟨hpS, hcp⟩ ▸ (huniq13 8839 ⟨hrS, by norm_num⟩).symm)
      · simp [D]
    obtain ⟨q, hqPC, hq_hi, hq_least⟩ := find_least (t := 12000) (l := 4)
      hP E_P eq_rem hav ha (by omega) (by norm_num) (by decide) b
      (by intro j _; dsimp [b]; split_ifs <;> norm_num)
      (fun p hp ht k j hj hjk => cutoff_12000 (hP p (Finset.mem_sdiff.mp hp).1).1 ht hj hjk)
      (by decide +kernel)
    have hq_erase : q ∈ S.erase 8839 := hPC ▸ hqPC
    obtain ⟨hq_ne, hqS⟩ := Finset.mem_erase.mp hq_erase
    have hq_lo : 8839 < q := lt_of_le_of_ne (hr_least q hqS) hq_ne.symm
    have hq_av : ∀ c ∈ C, c ∣ q + 1 → c ∈ ({5, 13, 67} : Finset ℕ) := by
      intro c hc hcq
      have hcD := hav q hqPC c hc hcq
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hcD
      rcases hcD with rfl | rfl
      · simp
      · exfalso
        have h2q : 2 ∣ q + 1 := by
          have := (hS q hqS).1.eq_two_or_odd.resolve_left (by omega)
          omega
        have hcop : Nat.Coprime 2 8839 := by norm_num
        have hle := Nat.le_of_dvd (by omega : 0 < q + 1) (hcop.mul_dvd_of_dvd_of_dvd h2q hcq)
        omega
    have hprof := least_shape hP E_P hqPC hq_least hq_av
    have hlist := list_6967_12000 (hS q hqS).1 (by omega) hq_hi hprof
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    omega
  have hr6967_imp : r = 6967 → 8191 ∈ S := by
    rintro rfl
    let C : Finset ℕ := insert 6967 C0
    let D : Finset ℕ := {5, 6967}
    let b (j : ℕ) : ℕ := if j = 0 then 100000 else if j = 3 then 78000 else 200000
    have hPC : P \ C = S.erase 6967 := by
      ext x
      simp only [P, C, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hC0S, hnot⟩
        push_neg at hnot
        exact ⟨hnot.1, hC0S.resolve_left hnot.2⟩
      · rintro ⟨hne, hxS⟩
        exact ⟨Or.inr hxS, fun h => h.elim hne (fun hC => Finset.disjoint_left.mp hdisj hC hxS)⟩
    have eq_rem : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (17 : ℚ) ^ e) *
        ∏ p ∈ P \ C, (1 + 1 / (p : ℚ)) = 30341285 / 30324736 := by
      rw [hPC]
      have hmul := Finset.mul_prod_erase S (fun p : ℕ => 1 + 1 / (p : ℚ)) hrS
      have hval : (1 + 1 / ((6967 : ℕ) : ℚ)) = 6968 / 6967 := by push_cast; norm_num
      rw [← hmul, hval] at eqQ
      linarith
    have hav : ∀ p ∈ P \ C, ∀ c ∈ C, c ∣ p + 1 → c ∈ D := by
      intro p hp c hc hcp
      rw [hPC] at hp
      obtain ⟨hp_ne, hpS⟩ := Finset.mem_erase.mp hp
      simp only [C, C0, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [D]
      · exact False.elim ((hS p hpS).2.2.1 hcp)
      · simp [D]
      · exact False.elim ((hS p hpS).2.2.2 hcp)
      · exfalso
        obtain ⟨_, _, huniq13⟩ := hsupp 13 (by simp)
        exact hp_ne (huniq13 p ⟨hpS, hcp⟩ ▸ (huniq13 6967 ⟨hrS, by norm_num⟩).symm)
      · exfalso
        obtain ⟨_, _, huniq67⟩ := hsupp 67 (by simp)
        exact hp_ne (huniq67 p ⟨hpS, hcp⟩ ▸ (huniq67 6967 ⟨hrS, by norm_num⟩).symm)
    obtain ⟨q, hqPC, hq_hi, hq_least⟩ := find_least (t := 12000) (l := 4)
      hP E_P eq_rem hav ha (by omega) (by norm_num) (by decide) b
      (by intro j _; dsimp [b]; split_ifs <;> norm_num)
      (fun p hp ht k j hj hjk => cutoff_12000 (hP p (Finset.mem_sdiff.mp hp).1).1 ht hj hjk)
      (by decide +kernel)
    have hq_erase : q ∈ S.erase 6967 := hPC ▸ hqPC
    obtain ⟨hq_ne, hqS⟩ := Finset.mem_erase.mp hq_erase
    have hq_lo : 6967 < q := lt_of_le_of_ne (hr_least q hqS) hq_ne.symm
    have hq_av : ∀ c ∈ C, c ∣ q + 1 → c ∈ ({5, 13, 67} : Finset ℕ) := by
      intro c hc hcq
      have hcD := hav q hqPC c hc hcq
      simp only [D, Finset.mem_insert, Finset.mem_singleton] at hcD
      rcases hcD with rfl | rfl
      · simp
      · exfalso
        have h2q : 2 ∣ q + 1 := by
          have := (hS q hqS).1.eq_two_or_odd.resolve_left (by omega)
          omega
        have hcop : Nat.Coprime 2 6967 := by norm_num
        have hle := Nat.le_of_dvd (by omega : 0 < q + 1) (hcop.mul_dvd_of_dvd_of_dvd h2q hcq)
        omega
    have hprof := least_shape hP E_P hqPC hq_least hq_av
    have hlist := list_6967_12000 (hS q hqS).1 hq_lo hq_hi hprof
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
    rcases hlist with rfl | rfl
    · exact hqS
    · exfalso
      obtain ⟨_, _, huniq13⟩ := hsupp 13 (by simp)
      have hEq := huniq13 8839 ⟨hqS, by norm_num⟩
      have hEq' := huniq13 6967 ⟨hrS, by norm_num⟩
      omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr_list
  rcases hr_list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (h1 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨1663, by simp, hrS, hr_least, hr6967_imp, hr_parent, hmax_witness⟩ eqQ).trans
      (le_max_left _ _)
  · exact (h1 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨1741, by simp, hrS, hr_least, hr6967_imp, hr_parent, hmax_witness⟩ eqQ).trans
      (le_max_left _ _)
  · exact (h3 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨2143, by simp, hrS, hr_least, hr_parent, hmax_witness⟩ eqQ).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact (h3 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨2311, by simp, hrS, hr_least, hr_parent, hmax_witness⟩ eqQ).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact (h2 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨2719, by simp, hrS, hr_least, hr_parent, hmax_witness⟩ eqQ).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨4159, by simp, hrS, hr_least, hr_parent, hmax_witness⟩ eqQ).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨5119, by simp, hrS, hr_least, hr_parent, hmax_witness⟩ eqQ).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h2 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨5779, by simp, hrS, hr_least, hr_parent, hmax_witness⟩ eqQ).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h1 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨6967, by simp, hrS, hr_least, hr6967_imp, hr_parent, hmax_witness⟩ eqQ).trans
      (le_max_left _ _)
  · exact (h3 a e ha ha8 cop he he256 S hS hsupp E_S hforest
      ⟨8191, by simp, hrS, hr_least, hr_parent, hmax_witness⟩ eqQ).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · exact False.elim (hr_ne_8839 rfl)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H1_R1_H2_R1
