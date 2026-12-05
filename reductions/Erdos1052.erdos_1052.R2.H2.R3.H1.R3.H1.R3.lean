import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

/-!
# Zsigmondy primitive vs. imprimitive split for registered seed roots

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H1` (uniformly bounding the
number of largest seed ancestors `r ∈ S` with `r ∣ 2 ^ a + 1` reaching a Mersenne
prime in `S`) by proving three unconditional arithmetic theorems inside `main`:

1. Seed-root exclusivity: every `r ∈ S` with `r ∣ 2 ^ a + 1` satisfies
   `(2 ^ a + 1).factorization r = 1` and `∀ p ∈ S, ¬ r ∣ 1 + p`.
2. Exact multiplicative order of `2` modulo `r`: `orderOf (2 : ZMod r) ∣ 2 * a`,
   `¬ orderOf (2 : ZMod r) ∣ a`, `2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod r)`,
   and `2 ^ (a.factorization 2 + 1) ∣ r - 1`.
3. Zsigmondy dichotomy:
   - `H1` (primitive seed roots): `orderOf (2 : ZMod r) = 2 * a`, forcing `2 * a ∣ r - 1`
     and `∀ d < a, ¬ r ∣ 2 ^ d + 1`.
   - `H2` (imprimitive seed roots): `orderOf (2 : ZMod r) < 2 * a`, forcing an explicit
     proper divisor `d ∈ Finset.range a` with `d ∣ a` and `r ∣ 2 ^ d + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3

open scoped Classical

/-- Primitive Zsigmondy seed roots (`orderOf (2 : ZMod r) = 2 * a`, `2 * a ∣ r - 1`,
dividing no smaller `2 ^ d + 1`) that are largest ancestors of a Mersenne prime in `S`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

/-- Imprimitive seed roots (`orderOf (2 : ZMod r) < 2 * a`, carrying a proper divisor
`d ∣ a` with `r ∣ 2 ^ d + 1` and `2 ^ (a.factorization 2 + 1) ∣ r - 1`) that are largest
ancestors of a Mersenne prime in `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
        (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
        orderOf (2 : ZMod r) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
        (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1) ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card ≤ K

lemma seed_root_exclusive {a c r : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hrS : r ∈ S) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hrseed : r ∣ 2 ^ a + 1) :
    (2 ^ a + 1).factorization r = 1 ∧ ∀ p ∈ S, ¬ r ∣ 1 + p := by
  have hrp := (hS r hrS).1
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hσ_ne0 : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have h2a1_ne0 : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hprod1_ne0 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hprodS_ne0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hbal' : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rwa [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at hbal
  have hr2 : ¬ r ∣ 2 := fun h =>
    (hS r hrS).2 (dvd_mul_of_dvd_left (h.trans (dvd_pow_self 2 ha.ne')) c)
  have hrbase : ¬ r ∣ 2 * (2 ^ a * c) := fun h =>
    (hrp.dvd_mul.mp h).elim hr2 (hS r hrS).2
  have hprod1_val : (∏ p ∈ S, (1 + p)).factorization r = ∑ x ∈ S, (1 + x).factorization r := by
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
  have hprodS_val : (∏ p ∈ S, p).factorization r = 1 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ S, p.factorization r = if p = r then 1 else 0 := by
      intro p hp
      by_cases hpr : p = r
      · subst hpr; simp [hrp.factorization_self]
      · rw [if_neg hpr]
        exact Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hpr ((Nat.prime_dvd_prime_iff_eq hrp (hS p hp).1).mp hd).symm)
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S r, if_pos hrS]
  have hval := congrArg (fun n : ℕ => n.factorization r) hbal'
  rw [Nat.factorization_mul (mul_ne_zero h2a1_ne0 hσ_ne0) hprod1_ne0,
    Nat.factorization_mul h2a1_ne0 hσ_ne0,
    Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne')) hprodS_ne0,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hrbase, zero_add,
    hprod1_val, hprodS_val] at hval
  have hge1 : 1 ≤ (2 ^ a + 1).factorization r :=
    (hrp.pow_dvd_iff_le_factorization h2a1_ne0).mp (by simpa using hrseed)
  refine ⟨by omega, fun p hpS hrp1 => ?_⟩
  have hpg : 1 ≤ (1 + p).factorization r :=
    (hrp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hrp1)
  have hle : (1 + p).factorization r ≤ ∑ x ∈ S, (1 + x).factorization r :=
    Finset.single_le_sum (f := fun x => (1 + x).factorization r) (fun _ _ => Nat.zero_le _) hpS
  omega

lemma orderOf_two_mod_seed {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (ha : a ≠ 0)
    (hdvd : r ∣ 2 ^ a + 1) :
    orderOf (2 : ZMod r) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod r) ∣ a ∧
    orderOf (2 : ZMod r) ≤ 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod r) ∧
    orderOf (2 : ZMod r) ∣ r - 1 ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have h2a_mod : (2 : ZMod r) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h2_ne0 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  have hneg1_ne1 : (-1 : ZMod r) ≠ 1 := by
    intro h
    apply h2_ne0
    linear_combination -h
  let o := orderOf (2 : ZMod r)
  have ho_dvd_2a : o ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h2a_mod]
    norm_num
  have ho_not_dvd_a : ¬ o ∣ a := by
    intro hoa
    have h1 : (2 : ZMod r) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hoa
    exact hneg1_ne1 (h2a_mod.symm.trans h1)
  have ho_pos : 0 < o := Nat.pos_of_dvd_of_pos ho_dvd_2a (by omega)
  have ho_le : o ≤ 2 * a := Nat.le_of_dvd (by omega) ho_dvd_2a
  have ho_dvd_rm1 : o ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one h2_ne0
  have ho_val_ge : a.factorization 2 + 1 ≤ o.factorization 2 := by
    by_contra! hlt
    have hle : o.factorization 2 ≤ a.factorization 2 := by omega
    apply ho_not_dvd_a
    rw [← Nat.factorization_le_iff_dvd ho_pos.ne' ha]
    intro q
    by_cases hq2 : q = 2
    · subst hq2; exact hle
    · have h := (Nat.factorization_le_iff_dvd ho_pos.ne' (by omega)).mpr ho_dvd_2a q
      rw [Nat.factorization_mul (by decide) ha, Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm hq2), zero_add] at h
      exact h
  have h2k_o : 2 ^ (a.factorization 2 + 1) ∣ o :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ho_pos.ne').mpr ho_val_ge
  exact ⟨ho_dvd_2a, ho_not_dvd_a, ho_le, h2k_o, ho_dvd_rm1, h2k_o.trans ho_dvd_rm1⟩

lemma primitive_not_dvd_smaller {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hprim : orderOf (2 : ZMod r) = 2 * a) :
    ∀ d < a, ¬ r ∣ 2 ^ d + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  intro d hdlt hdvd
  have h2d_mod : (2 : ZMod r) ^ d = -1 := by
    have h0 : ((2 ^ d + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hpow2d : (2 : ZMod r) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, h2d_mod]
    norm_num
  have hdvd_2d : orderOf (2 : ZMod r) ∣ 2 * d := orderOf_dvd_iff_pow_eq_one.mpr hpow2d
  rw [hprim] at hdvd_2d
  by_cases hd0 : d = 0
  · subst hd0
    have h2 : r ∣ 2 := by simpa using hdvd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  · have hle : 2 * a ≤ 2 * d := Nat.le_of_dvd (by omega) hdvd_2d
    omega

lemma imprimitive_divisor_witness {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (ha : a ≠ 0)
    (hdvd : r ∣ 2 ^ a + 1) (hlt : orderOf (2 : ZMod r) < 2 * a) :
    ∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨ho_dvd_2a, _, _, h2k_o, _, _⟩ := orderOf_two_mod_seed hr hr2 ha hdvd
  have ho_pos : 0 < orderOf (2 : ZMod r) := Nat.pos_of_dvd_of_pos ho_dvd_2a (by omega)
  have h2_o : 2 ∣ orderOf (2 : ZMod r) :=
    (pow_dvd_pow 2 (Nat.succ_le_succ (Nat.zero_le _))).trans h2k_o
  let d := orderOf (2 : ZMod r) / 2
  have h2d : 2 * d = orderOf (2 : ZMod r) := Nat.mul_div_cancel' h2_o
  have hd_pos : 0 < d := by omega
  have hd_lt : d < a := by omega
  have hd_dvd_a : d ∣ a := Nat.dvd_of_mul_dvd_mul_left (by decide) (h2d.symm ▸ ho_dvd_2a)
  have hsq : ((2 : ZMod r) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2d, pow_orderOf_eq_one]
  have hne1 : (2 : ZMod r) ^ d ≠ 1 := by
    intro h1
    have ho_dvd_d : orderOf (2 : ZMod r) ∣ d := orderOf_dvd_iff_pow_eq_one.mpr h1
    have hle : orderOf (2 : ZMod r) ≤ d := Nat.le_of_dvd hd_pos ho_dvd_d
    omega
  have heq_neg1 : (2 : ZMod r) ^ d = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hcast : ((2 ^ d + 1 : ℕ) : ZMod r) = 0 := by
    push_cast
    rw [heq_neg1]
    ring
  exact ⟨d, Finset.mem_range.mpr hd_lt, hd_dvd_a, (ZMod.natCast_eq_zero_iff _ _).mp hcast⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨K1 + K2, ?_⟩
  intro a S b u ha hS4 hSsub hpS hbal reaches
  let A1 := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
    (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
    orderOf (2 : ZMod r) = 2 * a ∧ 2 * a ∣ r - 1 ∧ (∀ d < a, ¬ r ∣ 2 ^ d + 1) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  let A2 := S.filter (fun r => r ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization r = 1 ∧
    (∀ p ∈ S, ¬ r ∣ 1 + p) ∧
    orderOf (2 : ZMod r) < 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧
    (∃ d ∈ Finset.range a, d ∣ a ∧ r ∣ 2 ^ d + 1) ∧
    ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧ reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)
  have hc1 : A1.card ≤ K1 := hK1 a S ha hS4 hSsub hpS hbal
  have hc2 : A2.card ≤ K2 := hK2 a S ha hS4 hSsub hpS hbal
  have hcover : S.filter (fun r => r ∣ 2 ^ a + 1 ∧ ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧
      reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r) ⊆ A1 ∪ A2 := by
    intro r hrF
    obtain ⟨hrS, hrseed, hqex⟩ := Finset.mem_filter.mp hrF
    have hrp := (hpS r hrS).1
    have hr2 : r ≠ 2 := by
      have := (Finset.mem_Icc.mp (hSsub hrS)).1; omega
    obtain ⟨hv1, hnotsh⟩ := seed_root_exclusive (by omega : 0 < a) hc hrS hpS hbal hrseed
    obtain ⟨_, _, ho_le, _, ho_rm1, h2k_rm1⟩ := orderOf_two_mod_seed hrp hr2 (by omega) hrseed
    by_cases hprim : orderOf (2 : ZMod r) = 2 * a
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hrS, hrseed, hv1, hnotsh, hprim, hprim ▸ ho_rm1,
          primitive_not_dvd_smaller hrp hr2 hprim, hqex⟩)
    · have hlt : orderOf (2 : ZMod r) < 2 * a := lt_of_le_of_ne ho_le hprim
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hrS, hrseed, hv1, hnotsh, hlt, h2k_rm1,
          imprimitive_divisor_witness hrp hr2 (by omega) hrseed hlt, hqex⟩)
  calc (S.filter (fun r => r ∣ 2 ^ a + 1 ∧ ∃ q ∈ S, ordCompl[2] (1 + q) = 1 ∧
        reaches r q ∧ ∀ t ∈ S, reaches t q → t ≤ r)).card
      ≤ (A1 ∪ A2).card := Finset.card_le_card hcover
    _ ≤ A1.card + A2.card := Finset.card_union_le A1 A2
    _ ≤ K1 + K2 := Nat.add_le_add hc1 hc2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3
