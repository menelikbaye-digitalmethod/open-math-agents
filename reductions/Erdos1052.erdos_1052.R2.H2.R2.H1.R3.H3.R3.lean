import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

/-!
# Source exclusion and Zsigmondy primitive vs. imprimitive order split for `4 ∣ a` seed pairs

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H3` (uniformly bounding `min p r`
for distinct primes `p, r ∈ S` with `p * r ∣ 2 ^ a + 1` and `4 ∣ a`) into two structurally
simpler hypotheses:

1. Unconditionally inside `main`, from `seed_divisibility` and `p, r ∈ S` (so `¬ p ∣ c`
   and `¬ r ∣ c`), we prove that neither `p` nor `r` has an incoming shift edge from `S`
   (`∀ q ∈ S, ¬ p ∣ 1 + q` and `∀ q ∈ S, ¬ r ∣ 1 + q`).
2. After normalizing `p < r` by symmetry (`min p r = p`), we prove the exact `2`-adic
   order congruences `2 ^ (a.factorization 2 + 1) ∣ p - 1` and `2 ^ (a.factorization 2 + 1) ∣ r - 1`
   (upgrading `4 ∣ a` to `8 ∣ 2 ^ (a.factorization 2 + 1)`).
3. Splitting on the multiplicative order of `2` modulo the smaller prime `p`:
   - `H1` (primitive smaller prime): `orderOf (2 : ZMod p) = 2 * a`, giving `2 * a ∣ p - 1`
     and `∀ d < a, ¬ p ∣ 2 ^ d + 1`.
   - `H2` (imprimitive smaller prime): `orderOf (2 : ZMod p) < 2 * a`, giving an explicit
     proper divisor `d ∈ Finset.range a` with `d ∣ a`, `Odd (a / d)`, and `p ∣ 2 ^ d + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3

/-- Ordered `4 ∣ a` seed prime pairs `p < r` in `S` where the smaller prime `p` is a
primitive Zsigmondy divisor of `2 ^ a + 1` (`orderOf (2 : ZMod p) = 2 * a`, `2 * a ∣ p - 1`),
both `p, r` are shift-graph sources, and `2 ^ (a.factorization 2 + 1) ∣ r - 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      4 ∣ a →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → p * r ∣ 2 ^ a + 1 →
        (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
        orderOf (2 : ZMod p) = 2 * a → 2 * a ∣ p - 1 →
        (∀ d < a, ¬ p ∣ 2 ^ d + 1) →
        2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        p ≤ B

/-- Ordered `4 ∣ a` seed prime pairs `p < r` in `S` where the smaller prime `p` is an
imprimitive divisor of `2 ^ a + 1` (`orderOf (2 : ZMod p) < 2 * a`, dividing `2 ^ d + 1`
for a proper divisor `d ∣ a` with `Odd (a / d)`), both `p, r` are shift-graph sources, and
`2 ^ (a.factorization 2 + 1)` divides both `p - 1` and `r - 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      4 ∣ a →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → p * r ∣ 2 ^ a + 1 →
        (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
        orderOf (2 : ZMod p) < 2 * a →
        2 ^ (a.factorization 2 + 1) ∣ p - 1 →
        2 ^ (a.factorization 2 + 1) ∣ r - 1 →
        (∃ d ∈ Finset.range a, d ∣ a ∧ Odd (a / d) ∧ p ∣ 2 ^ d + 1) →
        p ≤ B

lemma support_seed_no_incoming {a c x : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * (∏ q ∈ S, q))
    (hxS : x ∈ S) (hxd : x ∣ 2 ^ a + 1) :
    ∀ q ∈ S, ¬ x ∣ 1 + q := by
  let P := ∏ q ∈ S, q
  let shifts := ∏ q ∈ S, ordCompl[2] (1 + q)
  have hbudget : (2 ^ a + 1) * shifts ∣ c * P :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hx := (hS x hxS).1
  have hxc : ¬ x ∣ c := fun h => (hS x hxS).2 (dvd_mul_of_dvd_right h (2 ^ a))
  have hcop_c : x.Coprime c := hx.coprime_iff_not_dvd.mpr hxc
  have hsqfree : Squarefree P :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun q hq t ht hne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS q hq).1 (hS t ht).1).mpr hne))
      (fun q hq => (hS q hq).1.squarefree)
  have hno_sq : ¬ x * x ∣ c * P := by
    intro h
    have h' := (hcop_c.pow_left 2).dvd_of_dvd_mul_left (by simpa only [pow_two] using h)
    exact (Nat.squarefree_iff_prime_squarefree.mp hsqfree x hx) (by simpa [pow_two] using h')
  intro q hqS hxq
  have hx2 : x ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha.ne'
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right h2).mpr hxd
    omega
  have hcop2 : x.Coprime (2 ^ (1 + q).factorization 2) :=
    (hx.coprime_iff_not_dvd.mpr (fun h =>
      hx2 ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp h))).pow_right _
  have hx_oc : x ∣ ordCompl[2] (1 + q) := by
    have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [← hfac] at hxq
    exact hcop2.dvd_of_dvd_mul_left hxq
  have hx_shifts : x ∣ shifts := hx_oc.trans (Finset.dvd_prod_of_mem _ hqS)
  exact hno_sq ((mul_dvd_mul hxd hx_shifts).trans hbudget)

lemma orderOf_two_mod_seed {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    (hdvd : p ∣ 2 ^ a + 1) :
    orderOf (2 : ZMod p) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod p) ∣ a ∧
    orderOf (2 : ZMod p) ≤ 2 * a ∧ 2 ^ (a.factorization 2 + 1) ∣ orderOf (2 : ZMod p) ∧
    orderOf (2 : ZMod p) ∣ p - 1 ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2dvd
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply h2_ne0
    linear_combination -h
  let o := orderOf (2 : ZMod p)
  have ho_dvd_2a : o ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h2a_mod]
    norm_num
  have ho_not_dvd_a : ¬ o ∣ a := by
    intro hoa
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hoa
    exact hneg1_ne1 (h2a_mod.symm.trans h1)
  have ho_pos : 0 < o := Nat.pos_of_dvd_of_pos ho_dvd_2a (by omega)
  have ho_le : o ≤ 2 * a := Nat.le_of_dvd (by omega) ho_dvd_2a
  have ho_dvd_pm1 : o ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2_ne0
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
  exact ⟨ho_dvd_2a, ho_not_dvd_a, ho_le, h2k_o, ho_dvd_pm1, h2k_o.trans ho_dvd_pm1⟩

lemma primitive_not_dvd_smaller {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hprim : orderOf (2 : ZMod p) = 2 * a) :
    ∀ d < a, ¬ p ∣ 2 ^ d + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro d hdlt hdvd
  have h2d_mod : (2 : ZMod p) ^ d = -1 := by
    have h0 : ((2 ^ d + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hpow2d : (2 : ZMod p) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, h2d_mod]
    norm_num
  have hdvd_2d : orderOf (2 : ZMod p) ∣ 2 * d := orderOf_dvd_iff_pow_eq_one.mpr hpow2d
  rw [hprim] at hdvd_2d
  by_cases hd0 : d = 0
  · subst hd0
    have h2 : p ∣ 2 := by simpa using hdvd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  · have hle : 2 * a ≤ 2 * d := Nat.le_of_dvd (by omega) hdvd_2d
    omega

lemma imprimitive_odd_quotient_witness {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    (hdvd : p ∣ 2 ^ a + 1) (hlt : orderOf (2 : ZMod p) < 2 * a) :
    ∃ d ∈ Finset.range a, d ∣ a ∧ Odd (a / d) ∧ p ∣ 2 ^ d + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ho_dvd_2a, _, _, h2k_o, _, _⟩ := orderOf_two_mod_seed hp hp2 ha hdvd
  have ho_pos : 0 < orderOf (2 : ZMod p) := Nat.pos_of_dvd_of_pos ho_dvd_2a (by omega)
  have h2_o : 2 ∣ orderOf (2 : ZMod p) :=
    (pow_dvd_pow 2 (Nat.succ_le_succ (Nat.zero_le _))).trans h2k_o
  let d := orderOf (2 : ZMod p) / 2
  have h2d : 2 * d = orderOf (2 : ZMod p) := Nat.mul_div_cancel' h2_o
  have hd_pos : 0 < d := by omega
  have hd_lt : d < a := by omega
  have hd_dvd_a : d ∣ a := Nat.dvd_of_mul_dvd_mul_left (by decide) (h2d.symm ▸ ho_dvd_2a)
  have hodd_q : Odd (a / d) := by
    rw [Nat.odd_iff]
    by_contra heven
    have h2q : 2 ∣ a / d := by omega
    have h2k_d : 2 ^ a.factorization 2 ∣ d := by
      have h2k' : 2 * 2 ^ a.factorization 2 ∣ 2 * d := by
        rw [h2d, mul_comm, ← pow_succ]
        exact h2k_o
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) h2k'
    have h2k1_a : 2 ^ (a.factorization 2 + 1) ∣ a := by
      have hmul : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd_a
      have hprod : 2 ^ (a.factorization 2 + 1) ∣ d * (a / d) := by
        rw [pow_succ]
        exact mul_dvd_mul h2k_d h2q
      rwa [hmul] at hprod
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp h2k1_a
    omega
  have hsq : ((2 : ZMod p) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2d, pow_orderOf_eq_one]
  have hne1 : (2 : ZMod p) ^ d ≠ 1 := by
    intro h1
    have ho_dvd_d : orderOf (2 : ZMod p) ∣ d := orderOf_dvd_iff_pow_eq_one.mpr h1
    have hle : orderOf (2 : ZMod p) ≤ d := Nat.le_of_dvd hd_pos ho_dvd_d
    omega
  have heq_neg1 : (2 : ZMod p) ^ d = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hcast : ((2 ^ d + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [heq_neg1]
    ring
  exact ⟨d, Finset.mem_range.mpr hd_lt, hd_dvd_a, hodd_q, (ZMod.natCast_eq_zero_iff _ _).mp hcast⟩

lemma ordered_pair_bound {c B1 B2 a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hSsub : S ⊆ Finset.Icc 3 (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)))
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hB1 : ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → p * r ∣ 2 ^ a + 1 →
      (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
      orderOf (2 : ZMod p) = 2 * a → 2 * a ∣ p - 1 → (∀ d < a, ¬ p ∣ 2 ^ d + 1) →
      2 ^ (a.factorization 2 + 1) ∣ r - 1 → p ≤ B1)
    (hB2 : ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → p * r ∣ 2 ^ a + 1 →
      (∀ q ∈ S, ¬ p ∣ 1 + q) → (∀ q ∈ S, ¬ r ∣ 1 + q) →
      orderOf (2 : ZMod p) < 2 * a →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
      (∃ d ∈ Finset.range a, d ∣ a ∧ Odd (a / d) ∧ p ∣ 2 ^ d + 1) → p ≤ B2)
    {p r : ℕ} (hpS : p ∈ S) (hrS : r ∈ S) (hplt : p < r) (hpr : p * r ∣ 2 ^ a + 1)
    (hno_p : ∀ q ∈ S, ¬ p ∣ 1 + q) (hno_r : ∀ q ∈ S, ¬ r ∣ 1 + q) :
    p ≤ max B1 B2 := by
  have hp := (hS p hpS).1
  have hr := (hS r hrS).1
  have hp2 : p ≠ 2 := by have := (Finset.mem_Icc.mp (hSsub hpS)).1; omega
  have hr2 : r ≠ 2 := by have := (Finset.mem_Icc.mp (hSsub hrS)).1; omega
  have hp_seed : p ∣ 2 ^ a + 1 := (dvd_mul_right p r).trans hpr
  have hr_seed : r ∣ 2 ^ a + 1 := (dvd_mul_left r p).trans hpr
  obtain ⟨_, _, ho_le, _, ho_pm1, h2k_pm1⟩ := orderOf_two_mod_seed hp hp2 (by omega) hp_seed
  obtain ⟨_, _, _, _, _, h2k_rm1⟩ := orderOf_two_mod_seed hr hr2 (by omega) hr_seed
  by_cases hprim : orderOf (2 : ZMod p) = 2 * a
  · exact (hB1 p r hpS hrS hplt hpr hno_p hno_r hprim (hprim ▸ ho_pm1)
      (primitive_not_dvd_smaller hp hp2 hprim) h2k_rm1).trans (le_max_left _ _)
  · have hlt : orderOf (2 : ZMod p) < 2 * a := lt_of_le_of_ne ho_le hprim
    exact (hB2 p r hpS hrS hplt hpr hno_p hno_r hlt h2k_pm1 h2k_rm1
      (imprimitive_odd_quotient_witness hp hp2 (by omega) hp_seed hlt)).trans (le_max_right _ _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3.H3 := by
  intro h1 h2 c hc hpow
  obtain ⟨B1, hB1⟩ := h1 c hc hpow
  obtain ⟨B2, hB2⟩ := h2 c hc hpow
  refine ⟨max B1 B2, ?_⟩
  intro a S b u ha hS4 hSsub hS hbal h4a p r _ _ hpr hpS hrS hne
  have hno_p := support_seed_no_incoming (by omega : 0 < a) hc hS hbal hpS ((dvd_mul_right p r).trans hpr)
  have hno_r := support_seed_no_incoming (by omega : 0 < a) hc hS hbal hrS ((dvd_mul_left r p).trans hpr)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left (le_of_lt hlt)]
    exact ordered_pair_bound ha hSsub hS
      (hB1 a S ha hS4 hSsub hS hbal h4a) (hB2 a S ha hS4 hSsub hS hbal h4a)
      hpS hrS hlt hpr hno_p hno_r
  · rw [min_eq_right (le_of_lt hgt)]
    have hrp : r * p ∣ 2 ^ a + 1 := by rwa [mul_comm]
    exact ordered_pair_bound ha hSsub hS
      (hB1 a S ha hS4 hSsub hS hbal h4a) (hB2 a S ha hS4 hSsub hS hbal h4a)
      hrS hpS hgt hrp hno_r hno_p

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3
