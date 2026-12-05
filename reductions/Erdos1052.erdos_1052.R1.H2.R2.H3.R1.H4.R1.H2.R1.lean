import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R1

/-!
# Fermat-seed `2`-adic order bound and pure-Fermat vs cyclotomic-cofactor dichotomy (`Erdos1052.erdos_1052.R1.H2.R2.H3.R1.H4.R1.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R1.H2` (`4 ∣ a` branch with non-squarefree odd
part) into two hypotheses `H1` and `H2` by decomposing `a = 2 ^ s * u` (`s = padicValNat 2 a ≥ 2`,
`Odd u`) and proving unconditionally inside `main`:

1. **Exact split unitary balance**:
   `(1 + 2 ^ a) * (∏ q ∈ R, (1 + q ^ e_q)) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * (∏ q ∈ R, q ^ e_q) * (∏ p ∈ S, p)`.
2. **Lucas-Fermat `2`-adic order theorem on `2 ^ (2 ^ s) + 1`**:
   Every prime divisor `q ∣ 2 ^ (2 ^ s) + 1` has `orderOf (2 : ZMod q) = 2 ^ (s + 1)`, forcing
   `2 ^ (s + 1) ∣ q - 1` (`2 ^ (s + 1) + 1 ≤ q`) and `q ∈ S ∪ R`.
3. **Pure-Fermat (`u = 1`) vs odd-cofactor (`3 ≤ u`) cyclotomic resultant dichotomy**:
   - `H1` (`a = 2 ^ s`, `u = 1`): every prime divisor `q ∣ 2 ^ a + 1` satisfies `2 * a ∣ q - 1`
     (`2 * a + 1 ≤ q`).
   - `H2` (`a = 2 ^ s * u`, `Odd u`, `3 ≤ u`, hence `12 ≤ a`): `2 ^ a + 1 = (2 ^ (2 ^ s) + 1) * Q`
     with `1 < Q` and the exact cyclotomic resultant congruence `Q ≡ u [MOD 2 ^ (2 ^ s) + 1]`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

lemma odd_split (n : ℕ) :
    n.primeFactors.erase 2 =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
        n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  simp only [mem_erase, mem_union, mem_filter]
  tauto

lemma odd_disj (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
  rw [disjoint_filter]
  intro p _ h1 h2
  exact h2.2 h1.2

lemma prod_odd_split {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors.erase 2, f p =
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [odd_split n, prod_union (odd_disj n), mul_comm]

lemma prod_S_pow (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma prod_S_one_add (n : ℕ) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
  prod_congr rfl (fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one])

lemma two_mem_pf {n : ℕ} (hn0 : n ≠ 0) (ha : 1 ≤ padicValNat 2 n) : 2 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn0⟩
  by_contra h
  rw [padicValNat.eq_zero_of_not_dvd h] at ha
  omega

lemma split_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (1 + 2 ^ padicValNat 2 n) *
      (∏ q ∈ R, (1 + q ^ n.factorization q)) *
      (∏ p ∈ S, (1 + p)) =
    2 ^ (padicValNat 2 n + 1) *
      (∏ q ∈ R, q ^ n.factorization q) *
      (∏ p ∈ S, p) := by
  dsimp only
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 := two_mem_pf hn0 ha
  have hbal := prod_eq_two_mul hn
  have hself := prod_primeFactors_pow_self hn0
  rw [← mul_prod_erase _ _ h2, prod_odd_split, prod_S_one_add,
    Nat.factorization_def n Nat.prime_two] at hbal
  rw [← mul_prod_erase _ _ h2, prod_odd_split, prod_S_pow,
    Nat.factorization_def n Nat.prime_two] at hself
  have hrhs : 2 * n =
      2 ^ (padicValNat 2 n + 1) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          q ^ n.factorization q) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
    conv_lhs => rw [← hself]
    rw [pow_succ]
    ring
  calc
    (1 + 2 ^ padicValNat 2 n) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
      (1 + 2 ^ padicValNat 2 n) *
        ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
          (1 + q ^ n.factorization q)) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))) := by
      ring
    _ = 2 * n := hbal
    _ = _ := hrhs

lemma fermat_prime_order_dvd {s q : ℕ} (hq : q.Prime) (hd : q ∣ 2 ^ (2 ^ s) + 1) :
    2 ^ (s + 1) ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 (by positivity)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hd
    omega
  have hz : (2 : ZMod q) ^ (2 ^ s) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ s) + 1) q).mpr hd
    push_cast at h0
    linear_combination h0
  have hne1 : (2 : ZMod q) ^ (2 ^ s) ≠ 1 := by
    rw [hz]
    intro heq
    have h20 : (2 : ZMod q) = 0 := by linear_combination -heq
    have hdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h20)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd2)
  have hpow1 : (2 : ZMod q) ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hz]
    ring
  have hord : orderOf (2 : ZMod q) = 2 ^ (s + 1) := orderOf_eq_prime_pow hne1 hpow1
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdvd2)
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one h2ne0

lemma odd_pow_quot_mod (z k : ℕ) (hz : 1 ≤ z) :
    ∃ Q : ℕ, 1 ≤ Q ∧ z ^ (2 * k + 1) + 1 = (z + 1) * Q ∧ Q ≡ 2 * k + 1 [MOD z + 1] := by
  induction k with
  | zero =>
    exact ⟨1, le_rfl, by ring, Nat.ModEq.refl 1⟩
  | succ k ih =>
    obtain ⟨Q, hQ1, heq, hmod⟩ := ih
    have hzQ1 : 1 ≤ z * Q := Nat.mul_pos (by omega) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, z * Q = m + 1 := ⟨z * Q - 1, by omega⟩
    let Q' := z * m + 1
    refine ⟨Q', by omega, ?_, ?_⟩
    · have hstep : (z + 1) * Q' + z ^ 2 = z ^ (2 * (k + 1) + 1) + 1 + z ^ 2 := by
        calc
          (z + 1) * Q' + z ^ 2 = (z + 1) * (z * m + 1) + z ^ 2 := rfl
          _ = (z + 1) * z * (m + 1) + 1 := by ring
          _ = (z + 1) * z * (z * Q) + 1 := by rw [← hm]
          _ = z ^ 2 * ((z + 1) * Q) + 1 := by ring
          _ = z ^ 2 * (z ^ (2 * k + 1) + 1) + 1 := by rw [← heq]
          _ = z ^ (2 * k + 1 + 2) + 1 + z ^ 2 := by rw [pow_add]; ring
          _ = z ^ (2 * (k + 1) + 1) + 1 + z ^ 2 := by ring
      linarith
    · have hrel : Q' + (z + 1) * Q = (z + 1) * m + (Q + 2) := by
        dsimp [Q']
        calc
          z * m + 1 + (z + 1) * Q = z * m + 1 + (z * Q + Q) := by ring
          _ = z * m + 1 + ((m + 1) + Q) := by rw [hm]
          _ = (z + 1) * m + (Q + 2) := by ring
      have hc1 : Q' + (z + 1) * Q ≡ Q' [MOD z + 1] := by
        simpa using Nat.ModEq.add_left Q' (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (z + 1) Q))
      have hc2 : (z + 1) * m + (Q + 2) ≡ Q + 2 [MOD z + 1] := by
        simpa using Nat.ModEq.add_right (Q + 2) (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (z + 1) m))
      have hc3 : Q' ≡ Q + 2 [MOD z + 1] :=
        hc1.symm.trans (( Nat.ModEq.refl _ |>.trans (by rw [hrel]) ).trans hc2)
      exact hc3.trans ((hmod.add_right 2).trans (by rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring]))

/-- Pure-Fermat exponent branch (`padicValNat 2 n = 2 ^ s`, `2 ≤ s`): every prime divisor `q` of
`2 ^ a + 1` satisfies `2 * a ∣ q - 1` (`2 * a + 1 ≤ q`), with exact split unitary balance. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let s := padicValNat 2 (padicValNat 2 n)
    2 ≤ s → padicValNat 2 n = 2 ^ s →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 →
      q % 8 = 1 ∧ 2 * padicValNat 2 n ∣ q - 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    padicValNat 2 n ≤ A

/-- Composite `0 mod 4` exponent branch (`padicValNat 2 n = 2 ^ s * u`, `2 ≤ s`, `Odd u`, `3 ≤ u`,
`12 ≤ a`): `2 ^ a + 1 = (2 ^ (2 ^ s) + 1) * Q` with `1 < Q`, `Q ≡ u [MOD 2 ^ (2 ^ s) + 1]`, and
`2 ^ (s + 1) ∣ q - 1` for every prime `q ∣ 2 ^ (2 ^ s) + 1`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let s := padicValNat 2 (padicValNat 2 n)
    let u := padicValNat 2 n / 2 ^ s
    2 ≤ s → Odd u → 3 ≤ u → 12 ≤ padicValNat 2 n → padicValNat 2 n = 2 ^ s * u →
    (∃ Q : ℕ, 1 < Q ∧ 2 ^ padicValNat 2 n + 1 = (2 ^ (2 ^ s) + 1) * Q ∧
      Q ≡ u [MOD 2 ^ (2 ^ s) + 1]) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ (2 ^ s) + 1 → 2 ^ (s + 1) ∣ q - 1) →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (1 + 2 ^ padicValNat 2 n) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (padicValNat 2 n + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n hn _ha_pos _hseed_dvd hnsq ha1 h4a hnot3 hnot5 hq8 hrep ha4 hcnt hodd_dvd hcross => ?_⟩
  set a := padicValNat 2 n
  set s := padicValNat 2 a
  set u := a / 2 ^ s
  have ha_ne0 : a ≠ 0 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hs2 : 2 ≤ s := by
    have h22 : 2 ^ 2 ∣ a := by simpa using h4a
    exact (padicValNat_dvd_iff_le ha_ne0).mp h22
  have h2s_dvd : 2 ^ s ∣ a := pow_padicValNat_dvd
  have ha_eq : a = 2 ^ s * u := (Nat.mul_div_cancel' h2s_dvd).symm
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun hu0 => by rw [hu0, mul_zero] at ha_eq; omega)
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2u : 2 ∣ u := by omega
    obtain ⟨m, hm⟩ := h2u
    have h2s1 : 2 ^ (s + 1) ∣ a := ⟨m, by rw [ha_eq, hm]; ring⟩
    have hle := (padicValNat_dvd_iff_le ha_ne0).mp h2s1
    change s + 1 ≤ s at hle
    omega
  have hsbal := split_balance hn ha1
  by_cases hu1 : u = 1
  · have ha_pow : padicValNat 2 n = 2 ^ s := by
      change a = 2 ^ s
      rw [ha_eq, hu1, mul_one]
    refine (h1 n hn hnsq hs2 ha_pow hnot3 hnot5 (fun q hqp hqd => ⟨hq8 q hqp hqd, ?_⟩)
      hrep hcnt hodd_dvd hsbal hcross).trans (le_max_left _ _)
    have hd' : q ∣ 2 ^ (2 ^ s) + 1 := ha_pow ▸ hqd
    have hord := fermat_prime_order_dvd hqp hd'
    rwa [pow_succ, mul_comm, ← ha_pow] at hord
  · have hu3 : 3 ≤ u := by
      obtain ⟨k, hk⟩ := hu_odd
      omega
    have ha12 : 12 ≤ padicValNat 2 n := by
      change 12 ≤ a
      have h4le : 4 ≤ 2 ^ s :=
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs2
      nlinarith
    obtain ⟨k, hk⟩ := hu_odd
    have hk1 : 1 ≤ k := by omega
    obtain ⟨Q, hQ1, hQeq, hQmod⟩ := odd_pow_quot_mod (2 ^ (2 ^ s)) k Nat.one_le_two_pow
    have hpow_eq : 2 ^ padicValNat 2 n + 1 = (2 ^ (2 ^ s) + 1) * Q := by
      change 2 ^ a + 1 = (2 ^ (2 ^ s) + 1) * Q
      rw [ha_eq, hk, pow_mul, hQeq]
    have hQ_gt1 : 1 < Q := by
      by_contra hQle1
      have hQeq1 : Q = 1 := by omega
      rw [hQeq1, mul_one] at hpow_eq
      have heq_pow : 2 ^ a = 2 ^ (2 ^ s) := by
        change 2 ^ a + 1 = 2 ^ (2 ^ s) + 1 at hpow_eq
        omega
      have ha_eq_2s : a = 2 ^ s := Nat.pow_right_injective (by decide : 1 < 2) heq_pow
      have : 2 ^ s * u = 2 ^ s * 1 := by rw [← ha_eq, ha_eq_2s, mul_one]
      have : u = 1 := Nat.eq_of_mul_eq_mul_left (by positivity) this
      exact hu1 this
    have hQmod_u : Q ≡ u [MOD 2 ^ (2 ^ s) + 1] := by rwa [← hk] at hQmod
    exact (h2 n hn hnsq hs2 ⟨k, hk⟩ hu3 ha12 ha_eq ⟨Q, hQ_gt1, hpow_eq, hQmod_u⟩
      (fun q hqp hqd => fermat_prime_order_dvd hqp hqd) hnot3 hnot5 hq8
      hrep hcnt hodd_dvd hsbal hcross).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R1_H2_R1
