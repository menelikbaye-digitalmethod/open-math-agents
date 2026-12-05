import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Odd-Part Trichotomy for Pure Binary Cunningham Descendants

Classifies each pure binary Cunningham descendant `p` in `S` (where some `r` in `S` satisfies
`2p <= r + 1` and `ordCompl[2] (r + 1) = p`) by the odd part `ordCompl[2] (p + 1)`:
1. `H1`: core-coupled descendants where `p + 1` is not coprime to `c` (provably bounded by the
   prime-power exponent of `c`).
2. `H2`: Mersenne-anchored descendants with `ordCompl[2] (p + 1) = 1`.
3. `H3`: chain-interior descendants with `Nat.Coprime (p + 1) c` and a smaller prime `t` in `S`
   dividing `p + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-- Every odd prime `p` in `S` either shares a factor with `c` in `p + 1`, is a Mersenne prime,
or has a smaller prime `t` in `S` dividing `p + 1`. -/
theorem binary_descendant_trichotomy {a c : ℕ} {S : Finset ℕ}
    (hSsub : S ⊆ Finset.Icc 3 (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)))
    (hSprime : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p)
    {p : ℕ} (hpS : p ∈ S) :
    ¬ Nat.Coprime (p + 1) c ∨ ordCompl[2] (p + 1) = 1 ∨
      (Nat.Coprime (p + 1) c ∧ ∃ t ∈ S, t < p ∧ t ∣ p + 1) := by
  by_cases hcop : Nat.Coprime (p + 1) c
  · by_cases hoc1 : ordCompl[2] (p + 1) = 1
    · exact Or.inr (Or.inl hoc1)
    · right
      right
      refine ⟨hcop, ?_⟩
      have hpp : p.Prime := (hSprime p hpS).1
      have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hSsub hpS)).1
      have hp2 : p ≠ 2 := by omega
      have hpmod : p % 2 = 1 := hpp.eq_two_or_odd.resolve_left hp2
      have h2_dvd : 2 ∣ p + 1 := by omega
      have hfac : 2 ^ (p + 1).factorization 2 * ordCompl[2] (p + 1) = p + 1 :=
        Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
      have hoc_ne0 : ordCompl[2] (p + 1) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hfac
        omega
      set t := (ordCompl[2] (p + 1)).minFac
      have ht_prime : t.Prime := Nat.minFac_prime hoc1
      have ht_dvd_oc : t ∣ ordCompl[2] (p + 1) := Nat.minFac_dvd (ordCompl[2] (p + 1))
      have ht_dvd_p1 : t ∣ p + 1 := ht_dvd_oc.trans ⟨2 ^ (p + 1).factorization 2, by
        rw [mul_comm, hfac]⟩
      have hndvd2 : ¬ 2 ∣ ordCompl[2] (p + 1) :=
        Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p)
      have ht_ne2 : t ≠ 2 := by
        intro h
        rw [h] at ht_dvd_oc
        exact hndvd2 ht_dvd_oc
      have hcop_2t : Nat.Coprime 2 t :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          ht_ne2 (((Nat.dvd_prime ht_prime).mp h).resolve_left (by norm_num)).symm
      have h2t_dvd : 2 * t ∣ p + 1 := hcop_2t.mul_dvd_of_dvd_of_dvd h2_dvd ht_dvd_p1
      have h2t_le : 2 * t ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h2t_dvd
      have ht_lt_p : t < p := by omega
      have ht_dvd_prod1 : t ∣ ∏ x ∈ S, (1 + x) := by
        have h1p : t ∣ 1 + p := by simpa [add_comm] using ht_dvd_p1
        exact h1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hpS)
      have ht_dvd_rhs : t ∣ (2 * (2 ^ a * c)) * ∏ x ∈ S, x := by
        rw [← heq]
        exact dvd_mul_of_dvd_right ht_dvd_prod1 _
      have ht_ndvd_c : ¬ t ∣ c := by
        intro htc
        have hd : t ∣ Nat.gcd (p + 1) c := Nat.dvd_gcd ht_dvd_p1 htc
        rw [hcop.gcd_eq_one] at hd
        exact ht_prime.ne_one (Nat.dvd_one.mp hd)
      have ht_ndvd_2a : ¬ t ∣ 2 ^ a := by
        intro h
        rcases (Nat.dvd_prime Nat.prime_two).mp (ht_prime.dvd_of_dvd_pow h) with h1 | h2
        · exact ht_prime.ne_one h1
        · exact ht_ne2 h2
      have ht_ndvd_2 : ¬ t ∣ 2 := by
        intro h
        rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
        · exact ht_prime.ne_one h1
        · exact ht_ne2 h2
      have ht_dvd_prodS : t ∣ ∏ x ∈ S, x := by
        rcases ht_prime.dvd_mul.mp ht_dvd_rhs with hleft | hright
        · rcases ht_prime.dvd_mul.mp hleft with h2 | h2ac
          · exact absurd h2 ht_ndvd_2
          · rcases ht_prime.dvd_mul.mp h2ac with h2a | hc
            · exact absurd h2a ht_ndvd_2a
            · exact absurd hc ht_ndvd_c
        · exact hright
      obtain ⟨x, hxS, htx⟩ := (ht_prime.prime.dvd_finsetProd_iff id).mp ht_dvd_prodS
      have hxp : x.Prime := (hSprime x hxS).1
      have htx_eq : t = x := ((Nat.dvd_prime hxp).mp htx).resolve_left ht_prime.ne_one
      exact ⟨t, htx_eq ▸ hxS, ht_lt_p, ht_dvd_p1⟩
  · exact Or.inl hcop

/-- Core-coupled binary descendants (`H1`): `p + 1` shares a factor with `c`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ M1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ¬ Nat.Coprime (p + 1) c ∧
        ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)).card ≤ M1

/-- Mersenne-anchored binary descendants (`H2`): `ordCompl[2] (p + 1) = 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ordCompl[2] (p + 1) = 1 ∧
        ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)).card ≤ M2

/-- Chain-interior binary descendants (`H3`): `p + 1` is coprime to `c` and divisible by some smaller `t` in `S`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 → 25 ≤ c →
    ∃ M3 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      (S.filter (fun p => Nat.Coprime (p + 1) c ∧
        (∃ t ∈ S, t < p ∧ t ∣ p + 1) ∧
        ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)).card ≤ M3

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_card hc9 hc25
  obtain ⟨M1, hM1⟩ := h1 c hc_odd hc_pow hc_card hc9 hc25
  obtain ⟨M2, hM2⟩ := h2 c hc_odd hc_pow hc_card hc9 hc25
  obtain ⟨M3, hM3⟩ := h3 c hc_odd hc_pow hc_card hc9 hc25
  refine ⟨M1 + M2 + M3, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq hbal
  set D := S.filter (fun p => ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)
  set D1 := S.filter (fun p => ¬ Nat.Coprime (p + 1) c ∧
    ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)
  set D2 := S.filter (fun p => ordCompl[2] (p + 1) = 1 ∧
    ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)
  set D3 := S.filter (fun p => Nat.Coprime (p + 1) c ∧
    (∃ t ∈ S, t < p ∧ t ∣ p + 1) ∧
    ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)
  have hsub : D ⊆ D1 ∪ D2 ∪ D3 := by
    intro p hp
    obtain ⟨hpS, hbin⟩ := Finset.mem_filter.mp hp
    rcases binary_descendant_trichotomy hSsub hSprime heq hpS with hnc | hmers | ⟨hcop, hex⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hnc, hbin⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, hmers, hbin⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, hcop, hex, hbin⟩)
  have h1c := hM1 a S ha5 hS4 hSsub hSprime heq hbal
  have h2c := hM2 a S ha5 hS4 hSsub hSprime heq hbal
  have h3c := hM3 a S ha5 hS4 hSsub hSprime heq hbal
  calc D.card
      ≤ (D1 ∪ D2 ∪ D3).card := Finset.card_le_card hsub
    _ ≤ (D1 ∪ D2).card + D3.card := Finset.card_union_le (D1 ∪ D2) D3
    _ ≤ D1.card + D2.card + D3.card := add_le_add (Finset.card_union_le D1 D2) le_rfl
    _ ≤ M1 + M2 + M3 := add_le_add (add_le_add h1c h2c) h3c

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
