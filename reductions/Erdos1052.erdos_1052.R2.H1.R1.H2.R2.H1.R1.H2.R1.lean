import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1
import Mathlib

/-!
# Multi-Supplier External-Supplier versus Valuation-Saturation Decomposition (`R1`) for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2`

For repeated odd primes `q >= 5` dividing `p + 1` for at least two simple odd primes `p in S`:
1. Extracts two distinct suppliers `p1 < p2` in `S` with `2 * q ∣ p1 + 1`, `2 * q ∣ p2 + 1`, and
   `4 * q <= p2 + 1`.
2. Splits according to whether `q` has an external unitary factor `2 ^ v_2(n) + 1` or
   `1 + r ^ v_r(n)` (`r in R`) (`H1`), versus the purely `S`-supplied case (`H2`), where unitary
   perfect balance forces `n.factorization q = sum_{p in S, q | p + 1} (p + 1).factorization q`
   and `(S.filter (fun p => q ∣ p + 1)).card <= n.factorization q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1

/-- External-supplier multi-`S` branch (`H1`): `q` has two ordered suppliers in `S` and divides `2 ^ (n.factorization 2) + 1` or some `1 + r ^ (n.factorization r)`. -/
def H1 : Prop :=
  ∃ K2a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
      (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)))).card ≤ K2a

/-- Purely `S`-supplied multi-`S` branch (`H2`): `q` saturates its valuation inside `S` with `(S.filter (fun p => q ∣ p + 1)).card <= n.factorization q`. -/
def H2 : Prop :=
  ∃ K2b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q ∧
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q ∧
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)).card ≤ K2b

/-- Combines the external-supplier multi-`S` bound with the pure `S`-valuation-saturation bound. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1.H2 := by
  rintro ⟨K2a, hK2a⟩ ⟨K2b, hK2b⟩
  refine ⟨K2a + K2b, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧ ∃ p ∈ S, 2 * q ≤ p + 1 ∧ q ∣ p + 1)
  set T1 := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) ∧
    (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)))
  set T2 := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q ∧
    n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q ∧
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)
  have hsub : T ⊆ T1 ∪ T2 := by
    intro q hq
    obtain ⟨hqR, hq5, hqfac, hcard2, _, _, _, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hqR
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    have hcop2q : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hq2 (((Nat.dvd_prime hqp).mp h).resolve_left (by decide)).symm
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hcard2)
    obtain ⟨haS, ha_dvd⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbS, hb_dvd⟩ := Finset.mem_filter.mp hb
    have hpair : ∃ p₁ ∈ S, ∃ p₂ ∈ S,
        p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1 := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · obtain ⟨ha_pf, ha2, _⟩ := Finset.mem_filter.mp haS
        obtain ⟨hb_pf, hb2, _⟩ := Finset.mem_filter.mp hbS
        have hap : a.Prime := Nat.prime_of_mem_primeFactors ha_pf
        have hbp : b.Prime := Nat.prime_of_mem_primeFactors hb_pf
        have h2a : 2 ∣ a + 1 := by have := hap.eq_two_or_odd.resolve_left ha2; omega
        have h2b : 2 ∣ b + 1 := by have := hbp.eq_two_or_odd.resolve_left hb2; omega
        have h2qa : 2 * q ∣ a + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2a ha_dvd
        have h2qb : 2 * q ∣ b + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2b hb_dvd
        have hle_a : 2 * q ≤ a + 1 := Nat.le_of_dvd (Nat.succ_pos a) h2qa
        rcases h2qb with ⟨m, hm⟩
        have hm2 : 2 ≤ m := by
          by_contra hm1
          have : m ≤ 1 := by omega
          nlinarith
        exact ⟨a, haS, b, hbS, hlt, h2qa, ⟨m, hm⟩, by nlinarith⟩
      · obtain ⟨ha_pf, ha2, _⟩ := Finset.mem_filter.mp haS
        obtain ⟨hb_pf, hb2, _⟩ := Finset.mem_filter.mp hbS
        have hap : a.Prime := Nat.prime_of_mem_primeFactors ha_pf
        have hbp : b.Prime := Nat.prime_of_mem_primeFactors hb_pf
        have h2a : 2 ∣ a + 1 := by have := hap.eq_two_or_odd.resolve_left ha2; omega
        have h2b : 2 ∣ b + 1 := by have := hbp.eq_two_or_odd.resolve_left hb2; omega
        have h2qa : 2 * q ∣ a + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2a ha_dvd
        have h2qb : 2 * q ∣ b + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2b hb_dvd
        have hle_b : 2 * q ≤ b + 1 := Nat.le_of_dvd (Nat.succ_pos b) h2qb
        rcases h2qa with ⟨m, hm⟩
        have hm2 : 2 ≤ m := by
          by_contra hm1
          have : m ≤ 1 := by omega
          nlinarith
        exact ⟨b, hbS, a, haS, hlt, h2qb, ⟨m, hm⟩, by nlinarith⟩
    by_cases hext : q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hqR, hq5, hqfac, hcard2, hpair, hext⟩)
    · refine Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqR, hq5, hqfac, hcard2, ?_⟩)
      have hne2 : ¬ q ∣ 2 ^ (n.factorization 2) + 1 := fun h => hext (Or.inl h)
      have hneR : ∀ r ∈ R, ¬ q ∣ 1 + r ^ (n.factorization r) := fun r hr h => hext (Or.inr ⟨r, hr, h⟩)
      obtain ⟨hn_pos, hsum_udiv⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
      have hprod_udiv : ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) = 2 * n := by
        rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn_pos.ne']
        exact hsum_udiv
      have hfac_2n : (2 * n).factorization q = n.factorization q := by
        rw [Nat.factorization_mul (by decide) hn_pos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h => hq2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hqp.ne_one)),
          zero_add]
      have hfac_prod : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)).factorization q =
          ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization q := by
        rw [Nat.factorization_prod (fun x _ => by positivity), Finsupp.finsetSum_apply]
      have hsub_pf : S.filter (fun p => q ∣ p + 1) ⊆ n.primeFactors :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hsum_eq : n.factorization q =
          ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q := by
        rw [← hfac_2n, ← hprod_udiv, hfac_prod]
        symm
        calc
          ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q
              = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (1 + p ^ n.factorization p).factorization q := by
                refine Finset.sum_congr rfl fun p hp => ?_
                have hpfac : n.factorization p = 1 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
                rw [hpfac, pow_one, add_comm 1 p]
          _ = ∑ x ∈ n.primeFactors, (1 + x ^ n.factorization x).factorization q := by
                refine Finset.sum_subset hsub_pf fun x hx hnot => ?_
                refine Nat.factorization_eq_zero_of_not_dvd fun hqx => hnot ?_
                by_cases hx2 : x = 2
                · subst hx2
                  rw [add_comm 1 (2 ^ n.factorization 2)] at hqx
                  exact absurd hqx hne2
                · by_cases hxfac : n.factorization x = 1
                  · have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, hx2, hxfac⟩
                    rw [hxfac, pow_one, add_comm 1 x] at hqx
                    exact Finset.mem_filter.mpr ⟨hxS, hqx⟩
                  · have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx, hx2, hxfac⟩
                    exact absurd hqx (hneR x hxR)
      have hcard_le : (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q := by
        rw [hsum_eq]
        calc
          (S.filter (fun p => q ∣ p + 1)).card
              = ∑ _p ∈ S.filter (fun p => q ∣ p + 1), 1 := by simp
          _ ≤ ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact (hqp.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp
                (Finset.mem_filter.mp hp).2
      exact ⟨hcard_le, hsum_eq, hpair⟩
  have h1c : T1.card ≤ K2a := hK2a n hn hS4
  have h2c : T2.card ≤ K2b := hK2b n hn hS4
  calc T.card
      ≤ (T1 ∪ T2).card := Finset.card_le_card hsub
    _ ≤ T1.card + T2.card := Finset.card_union_le T1 T2
    _ ≤ K2a + K2b := add_le_add h1c h2c

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1
