import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1
import Mathlib

/-!
# External-Supplier versus Pure-S-Supplier Dichotomy (`R1`) for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1`

Eliminates `q = 3` unconditionally via `max 3 (max Q1 Q2)`, upgrades `q ∣ p + 1` to
`2 * q ∣ p + 1`, and splits repeated odd primes `q >= 5` into:
- `H1`: `q` divides an external unitary factor `2 ^ v_2(n) + 1` or `1 + r ^ v_r(n)` (`r in R`).
- `H2`: purely `S`-supplied `q`, forcing `n.factorization q = sum_{p in S, q | p + 1} (p + 1).factorization q`
  and either a single `p in S` with `2 * q ^ (n.factorization q) ∣ p + 1` and `2 * q ^ 2 <= p + 1`,
  or two ordered suppliers `p1 < p2` in `S` with `2 * q ∣ p1 + 1`, `2 * q ∣ p2 + 1`, and `4 * q <= p2 + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1

/-- External-supplier prime bound (`H1`): `q >= 5` dividing `2 ^ v_2(n) + 1` or some `1 + r ^ v_r(n)` (`r in R`) satisfies `q <= Q1`. -/
def H1 : Prop :=
  ∃ Q1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      (∃ p ∈ S, 2 * q ∣ p + 1) →
      (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)) → q ≤ Q1

/-- Purely `S`-supplied prime bound (`H2`): valuation saturation plus single-quadratic or double-supplier dichotomy bounds `q <= Q2`. -/
def H2 : Prop :=
  ∃ Q2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q →
      ((∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1) ∨
        (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)) → q ≤ Q2

/-- Combines the `q = 3` guard, the external-supplier bound `Q1`, and the purely `S`-supplied bound `Q2`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1.H1 := by
  rintro ⟨Q1, hQ1⟩ ⟨Q2, hQ2⟩
  refine ⟨max 3 (max Q1 Q2), fun n hn => ?_⟩
  dsimp only
  intro hS4 q hqR hqfac ⟨p, hpS, _, hq_dvd_p1⟩
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hqR
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  by_cases hq5 : q < 5
  · have hq2le := hqp.two_le
    have hq_odd := hqp.eq_two_or_odd.resolve_left hq2
    have hq3 : q ≤ 3 := by omega
    exact hq3.trans (le_max_left 3 _)
  · have hq5ge : 5 ≤ q := by omega
    obtain ⟨hp_pf, hp2, _⟩ := Finset.mem_filter.mp hpS
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have h2_dvd_p1 : 2 ∣ p + 1 := by
      have hp_odd := hpp.eq_two_or_odd.resolve_left hp2
      omega
    have hcop2q : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hq2 (((Nat.dvd_prime hqp).mp h).resolve_left (by decide)).symm
    have h2q_dvd_p1 : 2 * q ∣ p + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hq_dvd_p1
    by_cases hext : q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)
    · have hq_le := hQ1 n hn hS4 q hqR hq5ge hqfac ⟨p, hpS, h2q_dvd_p1⟩ hext
      exact hq_le.trans ((le_max_left Q1 Q2).trans (le_max_right 3 _))
    · have hne2 : ¬ q ∣ 2 ^ (n.factorization 2) + 1 := fun h => hext (Or.inl h)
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
      have hsub_pf : S.filter (fun s => q ∣ s + 1) ⊆ n.primeFactors :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hsum_eq : n.factorization q =
          ∑ s ∈ S.filter (fun s => q ∣ s + 1), (s + 1).factorization q := by
        rw [← hfac_2n, ← hprod_udiv, hfac_prod]
        symm
        calc
          ∑ s ∈ S.filter (fun s => q ∣ s + 1), (s + 1).factorization q
              = ∑ s ∈ S.filter (fun s => q ∣ s + 1), (1 + s ^ n.factorization s).factorization q := by
                refine Finset.sum_congr rfl fun s hs => ?_
                have hsfac : n.factorization s = 1 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.2
                rw [hsfac, pow_one, add_comm 1 s]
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
      have hcard_pos : 1 ≤ (S.filter (fun s => q ∣ s + 1)).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hq_dvd_p1⟩⟩
      have hdisj : (∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1) ∨
          (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) := by
        by_cases hcard1 : (S.filter (fun s => q ∣ s + 1)).card = 1
        · left
          have hfac_eq : n.factorization q = (p + 1).factorization q := by
            rw [hsum_eq]
            refine Finset.sum_eq_single p (fun s hs hne => ?_) (fun hnp => ?_)
            · exact absurd (Finset.card_le_one.mp (le_of_eq hcard1) s hs p
                (Finset.mem_filter.mpr ⟨hpS, hq_dvd_p1⟩)) hne
            · exact absurd (Finset.mem_filter.mpr ⟨hpS, hq_dvd_p1⟩) hnp
          have hqpow_dvd_p1 : q ^ n.factorization q ∣ p + 1 :=
            (hqp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr (le_of_eq hfac_eq)
          have h2qpow_dvd_p1 : 2 * q ^ n.factorization q ∣ p + 1 :=
            (hcop2q.pow_right _).mul_dvd_of_dvd_of_dvd h2_dvd_p1 hqpow_dvd_p1
          have hle_p1 : 2 * q ^ n.factorization q ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h2qpow_dvd_p1
          have hpow_le : q ^ 2 ≤ q ^ n.factorization q := Nat.pow_le_pow_right hqp.pos hqfac
          exact ⟨p, hpS, h2qpow_dvd_p1, by nlinarith⟩
        · right
          have hcard2 : 2 ≤ (S.filter (fun s => q ∣ s + 1)).card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hcard2)
          obtain ⟨haS, ha_dvd⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbS, hb_dvd⟩ := Finset.mem_filter.mp hb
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
      have hq_le := hQ2 n hn hS4 q hqR hq5ge hqfac hsum_eq hdisj
      exact hq_le.trans ((le_max_right Q1 Q2).trans (le_max_right 3 _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1
