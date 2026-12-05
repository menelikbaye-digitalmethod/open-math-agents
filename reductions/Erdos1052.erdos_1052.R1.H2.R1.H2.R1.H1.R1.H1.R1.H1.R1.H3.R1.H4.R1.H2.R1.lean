import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1

/-! Split by the unique suppliers of 31, 223 and 607. A repeated supplier has
odd exponent at least three. With only exponent-one suppliers, each terminal
has an incoming edge of the form q ∣ p + 1 with p ≥ 2100, and squarefree
predecessor chains can be traced upwards until they reach the seed or a repeated component. -/

open scoped BigOperators

open OMA.Erdos1052HighSeed (odd_supply seed_dyadic_dvd)
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect)

namespace HighSeedSuppliers

theorem odd_exp_of_dvd_add_one {p q e : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    (hd : q ∣ 1 + p ^ e) : Odd e := by
  by_contra h
  have he : Even e := Nat.not_odd_iff_even.mp h
  obtain ⟨k, rfl⟩ := he
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hs : ((p : ZMod q) ^ k) ^ 2 = -1 := by
    rw [pow_two, ← pow_add]
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using hz)
  exact (ZMod.mod_four_ne_three_of_sq_eq_neg_one hs) hq4

theorem terminal_supplier {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hn2 : 2 ∣ n)
    (hdepth : 524288 ∣ padicValNat 2 n) (hqn : q ∣ n)
    (hqcase : q = 31 ∨ q = 223 ∨ q = 607)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ p ∈ S, 2626 ≤ p)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 →
      p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607) :
    ∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ Odd (n.factorization p) ∧
      (1 + p ^ n.factorization p).factorization q = 1 ∧
      ∀ r ∈ n.primeFactors.erase 2, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r := by
  classical
  have hq : q.Prime := by rcases hqcase with rfl | rfl | rfl <;> norm_num
  have hq2 : q ≠ 2 := by omega
  have hq4 : q % 4 = 3 := by omega
  have hs : ¬ q ∣ 2 ^ padicValNat 2 n + 1 := by
    intro hd
    have h := seed_dyadic_dvd hq hq2 (show 2 ≤ 19 by decide) (k := 19) hdepth hd
    change 2097152 ∣ q - 1 at h
    have hlt := Nat.le_of_dvd (show 0 < q - 1 by omega) h
    omega
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have heq := odd_supply hn hn2 hq hq2 hs
  have small_exp {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n)
      (hlt : r < 2100) : n.factorization r = 1 := by
    have hnot : ¬ r ^ 2 ∣ n := by
      intro hd
      have := hfloor r ((hS r).mpr ⟨hr, hr2, hd⟩)
      omega
    have hle : ¬ 2 ≤ n.factorization r := fun h =>
      hnot ((hr.pow_dvd_iff_le_factorization hn0).mpr h)
    have hpos := hr.factorization_pos_of_dvd hn0 hrn
    omega
  have hpos : n.factorization q = 1 := small_exp hq hq2 hqn (by omega)
  rw [hpos] at heq
  have hsome : ∃ p ∈ n.primeFactors.erase 2, q ∣ 1 + p ^ n.factorization p := by
    by_contra! hnone
    simp [Finset.sum_eq_zero (fun p hp => Nat.factorization_eq_zero_of_not_dvd (hnone p hp))] at heq
  obtain ⟨p, hp, hpd⟩ := hsome
  have hodd := odd_exp_of_dvd_add_one hq hq4 hpd
  let P := n.primeFactors.erase 2
  let f := fun r : ℕ => (1 + r ^ n.factorization r).factorization q
  have hsplit : (∑ r ∈ P.erase p, f r) + f p = 1 :=
    (Finset.sum_erase_add P f hp).trans heq
  have hfpos : 0 < f p := hq.factorization_pos_of_dvd (by positivity) hpd
  have hf : f p = 1 := by omega
  have hsum : (∑ r ∈ P.erase p, f r) = 0 := by omega
  refine ⟨p, hp, ?_, hodd, hf, ?_⟩
  · by_contra! hlt
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hpm
    rw [small_exp hpp hp2 hpn hlt, pow_one] at hpd
    rcases hsmall p hpp hpn hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hqcase with rfl | rfl | rfl <;> norm_num at hpd
  · intro r hr hrp hd
    have hrmem : r ∈ P.erase p := Finset.mem_erase.mpr ⟨hrp, hr⟩
    have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hrmem
    have hp' : 0 < f r := hq.factorization_pos_of_dvd (by positivity) hd
    omega

theorem odd_eq_one_of_not_ge_three {e : ℕ} (ho : Odd e) (hlt : ¬ 3 ≤ e) : e = 1 := by
  have := Nat.odd_iff.mp ho
  omega

end HighSeedSuppliers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1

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
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    (∃ k t z : ℕ, 10 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    524288 ∣ padicValNat 2 n →
    (∃ w ∈ S, w ≤ 1077785 ∧ ¬ w ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization w) =
        n.factorization w) →
    padicValNat 2 n + 1 ≤
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1),
        (1 + p ^ n.factorization p).factorization 2) + padicValNat 2 n / 21 →
    (∃ q : ℕ, (q = 31 ∨ q = 223 ∨ q = 607) ∧
      ∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ Odd (n.factorization p) ∧
        3 ≤ n.factorization p ∧ (1 + p ^ n.factorization p).factorization q = 1) →
    padicValNat 2 n ≤ A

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
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    (∃ k t z : ℕ, 10 ≤ k ∧ Odd t ∧ padicValNat 2 n = 2 ^ k * t ∧ z ∈ S ∧
      z % 3 = 2 ∧ z ∣ Nat.fermatNumber k ∧ 2 ^ (k + 2) ∣ z - 1) →
    524288 ∣ padicValNat 2 n →
    (∃ w ∈ S, w ≤ 1077785 ∧ ¬ w ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization w) =
        n.factorization w) →
    padicValNat 2 n + 1 ≤
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1),
        (1 + p ^ n.factorization p).factorization 2) + padicValNat 2 n / 21 →
    (∀ q : ℕ, q = 31 ∨ q = 223 ∨ q = 607 →
      ∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ n.factorization p = 1 ∧
        (1 + p).factorization q = 1 ∧
        ∀ r ∈ n.primeFactors.erase 2, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hsize hadm h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
    h223 h607 ha48 hthick hc2 hc44 hfloor hmin h1024 hF hdepth hw hbudget
  by_cases hr : ∃ q : ℕ, (q = 31 ∨ q = 223 ∨ q = 607) ∧
    ∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ Odd (n.factorization p) ∧
      3 ≤ n.factorization p ∧ (1 + p ^ n.factorization p).factorization q = 1
  · exact (h₁ n hn hsq S hS hsize hadm h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
      h223 h607 ha48 hthick hc2 hc44 hfloor hmin h1024 hF hdepth hw hbudget hr).trans
      (le_max_left _ _)
  · have hn2 : 2 ∣ n := by
      by_contra h
      have he := Nat.factorization_eq_zero_of_not_dvd h
      rw [Nat.factorization_def _ Nat.prime_two] at he
      exact (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 48) ha48)) he
    have hsquarefree : ∀ q : ℕ, q = 31 ∨ q = 223 ∨ q = 607 →
        ∃ p ∈ n.primeFactors.erase 2, 2100 ≤ p ∧ n.factorization p = 1 ∧
          (1 + p).factorization q = 1 ∧
          ∀ r ∈ n.primeFactors.erase 2, r ≠ p → ¬ q ∣ 1 + r ^ n.factorization r := by
      intro q hq
      have hqn : q ∣ n := by rcases hq with rfl | rfl | rfl <;> assumption
      obtain ⟨p, hp, hlarge, hodd, hval, huniq⟩ :=
        HighSeedSuppliers.terminal_supplier hn hn2 hdepth hqn hq hS hfloor hsmall
      have hlt : ¬ 3 ≤ n.factorization p := fun h =>
        hr ⟨q, hq, p, hp, hlarge, hodd, h, hval⟩
      have he := HighSeedSuppliers.odd_eq_one_of_not_ge_three hodd hlt
      exact ⟨p, hp, hlarge, he, by simpa [he] using hval, huniq⟩
    exact (h₂ n hn hsq S hS hsize hadm h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
      h223 h607 ha48 hthick hc2 hc44 hfloor hmin h1024 hF hdepth hw hbudget hsquarefree).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
