import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3

/-!
# Odd prime factors supplied to the primes carrying the dyadic excess

For the primes B congruent to 3 modulo 4 with odd exponent, let M be the
product of their full prime powers and J the product of their component sums.
Write G = gcd(M,J). Even exponents outside B supply no prime of B. For the
remaining external primes q, split q^e+1 into q+1 and (q^e+1)/(q+1).
The parts of these two products supported on B are L and C. We prove
M = G L C. Removing the internal transfers G and the powers of two from J
leaves an odd divisor D of n coprime to M. The component at two lies
outside B, so M ≤ J < 2M. Hence L C ≤ 2^T D < 2 L C, where T is the
sum of v₂(p+1) over B.

On the assigned branch T = |B| + E. The two open estimates concern
the linear factors and the remaining nonlinear cofactors after allowing
for the odd factors leaving B. The cofactor equals 1 at exponent one.

The proof uses @adammcarter’s unitary product identity and congruence for
prime divisors of even-power shifts, @rodolfoquint’s lemma on
odd-exponent valuations in PR #43763, and @krezojh’s
seed/complement valuation observation in desk note #206895.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3.UnitaryParity (odd_power_valuation)

/-- Bound linear receipts relative to the baseline charge and the odd outflow. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1);
    let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1);
    2 ≤ Q.card → Q.card < E →
    let B := n.primeFactors.filter (fun p => p % 4 = 3 ∧ n.factorization p % 2 = 1)
    let A := n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 2 = 1)
    let x := fun p : ℕ => p ^ n.factorization p
    let s := fun p : ℕ => 1 + x p
    let M := ∏ p ∈ B, x p
    let J := ∏ p ∈ B, s p
    let G := M.gcd J
    let L := M.gcd (∏ q ∈ A, (1 + q))
    let D := (ordCompl[2] J) / G
    let W := 2 ^ B.card * D
    L ≤ 2 ^ k * W

/-- Bound the nonlinear cofactor receipts using the allowance left after the linear factors. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → 5 ∈ S →
    let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1);
    let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1);
    2 ≤ Q.card → Q.card < E →
    let B := n.primeFactors.filter (fun p => p % 4 = 3 ∧ n.factorization p % 2 = 1)
    let A := n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 2 = 1)
    let x := fun p : ℕ => p ^ n.factorization p
    let s := fun p : ℕ => 1 + x p
    let M := ∏ p ∈ B, x p
    let J := ∏ p ∈ B, s p
    let G := M.gcd J
    let L := M.gcd (∏ q ∈ A, (1 + q))
    let C := M.gcd (∏ q ∈ A, (s q / (1 + q)))
    let D := (ordCompl[2] J) / G
    let W := 2 ^ B.card * D
    min L W * C ≤ 2 ^ k * W

/-- The full receiver mass factors into the internal, linear, and nonlinear
receipts. With D the odd outflow, the bounds differ by a factor of two. -/
theorem odd_component_transfers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he : Even (n.factorization 2)) :
    let B := n.primeFactors.filter (fun p => p % 4 = 3 ∧ n.factorization p % 2 = 1)
    let A := n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 2 = 1)
    let x := fun p : ℕ => p ^ n.factorization p
    let s := fun p : ℕ => 1 + x p
    let M := ∏ p ∈ B, x p
    let J := ∏ p ∈ B, s p
    let G := M.gcd J
    let L := M.gcd (∏ q ∈ A, (1 + q))
    let C := M.gcd (∏ q ∈ A, (s q / (1 + q)))
    let T := ∑ p ∈ B, padicValNat 2 (p + 1)
    let D := (ordCompl[2] J) / G
    M = G * (L * C) ∧ Odd D ∧ M.Coprime D ∧ D ∣ n ∧ 0 < D ∧ 0 < C ∧
      L * C ≤ 2 ^ T * D ∧ 2 ^ T * D < 2 * (L * C) := by
  intro B A x s M J G L C T D
  let linear := ∏ q ∈ A, (1 + q)
  let cofactor (q : ℕ) := s q / (1 + q)
  let nonlinear := ∏ q ∈ A, cofactor q
  have receiver_subset : B ⊆ n.primeFactors :=
    Finset.filter_subset _ _

  have component_pos {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < x p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

  have mass_pos : 0 < M :=
    Finset.prod_pos fun _ hp => component_pos (receiver_subset hp)

  have internal_pos : 0 < J :=
    Finset.prod_pos fun _ _ => by dsimp [s]; omega

  have mass_coprime_two : M.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    have hp4 := (Finset.mem_filter.mp hp).2.1
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))).pow_left _

  have donor_split {q : ℕ} (hq : q ∈ A) :
      (1 + q) * cofactor q = s q := by
    apply Nat.mul_div_cancel'
    have he := (Finset.mem_filter.mp hq).2.2
    simpa [s, x, Nat.add_comm] using
      (Odd.nat_add_dvd_pow_add_pow q 1 (Nat.odd_iff.mpr he))

  have shift_products :
      ∃ Z : ℕ, M.Coprime Z ∧
        Z * (J * (linear * nonlinear)) = 2 * n := by
    let F := n.primeFactors \ B
    have hA : A ⊆ F := by
      intro q hq
      obtain ⟨hnq, hq4, _⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_sdiff.mpr ⟨hnq, fun h => by
        have := (Finset.mem_filter.mp h).2.1
        omega⟩
    refine ⟨∏ q ∈ F \ A, s q, ?_, ?_⟩
    · apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      obtain ⟨hpn, hp4, _⟩ := Finset.mem_filter.mp hp
      apply Nat.Coprime.pow_left
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      obtain ⟨hqF, hqA⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hqn, hqB⟩ := Finset.mem_sdiff.mp hqF
      have hqe : Even (n.factorization q) := by
        by_cases h2 : q = 2
        · simpa [h2] using he
        have hqodd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hqn).odd_of_ne_two h2)
        apply Nat.even_iff.mpr
        by_contra h
        have heq : n.factorization q % 2 = 1 := by omega
        rcases (show q % 4 = 1 ∨ q % 4 = 3 by omega) with hi | hi
        · exact hqA (Finset.mem_filter.mpr ⟨hqn, hi, heq⟩)
        · exact hqB (Finset.mem_filter.mpr ⟨hqn, hi, heq⟩)
      apply (Nat.prime_of_mem_primeFactors hpn).coprime_iff_not_dvd.mpr
      intro hd
      have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
        (Nat.prime_of_mem_primeFactors hpn) (by omega) hqe hd
      omega
    · have hd : linear * nonlinear = ∏ q ∈ A, s q := by
        dsimp only [linear, nonlinear]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun q hq => donor_split hq
      rw [hd]
      dsimp only [J]
      calc
        _ = ((∏ q ∈ F \ A, s q) * ∏ q ∈ A, s q) *
              ∏ p ∈ B, s p := by ac_rfl
        _ = ∏ q ∈ n.primeFactors, s q := by
          rw [Finset.prod_sdiff hA]
          exact Finset.prod_sdiff receiver_subset
        _ = 2 * n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn

  have complement_mass :
      (∏ q ∈ n.primeFactors \ B, x q) * M = n :=
    (Finset.prod_sdiff (f := x) receiver_subset).trans
      (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm

  let outside := ∏ q ∈ n.primeFactors \ B, x q
  have hm : outside * M = n := complement_mass
  have complement_coprime : M.Coprime (2 * outside) := by
    apply Nat.Coprime.mul_right mass_coprime_two
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply Nat.Coprime.pow_right
    have hqp := Finset.mem_sdiff.mp hq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (receiver_subset hp))
      (Nat.prime_of_mem_primeFactors hqp.1)).mpr (fun h => hqp.2 (h ▸ hp))

  have mass_eq_supplies :
      M = G * (L * C) := by
    obtain ⟨Z, hZ, hid⟩ := shift_products
    have htot : Z * (J * (linear * nonlinear)) =
        M * (2 * outside) := by
      calc
        _ = 2 * n := hid
        _ = 2 * (outside * M) := congrArg (2 * ·) hm.symm
        _ = _ := by ac_rfl
    apply Nat.dvd_antisymm
    · have hd : M ∣ J * (linear * nonlinear) :=
        hZ.dvd_mul_left.mp (by rw [htot]; exact dvd_mul_right _ _)
      unfold G L C
      apply Nat.dvd_gcd_mul_iff_dvd_mul.mpr
      have h := (Nat.gcd_mul_right_dvd_mul_gcd M (linear) (nonlinear))
      exact (Nat.dvd_mul_gcd_iff_dvd_mul.mpr hd).trans (Nat.mul_dvd_mul (dvd_refl _) h)
    · have hc' : (G * (L * C)).Coprime
          (2 * outside) := by
        exact (complement_coprime.of_dvd_left (Nat.gcd_dvd_left _ _)).mul_left
          ((complement_coprime.of_dvd_left (Nat.gcd_dvd_left _ _)).mul_left
            (complement_coprime.of_dvd_left (Nat.gcd_dvd_left _ _)))
      apply hc'.dvd_mul_right.mp
      rw [← htot]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _)
        (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))) _

  have shift_abundancy :
      M ≤ J ∧ J < 2 * M := by
    have hle (P : Finset ℕ) : (∏ q ∈ P, x q) ≤ ∏ q ∈ P, s q :=
      Finset.prod_le_prod' fun q _ => by dsimp [s]; omega
    refine ⟨hle _, ?_⟩
    let F := n.primeFactors \ B
    have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
    have htwoF : 2 ∈ F := Finset.mem_sdiff.mpr ⟨htwo, by simp [B]⟩
    have hstrict : (∏ q ∈ F, x q) < ∏ q ∈ F, s q :=
      Finset.prod_lt_prod_of_nonempty (fun q hq => component_pos (Finset.mem_sdiff.mp hq).1)
        (fun q _ => by dsimp [s]; omega) ⟨2, htwoF⟩
    apply Nat.lt_of_mul_lt_mul_left (a := ∏ q ∈ F, x q)
    calc
      _ < (∏ q ∈ F, s q) * J := Nat.mul_lt_mul_of_pos_right hstrict internal_pos
      _ = 2 * n := (Finset.prod_sdiff (f := s) receiver_subset).trans
        (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
      _ = 2 * ((∏ q ∈ F, x q) * M) := congrArg (2 * ·) complement_mass.symm
      _ = _ := by ac_rfl

  have internal_valuation :
      padicValNat 2 J = T := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    unfold T J
    rw [Nat.factorization_prod_apply (fun q _ => by dsimp [s]; omega)]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨_, hp4, he⟩ := Finset.mem_filter.mp hp
    rw [Nat.factorization_def _ Nat.prime_two]
    dsimp only [s, x]
    rw [Nat.add_comm 1]
    exact odd_power_valuation (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr he)

  have internal_decomposition :
      (2 ^ T * G) * D = J := by
    change (2 ^ T * G) * (J / 2 ^ J.factorization 2 / G) = J
    rw [Nat.div_div_eq_div_mul, Nat.factorization_def J Nat.prime_two, internal_valuation]
    apply Nat.mul_div_cancel'
    have hc : G.Coprime 2 :=
      mass_coprime_two.of_dvd_left (Nat.gcd_dvd_left _ _)
    apply (hc.pow_right T).symm.mul_dvd_of_dvd_of_dvd
    · rw [← internal_valuation]
      exact pow_padicValNat_dvd
    · exact Nat.gcd_dvd_right _ _

  have odd_outflow_pos : 0 < D := by
    have h := internal_decomposition
    have hp := internal_pos
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
    omega

  have odd_outflow_odd : Odd D := by
    apply Nat.odd_iff.mpr
    by_contra h
    have hd : 2 ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
    have hbad : 2 ^ (T + 1) ∣ J := by
      rw [← internal_decomposition, pow_succ]
      have h := Nat.mul_dvd_mul (dvd_refl (2 ^ T)) (dvd_mul_of_dvd_right hd G)
      simpa only [Nat.mul_assoc] using h
    rw [← internal_valuation] at hbad
    exact (pow_succ_padicValNat_not_dvd (p := 2) internal_pos.ne') hbad

  have outflow_dvd_complement : D ∣ outside := by
    have hJ : J ∣ outside * 2 * M := by
      have hfull : J ∣ ∏ p ∈ n.primeFactors, s p :=
        Finset.prod_dvd_prod_of_subset _ _ _ receiver_subset
      rw [show (∏ p ∈ n.primeFactors, s p) = 2 * n from
        OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hfull
      have htotal : outside * 2 * M = 2 * n := by
        calc
          _ = 2 * (outside * M) := by ac_rfl
          _ = _ := congrArg (2 * ·) hm
      exact htotal ▸ hfull
    have hd : J ∣ (outside * 2) * G := by
      simpa only [G, Nat.gcd_comm J M] using Nat.dvd_mul_gcd_iff_dvd_mul.mpr hJ
    have hg : 0 < G := Nat.gcd_pos_of_pos_left _ mass_pos
    have hd' : (2 ^ T * D) * G ∣ (outside * 2) * G := by
      calc
        _ = J := by rw [← internal_decomposition]; ac_rfl
        _ ∣ _ := hd
    have hD : D ∣ outside * 2 :=
      (dvd_mul_left D (2 ^ T)).trans (Nat.dvd_of_mul_dvd_mul_right hg hd')
    exact (Nat.coprime_two_right.mpr odd_outflow_odd).dvd_mul_right.mp hD
  have outflow_coprime : M.Coprime D :=
    (complement_coprime.of_dvd_right (dvd_mul_left outside 2)).of_dvd_right outflow_dvd_complement
  have supply_comparison :
      L * C ≤ 2 ^ T * D ∧
      2 ^ T * D < 2 * (L * C) := by
    have hg : 0 < G := Nat.gcd_pos_of_pos_left _ mass_pos
    have hJ : J = G * (2 ^ T * D) := by
      rw [← internal_decomposition]
      ac_rfl
    have hb := shift_abundancy
    rw [mass_eq_supplies, hJ] at hb
    refine ⟨Nat.le_of_mul_le_mul_left hb.1 hg, Nat.lt_of_mul_lt_mul_left (a := G) ?_⟩
    calc
      _ < _ := hb.2
      _ = _ := by ac_rfl
  exact ⟨mass_eq_supplies, odd_outflow_odd, outflow_coprime,
    outflow_dvd_complement.trans (hm ▸ dvd_mul_right outside M), odd_outflow_pos,
    Nat.gcd_pos_of_pos_left _ mass_pos, supply_comparison⟩

/-- On the three-free branch, B consists exactly of the primes counted by E.
The ordinary unit charge at each of them contributes the factor 2^|B| to W. -/
theorem excess_comparison {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hp : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (he : Even (n.factorization 2)) :
    let B := n.primeFactors.filter (fun p => p % 4 = 3 ∧ n.factorization p % 2 = 1)
    let A := n.primeFactors.filter (fun q => q % 4 = 1 ∧ n.factorization q % 2 = 1)
    let x := fun p : ℕ => p ^ n.factorization p
    let s := fun p : ℕ => 1 + x p
    let M := ∏ p ∈ B, x p
    let J := ∏ p ∈ B, s p
    let G := M.gcd J
    let L := M.gcd (∏ q ∈ A, (1 + q))
    let C := M.gcd (∏ q ∈ A, (s q / (1 + q)))
    let D := (ordCompl[2] J) / G
    let W := 2 ^ B.card * D
    let Q := (n.primeFactors.erase 2) \ n.primeFactors.filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ n.factorization 2 + 1)
    let E := ∑ p ∈ Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1), (padicValNat 2 (p + 1) - 1)
    0 < W ∧ 0 < C ∧ L * C ≤ 2 ^ E * W ∧ 2 ^ E * W < 2 * (L * C) := by
  intro B A x s M J G L C D W Q E
  let T := ∑ p ∈ B, padicValNat 2 (p + 1)
  let exceptional := Q.filter (fun p => p % 12 = 7 ∧ n.factorization p % 2 = 1)
  have receiver_eq_exceptional : B = exceptional := by
    ext p
    constructor
    · intro hmem
      obtain ⟨hpn, hp4, hodd⟩ := Finset.mem_filter.mp hmem
      have hp2 : p ≠ 2 := by omega
      have hp30 : p % 3 ≠ 0 := fun h =>
        h3 ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mem_primeFactors hpn))
      have hp32 : p % 3 ≠ 2 := by
        intro h
        have := hp p hpn h
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hpn⟩, ?_⟩,
        by omega, hodd⟩
      intro hseed
      have hd := (Finset.mem_filter.mp hseed).2.2
      have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
        (Nat.prime_of_mem_primeFactors hpn) hp2 he (by simpa only [Nat.add_comm] using hd)
      omega
    · intro hmem
      obtain ⟨hQ, h12, hodd⟩ := Finset.mem_filter.mp hmem
      exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hQ).1).2,
        by omega, hodd⟩

  have hT : T = B.card + E := by
    calc
      _ = ∑ p ∈ B, (1 + (padicValNat 2 (p + 1) - 1)) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp4 := (Finset.mem_filter.mp hp).2.1
        have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
        have h := (padicValNat_dvd_iff_le (by omega : p + 1 ≠ 0)).mp
          (show 2 ^ 1 ∣ p + 1 by simpa using hpodd.add_one.two_dvd)
        omega
      _ = _ := by
        have hsum : (∑ p ∈ B, (padicValNat 2 (p + 1) - 1)) = E := by
          change _ = ∑ p ∈ exceptional, (padicValNat 2 (p + 1) - 1)
          rw [receiver_eq_exceptional]
        rw [Finset.sum_add_distrib, hsum]
        simp
  obtain ⟨_, _, _, _, hd, hc, hlo, hhi⟩ := odd_component_transfers hn he
  change 0 < D at hd
  change 0 < C at hc
  change L * C ≤ 2 ^ T * D at hlo
  change 2 ^ T * D < 2 * (L * C) at hhi
  have hshift : 2 ^ T * D = 2 ^ E * W := by
    rw [hT, pow_add]
    dsimp only [W]
    ac_rfl
  rw [hshift] at hlo hhi
  exact ⟨Nat.mul_pos (pow_pos (by decide : 0 < 2) _) hd, hc, hlo, hhi⟩

/-- A bound on E gives both transfer estimates with the same exponent. -/
theorem estimates_of_excess_le {L C E W k : ℕ} (hc : 0 < C)
    (h : L * C ≤ 2 ^ E * W) (hk : E ≤ k) :
    L ≤ 2 ^ k * W ∧ min L W * C ≤ 2 ^ k * W := by
  have hu := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
  exact ⟨(Nat.le_mul_of_pos_right _ hc).trans hu,
    (Nat.mul_le_mul_right _ (min_le_left _ _)).trans hu⟩

private theorem excess_le_of_estimates {L C E W k j : ℕ}
    (h : 2 ^ E * W < 2 * (L * C)) (hl : L ≤ 2 ^ k * W)
    (hc : min L W * C ≤ 2 ^ j * W) : E ≤ k + j := by
  have hl' : L ≤ 2 ^ k * min L W := by
    rcases le_total L W with hle | hle
    · rw [min_eq_left hle]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · simpa only [min_eq_right hle] using hl
  have hd : 2 ^ E * W < 2 ^ (k + j + 1) * W := by
    calc
      _ < 2 * (L * C) := h
      _ ≤ 2 * ((2 ^ k * min L W) * C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hl')
      _ = 2 * (2 ^ k * (min L W * C)) := by ac_rfl
      _ ≤ 2 * (2 ^ k * (2 ^ j * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
      _ = _ := by rw [pow_succ, pow_add]; ring
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hd)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3.H2 := by
  rintro ⟨k, hk⟩ ⟨j, hj⟩
  refine ⟨k + j, ?_⟩
  intro n hn S hS hcard hna h3 he ha hsimple hparity hz hc hsrc h4 h5
  dsimp only
  intro hQ hE
  have hev : Even (n.factorization 2) := Nat.even_iff.mpr (by
    simpa only [Nat.factorization_def n Nat.prime_two] using he)
  obtain ⟨_, _, _, hcut⟩ := excess_comparison hn h3 hparity hev
  exact excess_le_of_estimates hcut
    (hk n hn S hS hcard hna h3 he ha hsimple hparity hz hc hsrc h4 h5 hQ hE)
    (hj n hn S hS hcard hna h3 he ha hsimple hparity hz hc hsrc h4 h5 hQ hE)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R3_H2_R1
