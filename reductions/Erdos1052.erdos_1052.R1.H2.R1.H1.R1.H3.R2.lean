import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2

Credit: @Rexarrior

For a unitary perfect number let S consist of its repeated odd primes.
Failure of admissibility forces the least prime p in S to satisfy
p ≤ 526 k (k + 3), where k is the size of S. This finite localization uses
the reciprocal Bernoulli estimate discussed in desk notes 192012 and 194913.

H1 bounds k. For fixed p and bounded k, H2 bounds the exponent of p.
Each prime power contributing p to the unitary divisor sum uses at least
one unit of this exponent. H3 bounds the number of remaining primes
outside S for fixed p and a fixed exponent bound. Taking a finite maximum
over the possible least primes bounds the total prime count. Subbarao and
Warren's fixed-rank finiteness theorem, formalized in ancestor R1, finishes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

-- Bound the number of repeated odd primes in the exceptional family.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ A

-- Bound the exponent of the fixed least repeated odd prime with bounded repeated support.
def H2 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ A

-- With that exponent bounded, count the complementary primes which supply no factor of p.
def H3 : Prop :=
  ∀ K p E : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    ((n.primeFactors \ S).filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q)).card ≤ A


theorem admissible_of_large_members (S : Finset ℕ) (hk : 2 ≤ S.card)
    (hlarge : ∀ z ∈ S, 526 * S.card * (S.card + 3) < z) :
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
  let c : ℚ := (S.card : ℚ) + 3
  let k : ℚ := S.card
  let q : ℚ := 1 / (526 * k)
  have hk' : 2 ≤ k := by dsimp [k]; exact_mod_cast hk
  have hc : 3 ≤ c := by change 3 ≤ k + 3; linarith
  have hscale : 0 < 526 * k := by linarith
  have hq : 0 < q := one_div_pos.mpr hscale
  have hq_lt : q < 1 := (div_lt_iff₀ hscale).2 (by linarith)
  have hlarge_rat (z : ℕ) (hz : z ∈ S) : 526 * k * c < (z : ℚ) := by
    dsimp [k, c]
    exact_mod_cast hlarge z hz
  have hsmall : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := by
    intro z hz
    have h := hlarge z hz
    have hfloor : 526 * 2 * (S.card + 3) ≤ 526 * S.card * (S.card + 3) := by gcongr
    constructor <;> omega
  refine ⟨hsmall, ?_⟩
  have hden (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have h := (hsmall z hz).2
    have h' : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast h
    linarith
  have hfactor (z : ℕ) (hz : z ∈ S) :
      ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 1 / (1 - q) := by
    have hlarge_z := hlarge_rat z hz
    have hmul : c ≤ ((z : ℚ) + 1) * q := by
      rw [show q = 1 / (526 * k) from rfl, mul_one_div]
      exact (le_div_iff₀ hscale).2 (by nlinarith)
    apply (div_le_div_iff₀ (hden z hz) (sub_pos.mpr hq_lt)).2
    dsimp [c] at hmul
    linarith [show ((z : ℚ) + 1) * (1 - q) =
      (z : ℚ) + 1 - ((z : ℚ) + 1) * q by ring]
  have hcard_mul : (S.card : ℚ) * q ≤ 1 / 526 := by
    rw [show q = 1 / (526 * k) from rfl, mul_one_div]
    exact (div_le_div_iff₀ hscale (by norm_num : (0 : ℚ) < 526)).2 (by dsimp [k]; linarith)
  have hpow : (525 : ℚ) / 526 ≤ (1 - q) ^ S.card := by
    have hbern : 1 + (S.card : ℚ) * (-q) ≤ (1 + -q) ^ S.card :=
      one_add_mul_le_pow (by linarith) S.card
    rw [← sub_eq_add_neg] at hbern
    exact le_trans (by linarith) hbern
  calc
    (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤
        ∏ _z ∈ S, (1 / (1 - q)) := Finset.prod_le_prod
          (fun z hz => div_nonneg (by positivity) (hden z hz).le) hfactor
    _ = 1 / (1 - q) ^ S.card := by rw [Finset.prod_const, div_pow, one_pow]
    _ ≤ 1 / ((525 : ℚ) / 526) := one_div_le_one_div_of_le (by norm_num) hpow
    _ ≤ 2101 / 2097 := by norm_num

/-- Failure of admissibility localizes a prime to a quadratic bound in the card of `S`. -/
theorem exists_prime_le_of_nonadmissible (S : Finset ℕ) (hk : 2 ≤ S.card) (hprime : ∀ z ∈ S, Nat.Prime z)
    (hbad : ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)) :
    ∃ z ∈ S, Nat.Prime z ∧ z ≤ 526 * S.card * (S.card + 3) := by
  by_contra! h
  exact hbad (admissible_of_large_members S hk fun z hz => h z hz (hprime z hz))

private theorem source_count_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (U : Finset ℕ) (hU : U ⊆ n.primeFactors) :
    (U.filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ n.factorization p := by
  have h := congrArg (fun t : ℕ => t.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  change (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)).factorization p =
    (2 * n).factorization p at h
  rw [Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply] at h
  have htwo : (2 : ℕ).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le))
  rw [htwo, zero_add] at h
  let V := U.filter (fun q => p ∣ 1 + q ^ n.factorization q)
  calc
    V.card = ∑ _q ∈ V, 1 := by simp
    _ ≤ ∑ q ∈ V, (1 + q ^ n.factorization q).factorization p := by
      apply Finset.sum_le_sum
      intro q hq
      exact (hp.dvd_iff_one_le_factorization (by positivity)).mp (Finset.mem_filter.mp hq).2
    _ ≤ ∑ q ∈ n.primeFactors, (1 + q ^ n.factorization q).factorization p :=
      Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans hU)
    _ = _ := h


private theorem bound_of_prime_count (K : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K → padicValNat 2 n ≤ A := by
  classical
  let T (k : ℕ) := (OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).toFinset
  refine ⟨(Finset.range (K + 1)).sup (fun k => (T k).sup (padicValNat 2)), ?_⟩
  intro n hn hk
  have hm : n ∈ T n.primeFactors.card := ((OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors n.primeFactors.card).mem_toFinset).mpr ⟨hn, rfl⟩
  exact (Finset.le_sup (f := padicValNat 2) hm).trans
    (Finset.le_sup (f := fun k => (T k).sup (padicValNat 2)) (Finset.mem_range.mpr (by omega)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.H3 := by
  classical
  rintro ⟨K, hK⟩ h hrest
  let E (p : ℕ) := if hp : p.Prime then (h K p hp).choose else 0
  let B (p : ℕ) := if hp : p.Prime then (hrest K p (E p) hp).choose else 0
  let pool := Finset.range (526 * K * (K + 3) + 1)
  obtain ⟨A, hA⟩ := bound_of_prime_count (pool.sup (fun p => E p + B p) + K)
  refine ⟨A, ?_⟩
  intro n hn S hS hk hbad
  have hr := hK n hn S hS hk hbad
  obtain ⟨w, hw, _, hwbound⟩ :=
    exists_prime_le_of_nonadmissible S hk (fun z hz => ((hS z).mp hz).1) hbad
  let p := S.min' ⟨w, hw⟩
  have hpS : p ∈ S := S.min'_mem _
  have hp := ((hS p).mp hpS).1
  have hmin : ∀ r ∈ S, p ≤ r := fun r hr => S.min'_le r hr
  have hpbound := (hmin w hw).trans hwbound
  have he : n.factorization p ≤ E p := by
    simpa only [E, dif_pos hp] using (h K p hp).choose_spec n hn S hS hk hbad hr hpS hmin
  let U := n.primeFactors \ S
  have ht : (U.filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q)).card ≤ B p := by
    simpa only [B, dif_pos hp, U] using (hrest K p (E p) hp).choose_spec n hn S hS hk hbad hr hpS hmin he
  have hs := source_count_le hn hp ((hS p).mp hpS).2.1 U Finset.sdiff_subset
  have hu : U.card ≤ E p + B p := by
    have eq := Finset.card_filter_add_card_filter_not (s := U) (fun q => p ∣ 1 + q ^ n.factorization q)
    omega
  have hpK : 526 * S.card * (S.card + 3) ≤ 526 * K * (K + 3) := by gcongr
  have hmem : p ∈ pool := Finset.mem_range.mpr (by omega)
  apply hA _ hn
  exact Finset.card_le_card_sdiff_add_card.trans
    (Nat.add_le_add (hu.trans (Finset.le_sup (f := fun p => E p + B p) hmem)) hr)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2
