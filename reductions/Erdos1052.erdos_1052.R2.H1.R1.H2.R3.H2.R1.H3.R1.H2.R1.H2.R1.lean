import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Smooth Bottom-Leaf & Dyadic/Cyclotomic External-Root Decomposition (`...H2.R1.H2.R1`)

We close `R.card ≤ 1` unconditionally (`E = ∅`), prove `S.card + R.card ≤ n.factorization 2 + 1`, extend chains in
`E` down to `{2} ∪ R`-smooth bottom leaves (`H1`, with `≤ 2 * q ^ q + 1` small leaves), prove compounded growth
`2 ^ k * q ^ (I.card - 1) * (l - 1) ≤ t - 1`, and split single-chain multiplicity at `2 * t ∣ 1 + z ^ e_z` (`z ∈ R \ {q}`)
into dyadic Fermat-power tops (`H2`) and odd-exponent cyclotomic cofactor tops (`H3`). Credit: @fullstackzach
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1
open Finset Classical
open scoped BigOperators

/-- Large `{2} ∪ R`-smooth-shifted simple bottom leaves ascending to an external top (`z ∈ R \ {q}`). -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let Lₑ := S.filter (fun l => 2 * q ^ q < l ∧ ¬(∃ s ∈ S, s ∣ l + 1) ∧
      ∃ z ∈ R.erase q, ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧ 2 * t ∣ 1 + z ^ n.factorization z ∧
        2 ^ ((n.factorization z).factorization 2 + 1) ∣ t - 1 ∧ 4 * q ^ q < t ∧
        ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = l ∧ f k = t ∧ 2 ^ k * (l - 1) ≤ t - 1 ∧
          (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
    4 ≤ S.card → q ∈ R → 2 ≤ R.card → 5 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
      2 * (∑ l ∈ Lₑ, (l - 1)) ≤ ∑ z ∈ R.erase q, z ^ n.factorization z →
      (∀ l ∈ Lₑ, ∀ r : ℕ, r.Prime → r ∣ l + 1 → r = 2 ∨ r ∈ R) →
      (∏ l ∈ Lₑ, (l + 1)) ∣ 2 ^ (n.factorization 2 + 1) * (∏ z ∈ R, z ^ n.factorization z) → Lₑ.card ≤ K

/-- Single-chain large `q`-donor multiplicity to a dyadic Fermat-power external top. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → q ∈ R → 2 ≤ R.card → 5 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
      ∀ (z l t k : ℕ) (f : ℕ → ℕ), z ∈ R.erase q → 2 ≤ n.factorization z →
        l ∈ S → ¬(∃ s ∈ S, s ∣ l + 1) → (∀ r : ℕ, r.Prime → r ∣ l + 1 → r = 2 ∨ r ∈ R) →
        t ∈ S → ¬(∃ u ∈ S, t ∣ u + 1) → 2 * t ∣ 1 + z ^ (2 ^ (n.factorization z).factorization 2) →
        2 ^ ((n.factorization z).factorization 2 + 1) ∣ t - 1 → 2 * q ^ q < t →
        1 ≤ k → k + 1 ≤ S.card → f 0 = l → f k = t → (∀ i ≤ k, f i ∈ S) →
        (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1) →
        let I := (Finset.range k).filter (fun i => q ^ q < f i ∧ q ∣ f i + 1)
        1 ≤ I.card → I.card ≤ n.factorization q → 2 ^ k * q ^ (I.card - 1) * (l - 1) ≤ t - 1 → I.card ≤ K

/-- Single-chain large `q`-donor multiplicity to an odd-exponent cyclotomic external top. -/
def H3 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → q ∈ R → 2 ≤ R.card → 5 ≤ n.factorization 2 → S.card + R.card ≤ n.factorization 2 + 1 →
      ∀ (z r₀ l t k : ℕ) (f : ℕ → ℕ),
        z ∈ R.erase q → 3 * 2 ^ ((n.factorization z).factorization 2) ≤ n.factorization z →
        r₀.Prime → r₀ ≠ 2 → r₀ ∣ n.factorization z →
        l ∈ S → ¬(∃ s ∈ S, s ∣ l + 1) → (∀ r : ℕ, r.Prime → r ∣ l + 1 → r = 2 ∨ r ∈ R) →
        t ∈ S → ¬(∃ u ∈ S, t ∣ u + 1) → ¬(t ∣ 1 + z ^ (2 ^ (n.factorization z).factorization 2)) →
        (1 + z ^ (2 ^ (n.factorization z).factorization 2)) * t ∣ 1 + z ^ n.factorization z →
        2 ^ ((n.factorization z).factorization 2 + 1) * r₀ ∣ t - 1 → 2 * q ^ q < t →
        1 ≤ k → k + 1 ≤ S.card → f 0 = l → f k = t → (∀ i ≤ k, f i ∈ S) →
        (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1) →
        let I := (Finset.range k).filter (fun i => q ^ q < f i ∧ q ∣ f i + 1)
        1 ≤ I.card → I.card ≤ n.factorization q → 2 ^ k * q ^ (I.card - 1) * (l - 1) ≤ t - 1 → I.card ≤ K
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1
  (unitary_balance mem_simple_props prod_primes_dvd two_mul_prod_odd_primes_dvd sum_sub_one_add_one_le_prod
   two_adic_order_of_dvd_one_add_pow chain_pow_two_mul_le chain_length_le_card
   twice_le_of_add_one_le_of_twice_le twice_le_of_chain simple_forest_telescoping donors_card_le_q_factorization)
lemma four_mul_lt_of_chain {a l x t : ℕ} (h1 : 2 * a < l) (h2 : 2 * (l - 1) ≤ x) (h3 : x ≤ t - 1)
    (ht : 0 < t) : 4 * a < t := by
  have h4 : 4 * a ≤ 2 * (l - 1) := by
    rw [show 4 * a = 2 * (2 * a) by ring]; exact Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt h1)
  exact lt_of_le_of_lt (h4.trans (h2.trans h3)) (Nat.sub_lt ht (by decide))
lemma mem_repeated_props {n z : ℕ} (hz : z ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :
    z.Prime ∧ z ≠ 2 ∧ 3 ≤ z ∧ 2 ≤ n.factorization z := by
  obtain ⟨hzm, hz2, hze1⟩ := Finset.mem_filter.mp hz
  obtain ⟨hzp, hzn, hn0⟩ := Nat.mem_primeFactors.mp hzm
  have := hzp.factorization_pos_of_dvd hn0 hzn
  have := hzp.two_le
  exact ⟨hzp, hz2, by omega, by omega⟩
lemma odd_primes_card_le_two_factorization {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    S.card + R.card ≤ n.factorization 2 + 1 := by
  intro S R
  obtain ⟨hpos, hE⟩ := unitary_balance hn
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun p hpS hpR =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hsub : S ∪ R ⊆ n.primeFactors := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h2_each : ∀ x ∈ S ∪ R, 2 ∣ 1 + x ^ n.factorization x := fun x hx => by
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors (hsub hx)
    have hx2 : x ≠ 2 := (Finset.mem_union.mp hx).elim (fun h => (Finset.mem_filter.mp h).2.1)
      (fun h => (Finset.mem_filter.mp h).2.1)
    exact (odd_one.add_odd (hxp.odd_of_ne_two hx2).pow).two_dvd
  have hdvd : 2 ^ (S ∪ R).card ∣ 2 * n := by
    rw [← hE, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ h2_each).trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hval := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 2 * n ≠ 0)).mp hdvd
  rw [Finset.card_union_of_disjoint hdisj, Nat.factorization_mul (by decide) hpos.ne',
    Finsupp.add_apply, Nat.prime_two.factorization_self] at hval
  omega
lemma cofactor_mul_prime_dvd {t d m : ℕ} (hd : d ∣ m) (ht : t.Prime) (htm : t ∣ m) (htnd : ¬(t ∣ d)) : d * t ∣ m := by
  obtain ⟨c, rfl⟩ := hd
  exact mul_dvd_mul_left d ((ht.dvd_mul.mp htm).resolve_left htnd)
theorem external_top_dichotomy {t z e : ℕ} (ht : t.Prime) (ht2 : t ≠ 2) (hz : z.Prime) (hz2 : z ≠ 2)
    (he : e ≠ 0) (hdvd : t ∣ 1 + z ^ e) :
    (2 * t ∣ 1 + z ^ (2 ^ e.factorization 2)) ∨
    (3 * 2 ^ e.factorization 2 ≤ e ∧ ¬(t ∣ 1 + z ^ (2 ^ e.factorization 2)) ∧
      (1 + z ^ (2 ^ e.factorization 2)) * t ∣ 1 + z ^ e ∧
      ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ e ∧ 2 ^ (e.factorization 2 + 1) * r ∣ t - 1) := by
  obtain ⟨k, m, hm_odd, he_eq⟩ := Nat.exists_eq_two_pow_mul_odd he
  have hm_ndvd : ¬(2 ∣ m) := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hm_odd
  have hk_eq : e.factorization 2 = k := by
    rw [he_eq, Nat.factorization_mul (by positivity) hm_odd.pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm_ndvd, add_zero]
  have h2_t1 : 2 ^ (k + 1) ∣ t - 1 := by
    rw [← hk_eq]
    exact two_adic_order_of_dvd_one_add_pow ht ht2 he hdvd
  rw [hk_eq]
  by_cases hdyad : t ∣ 1 + z ^ (2 ^ k)
  · have h2 : 2 ∣ 1 + z ^ (2 ^ k) := (odd_one.add_odd (hz.odd_of_ne_two hz2).pow).two_dvd
    exact Or.inl (((Nat.coprime_primes Nat.prime_two ht).mpr ht2.symm).mul_dvd_of_dvd_of_dvd h2 hdyad)
  · have hm_ne1 : m ≠ 1 := by
      intro hm1
      have hek : e = 2 ^ k := by rw [he_eq, hm1, mul_one]
      rw [← hek] at hdyad
      exact hdyad hdvd
    have hm3 : 3 ≤ m := by
      obtain ⟨j, hj⟩ := hm_odd
      omega
    have h3pow : 3 * 2 ^ k ≤ e := by
      rw [he_eq, Nat.mul_comm 3 (2 ^ k)]
      exact Nat.mul_le_mul_left (2 ^ k) hm3
    have hfermat : 1 + z ^ (2 ^ k) ∣ 1 + z ^ e := by
      rw [he_eq, pow_mul]
      have hd := hm_odd.nat_add_dvd_pow_add_pow 1 (z ^ (2 ^ k))
      rwa [one_pow] at hd
    have hcof := cofactor_mul_prime_dvd hfermat ht hdvd hdyad
    let : Fact t.Prime := ⟨ht⟩
    let x : ZMod t := (z : ZMod t) ^ (2 ^ k)
    let w : ZMod t := -x
    have hcast_e : ((1 + z ^ e : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff (1 + z ^ e) t).mpr hdvd
    have hxm : x ^ m = -1 := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hcast_e
      have hx_eq : x ^ m = (z : ZMod t) ^ e := by
        dsimp [x]
        rw [← pow_mul, ← he_eq]
      rw [← hx_eq] at hcast_e
      linear_combination hcast_e
    have hwm : w ^ m = 1 := by
      dsimp [w]
      rw [hm_odd.neg_pow x, hxm, neg_neg]
    have hw_nz : w ≠ 0 := fun hw0 => by
      rw [hw0, zero_pow hm_odd.pos.ne'] at hwm
      exact zero_ne_one hwm
    have hord_ne1 : orderOf w ≠ 1 := fun h1 => by
      have hw1 : w = 1 := orderOf_eq_one_iff.mp h1
      have hcast_k : ((1 + z ^ (2 ^ k) : ℕ) : ZMod t) = 0 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
        change 1 + x = 0
        change -x = 1 at hw1
        linear_combination -hw1
      exact hdyad ((ZMod.natCast_eq_zero_iff (1 + z ^ (2 ^ k)) t).mp hcast_k)
    let r := (orderOf w).minFac
    have hrp : r.Prime := Nat.minFac_prime hord_ne1
    have hr_ord : r ∣ orderOf w := Nat.minFac_dvd (orderOf w)
    have hr_m : r ∣ m := hr_ord.trans (orderOf_dvd_of_pow_eq_one hwm)
    have hr2 : r ≠ 2 := by
      intro hr_eq2
      rw [hr_eq2] at hr_m
      exact hm_ndvd hr_m
    have hr_e : r ∣ e := by
      rw [he_eq]
      exact dvd_mul_of_dvd_right hr_m (2 ^ k)
    have hr_t1 : r ∣ t - 1 := hr_ord.trans (ZMod.orderOf_dvd_card_sub_one hw_nz)
    have hcop := Nat.Coprime.pow_left (k + 1) ((Nat.coprime_primes Nat.prime_two hrp).mpr hr2.symm)
    exact Or.inr ⟨h3pow, hdyad, hcof, r, hrp, hr2, hr_e, hcop.mul_dvd_of_dvd_of_dvd h2_t1 hr_t1⟩
lemma simple_step_bounds {n y x : ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    y ∈ S → x ∈ S → y ∣ x + 1 → 2 * y ≤ x + 1 ∧ y < x := by
  intro S hy hx hdvd
  have hy3 := (mem_simple_props hn hy).2.2.1
  have h2y : 2 * y ≤ x + 1 := (DonorSources.simple_edge hx hy ⟨(Finset.mem_filter.mp hx).1,
    by rw [(Finset.mem_filter.mp hx).2.2, pow_one, Nat.add_comm]; exact hdvd⟩).1
  exact ⟨h2y, by omega⟩
lemma chain_eq_at {n k₁ k₂ : ℕ} {f g : ℕ → ℕ} (E : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (∀ i ≤ k₁, f i ∈ S) → (∀ i < k₁, f i ∣ f (i + 1) + 1) → (∀ i ≤ k₂, g i ∈ S) →
    (∀ i < k₂, g i ∣ g (i + 1) + 1) → f 0 = g 0 → ∀ i, i ≤ k₁ → i ≤ k₂ → f i = g i := by
  intro S hfS hfstep hgS hgstep h0 i hi₁ hi₂
  induction i with
  | zero => exact h0
  | succ i ih =>
    have hg_i : f i ∣ g (i + 1) + 1 := by
      rw [ih (by omega) (by omega)]
      exact hgstep i (by omega)
    obtain ⟨r, _, huniq⟩ := DonorSources.unique_source (hfS i (by omega)) E
    exact (huniq (f (i + 1)) ⟨(Finset.mem_filter.mp (hfS (i + 1) hi₁)).1,
      by simpa [(Finset.mem_filter.mp (hfS (i + 1) hi₁)).2.2, Nat.add_comm] using hfstep i (by omega)⟩).trans
      (huniq (g (i + 1)) ⟨(Finset.mem_filter.mp (hgS (i + 1) hi₂)).1,
        by simpa [(Finset.mem_filter.mp (hgS (i + 1) hi₂)).2.2, Nat.add_comm] using hg_i⟩).symm
lemma chain_top_eq {n k₁ k₂ : ℕ} {f g : ℕ → ℕ} (E : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ¬(∃ u ∈ S, f k₁ ∣ u + 1) → ¬(∃ u ∈ S, g k₂ ∣ u + 1) → (∀ i ≤ k₁, f i ∈ S) →
    (∀ i < k₁, f i ∣ f (i + 1) + 1) → (∀ i ≤ k₂, g i ∈ S) → (∀ i < k₂, g i ∣ g (i + 1) + 1) → f 0 = g 0 → k₁ = k₂ := by
  intro S htop₁ htop₂ hfS hfstep hgS hgstep h0
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hlt
  · have heq := chain_eq_at E hfS hfstep hgS hgstep h0 k₁ le_rfl (Nat.le_of_lt hlt)
    exact False.elim (htop₁ ⟨g (k₁ + 1), hgS _ (by omega), by rw [heq]; exact hgstep k₁ hlt⟩)
  · exact heq
  · have heq := chain_eq_at E hfS hfstep hgS hgstep h0 k₂ (Nat.le_of_lt hlt) le_rfl
    exact False.elim (htop₂ ⟨f (k₂ + 1), hfS _ (by omega), by rw [← heq]; exact hfstep k₂ hlt⟩)
lemma chain_donors_card_le {n q k : ℕ} {h : ℕ → ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (∀ i ≤ k, h i ∈ S) → (∀ i < k, h i ∣ h (i + 1) + 1) →
    ∀ I : Finset ℕ, I ⊆ (Finset.range k).filter (fun i => q ∣ h i + 1) → I.card ≤ (S.filter (fun p => q ∣ p + 1)).card := by
  intro S hhS hhstep I hIsub
  have hlt_mono : ∀ i j, i < j → j ≤ k → h i < h j := by
    intro i j hij hjk
    induction j with
    | zero => omega
    | succ j ih =>
      have hst := (simple_step_bounds hn (hhS j (by omega)) (hhS (j + 1) hjk) (hhstep j (by omega))).2
      by_cases heq : i = j
      · subst heq
        exact hst
      · exact lt_trans (ih (by omega) (by omega)) hst
  have hinj : Set.InjOn h I := fun a ha b hb hab => by
    have hak := Finset.mem_range.mp (Finset.mem_filter.mp (hIsub ha)).1
    have hbk := Finset.mem_range.mp (Finset.mem_filter.mp (hIsub hb)).1
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact absurd hab (ne_of_lt (hlt_mono a b hlt (Nat.le_of_lt hbk)))
    · rfl
    · exact absurd hab.symm (ne_of_lt (hlt_mono b a hlt (Nat.le_of_lt hak)))
  rw [← Finset.card_image_of_injOn hinj]
  refine Finset.card_le_card fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hik, hqi⟩ := Finset.mem_filter.mp (hIsub hi)
  exact Finset.mem_filter.mpr ⟨hhS i (Nat.le_of_lt (Finset.mem_range.mp hik)), hqi⟩
lemma descends_to_leaf {n : ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ (m x t k : ℕ) (f : ℕ → ℕ), f 0 ≤ m → 1 ≤ k → f k = t → (∀ i ≤ k, f i ∈ S) →
      (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1) → (∃ i < k, f i = x) →
      ∃ l ∈ S, ¬(∃ s ∈ S, s ∣ l + 1) ∧ ∃ (k' : ℕ) (h : ℕ → ℕ), 1 ≤ k' ∧ h 0 = l ∧ h k' = t ∧
        (∀ i ≤ k', h i ∈ S) ∧ (∀ i < k', 2 * h i ≤ h (i + 1) + 1 ∧ h i ∣ h (i + 1) + 1) ∧ (∃ i < k', h i = x) := by
  intro S m
  induction m with
  | zero =>
    intro _ _ k f _ _ _ hfS _ _
    have := (mem_simple_props hn (hfS 0 (Nat.zero_le k))).2.2.1
    omega
  | succ m ih =>
    intro x t k f hm hk1 hfk hfS hfstep ⟨ix, hix, hfx⟩
    by_cases hex : ∃ s ∈ S, s ∣ f 0 + 1
    · obtain ⟨s, hsS, hsf⟩ := hex
      obtain ⟨h2s, hslt⟩ := simple_step_bounds hn hsS (hfS 0 (Nat.zero_le k)) hsf
      let f' : ℕ → ℕ := fun i => if i = 0 then s else f (i - 1)
      refine ih x t (k + 1) f' (by simp only [f', ↓reduceIte]; omega) (by omega)
        (by dsimp only [f']; rw [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel, hfk]) ?_ ?_
        ⟨ix + 1, by omega, by dsimp only [f']; rw [if_neg (Nat.succ_ne_zero ix), Nat.add_sub_cancel, hfx]⟩
      · intro i hi
        dsimp only [f']
        by_cases hi0 : i = 0
        · simp [hi0, hsS]
        · simp only [hi0, ↓reduceIte]
          exact hfS (i - 1) (by omega)
      · intro i hi
        dsimp only [f']
        by_cases hi0 : i = 0
        · simp [hi0, h2s, hsf]
        · rw [if_neg hi0, if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
          simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using hfstep (i - 1) (by omega)
    · exact ⟨f 0, hfS 0 (Nat.zero_le k), hex, k, f, hk1, rfl, hfk, hfS, hfstep, ⟨ix, hix, hfx⟩⟩
lemma bottom_leaves_props {n : ℕ} (hn : 0 < n) (E : (∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x)) = 2 * n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let Leaves := S.filter (fun l => ¬(∃ s ∈ S, s ∣ l + 1))
    (∀ l ∈ Leaves, ∀ r : ℕ, r.Prime → r ∣ l + 1 → r = 2 ∨ r ∈ R) ∧
    (∏ l ∈ Leaves, (l + 1)) ∣ 2 ^ (n.factorization 2 + 1) * (∏ z ∈ R, z ^ n.factorization z) := by
  intro S R Leaves
  have hLS : Leaves ⊆ S := Finset.filter_subset _ S
  have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hSshifts : (∏ p ∈ S, (p + 1)) ∣ 2 * n := by
    rw [← E, show (∏ p ∈ S, (p + 1)) = ∏ p ∈ S, (1 + p ^ n.factorization p) from
      Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2.2, Nat.add_comm]]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hSsub
  refine ⟨fun l hl r hr hrl => ?_, ?_⟩
  · rcases hr.dvd_mul.mp (hrl.trans ((Finset.dvd_prod_of_mem (fun p => p + 1) (hLS hl)).trans hSshifts)) with hr2 | hrn
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2)
    · by_cases heq2 : r = 2
      · exact Or.inl heq2
      · have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.ne'⟩
        exact Or.inr (Finset.mem_filter.mpr ⟨hrmem, heq2, fun hr1 =>
          (Finset.mem_filter.mp hl).2 ⟨r, Finset.mem_filter.mpr ⟨hrmem, heq2, hr1⟩, hrl⟩⟩)
  · have h2notR : (2 : ℕ) ∉ R := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hsdiff_sub : n.primeFactors \ S ⊆ insert 2 R := fun p hp => by
      obtain ⟨hpm, hpnotS⟩ := Finset.mem_sdiff.mp hp
      by_cases hp2 : p = 2
      · exact Finset.mem_insert.mpr (Or.inl hp2)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpm, hp2, fun hp1 =>
          hpnotS (Finset.mem_filter.mpr ⟨hpm, hp2, hp1⟩)⟩))
    have hn_split : n = (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (∏ s ∈ S, s) := by
      calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
            (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn.ne').symm
        _ = (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (∏ s ∈ S, s ^ n.factorization s) := by
            rw [← Finset.prod_sdiff hSsub]
        _ = (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (∏ s ∈ S, s) :=
            congrArg ((∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * ·)
              (Finset.prod_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2.2, pow_one])
    have hbase_dvd : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) ∣
        2 ^ n.factorization 2 * (∏ z ∈ R, z ^ n.factorization z) := by
      have hsub_dvd : (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) ∣
          ∏ p ∈ insert 2 R, p ^ n.factorization p := Finset.prod_dvd_prod_of_subset _ _ _ hsdiff_sub
      rwa [Finset.prod_insert h2notR] at hsub_dvd
    have h2n_dvd : 2 * n ∣
        (2 ^ (n.factorization 2 + 1) * (∏ z ∈ R, z ^ n.factorization z)) * (∏ s ∈ S, s) := by
      calc 2 * n = (2 * ∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) * (∏ s ∈ S, s) :=
            (congrArg (2 * ·) hn_split).trans (mul_assoc 2 _ _).symm
        _ ∣ (2 * (2 ^ n.factorization 2 * ∏ z ∈ R, z ^ n.factorization z)) * (∏ s ∈ S, s) :=
            mul_dvd_mul_right (mul_dvd_mul_left 2 hbase_dvd) _
        _ = (2 ^ (n.factorization 2 + 1) * (∏ z ∈ R, z ^ n.factorization z)) * (∏ s ∈ S, s) := by
            rw [pow_succ', mul_assoc 2 (2 ^ n.factorization 2)]
    have hcop : Nat.Coprime (∏ l ∈ Leaves, (l + 1)) (∏ s ∈ S, s) :=
      Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun s hs =>
        (((mem_simple_props hn hs).1).coprime_iff_not_dvd.mpr fun hsl => (Finset.mem_filter.mp hl).2 ⟨s, hs, hsl⟩).symm
    exact hcop.dvd_of_dvd_mul_right (((Finset.prod_dvd_prod_of_subset Leaves S (fun p => p + 1) hLS).trans hSshifts).trans h2n_dvd)
lemma chain_q_pow_mul_le {n q k : ℕ} {f : ℕ → ℕ} (hn : 0 < n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    q ∈ R → (∀ i ≤ k, f i ∈ S) → (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1) →
    2 ^ k * q ^ (((Finset.range k).filter (fun i => q ∣ f i + 1)).card - 1) * (f 0 - 1) ≤ f k - 1 := by
  intro S R hqR hfS hfstep
  obtain ⟨hqm, hq2, hqf⟩ := Finset.mem_filter.mp hqR
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  have hq3 : 3 ≤ q := by have := hqp.two_le; omega
  have haux : ∀ m ≤ k, 2 ^ m * q ^ ((Finset.range m).filter (fun i => q ∣ f (i + 1) + 1)).card * (f 0 - 1) ≤ f m - 1 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      let c := ((Finset.range m).filter (fun i => q ∣ f (i + 1) + 1)).card
      have hih : 2 ^ m * q ^ c * (f 0 - 1) ≤ f m - 1 := ih (Nat.le_of_succ_le hm)
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hqm1
      · rw [Finset.card_insert_of_notMem fun h => Nat.lt_irrefl m (Finset.mem_range.mp (Finset.mem_filter.mp h).1)]
        obtain ⟨hsp, hs2, hfm3, _⟩ := mem_simple_props hn (hfS m (by omega))
        obtain ⟨hwp, hw2, _, _⟩ := mem_simple_props hn (hfS (m + 1) hm)
        have hqs : q ≠ f m := fun h => hqf (h ▸ (Finset.mem_filter.mp (hfS m (by omega))).2.2)
        have hdvd : 2 * (∏ p ∈ ({q, f m} : Finset ℕ), p) ∣ f (m + 1) + 1 :=
          two_mul_prod_odd_primes_dvd (((hwp.odd_of_ne_two hw2).add_odd odd_one).two_dvd) fun p hp => by
            rcases Finset.mem_insert.mp hp with rfl | hps
            · exact ⟨hqp, hq2, hqm1⟩
            · rw [Finset.mem_singleton.mp hps]
              exact ⟨hsp, hs2, (hfstep m (by omega)).2⟩
        rw [Finset.prod_pair hqs, ← mul_assoc] at hdvd
        have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
        have hdist : 2 * q * (f m - 1) + 2 * q = 2 * q * ((f m - 1) + 1) := by ring
        rw [Nat.sub_add_cancel (by omega : 1 ≤ f m)] at hdist
        calc 2 ^ (m + 1) * q ^ (c + 1) * (f 0 - 1) = 2 * q * (2 ^ m * q ^ c * (f 0 - 1)) := by rw [pow_succ', pow_succ']; ring
          _ ≤ 2 * q * (f m - 1) := Nat.mul_le_mul_left (2 * q) hih
          _ ≤ f (m + 1) - 1 := by omega
      · have hle := (hfstep m (by omega)).1
        calc 2 ^ (m + 1) * q ^ c * (f 0 - 1) = 2 * (2 ^ m * q ^ c * (f 0 - 1)) := by rw [pow_succ']; ring
          _ ≤ 2 * (f m - 1) := Nat.mul_le_mul_left 2 hih
          _ ≤ f (m + 1) - 1 := by omega
  let I := (Finset.range k).filter (fun i => q ∣ f i + 1)
  let J := (Finset.range k).filter (fun i => q ∣ f (i + 1) + 1)
  have hsub : I ⊆ insert 0 (J.image (fun i => i + 1)) := fun j hj => by
    by_cases hj0 : j = 0
    · exact Finset.mem_insert.mpr (Or.inl hj0)
    · obtain ⟨hjk, hqj⟩ := Finset.mem_filter.mp hj
      have := Finset.mem_range.mp hjk
      have hpj := Nat.pos_of_ne_zero hj0
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hpj]⟩, Nat.sub_add_cancel hpj⟩))
  have hIJ : I.card - 1 ≤ J.card := by
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 _)
    have h2 : (J.image (fun i => i + 1)).card ≤ J.card := Finset.card_image_le
    omega
  exact (Nat.mul_le_mul_right (f 0 - 1) (Nat.mul_le_mul_left (2 ^ k) (Nat.pow_le_pow_right hqp.pos hIJ))).trans (haux k le_rfl)
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 q
  obtain ⟨K₁, hK₁⟩ := h1 q
  obtain ⟨K₂, hK₂⟩ := h2 q
  obtain ⟨K₃, hK₃⟩ := h3 q
  refine ⟨(2 * q ^ q + 1 + K₁) * (K₂ + K₃), fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let E := (S.filter (fun p => q ∣ p + 1)).filter (fun p => q ^ q < p ∧
    ∃ z ∈ R, z ≠ q ∧ ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧ 2 * t ∣ 1 + z ^ n.factorization z ∧
      2 ^ ((n.factorization z).factorization 2 + 1) ∣ t - 1 ∧ 2 * q ^ q < t ∧
      ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = p ∧ f k = t ∧ 2 ^ k * (p - 1) ≤ t - 1 ∧
        (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
  let Lₑ := S.filter (fun l => 2 * q ^ q < l ∧ ¬(∃ s ∈ S, s ∣ l + 1) ∧
    ∃ z ∈ R.erase q, ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧ 2 * t ∣ 1 + z ^ n.factorization z ∧
      2 ^ ((n.factorization z).factorization 2 + 1) ∣ t - 1 ∧ 4 * q ^ q < t ∧
      ∃ (k : ℕ) (f : ℕ → ℕ), 1 ≤ k ∧ k + 1 ≤ S.card ∧ f 0 = l ∧ f k = t ∧ 2 ^ k * (l - 1) ≤ t - 1 ∧
        (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, 2 * f i ≤ f (i + 1) + 1 ∧ f i ∣ f (i + 1) + 1))
  change 4 ≤ S.card → q ∈ R → 5 ≤ n.factorization 2 → S.card ≤ n.factorization 2 →
    E.card ≤ n.factorization q → 2 * (∑ p ∈ E, (p - 1)) ≤ ∑ z ∈ R.erase q, z ^ n.factorization z →
    E.card ≤ (2 * q ^ q + 1 + K₁) * (K₂ + K₃)
  intro hS4 hqR h5 _ _ _
  by_cases hR2 : 2 ≤ R.card
  · obtain ⟨hpos, hbal⟩ := unitary_balance hn
    have hSRcard := odd_primes_card_le_two_factorization hn
    have hqp : q.Prime := (mem_repeated_props hqR).1
    have hDcard := donors_card_le_q_factorization hn hqR
    have hLₑsum : 2 * (∑ l ∈ Lₑ, (l - 1)) ≤ ∑ z ∈ R.erase q, z ^ n.factorization z := by
      let Uₑ := S.filter (fun t => ¬(∃ u ∈ S, t ∣ u + 1) ∧ ∃ z ∈ R.erase q, 2 * t ∣ 1 + z ^ n.factorization z)
      have hUₑS : Uₑ ⊆ S := Finset.filter_subset _ S
      have htel := simple_forest_telescoping hpos hbal Uₑ hUₑS fun t ht => (Finset.mem_filter.mp ht).2.1
      let Wₑ := S.filter (fun p => ∃ t ∈ Uₑ, ∃ (k : ℕ) (f : ℕ → ℕ),
        f 0 = p ∧ f k = t ∧ (∀ i ≤ k, f i ∈ S) ∧ (∀ i < k, f i ∣ f (i + 1) + 1))
      have hLW : Lₑ ⊆ Wₑ \ Uₑ := fun l hl => by
        obtain ⟨hlS, _, _, z, hz, t, htS, htop, htz, _, _, k, f, hk1, _, hf0, hfk, _, hfS, hfstep⟩ := Finset.mem_filter.mp hl
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hlS, t, Finset.mem_filter.mpr ⟨htS, htop, z, hz, htz⟩,
          k, f, hf0, hfk, hfS, fun i hi => (hfstep i hi).2⟩,
          fun hlU => (Finset.mem_filter.mp hlU).2.1 ⟨f 1, hfS 1 hk1, by simpa [hf0] using (hfstep 0 hk1).2⟩⟩
      let Uz : ℕ → Finset ℕ := fun z => Uₑ.filter (fun t => 2 * t ∣ 1 + z ^ n.factorization z)
      have hUz_disj : (R.erase q : Set ℕ).PairwiseDisjoint Uz := fun z₁ hz₁ z₂ hz₂ hne =>
        Finset.disjoint_left.mpr fun t ht₁ ht₂ => hne <| by
          obtain ⟨r, _, huniq⟩ := DonorSources.unique_source (hUₑS (Finset.mem_filter.mp ht₁).1) hbal
          exact (huniq z₁ ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₁)).1, (dvd_mul_left t 2).trans (Finset.mem_filter.mp ht₁).2⟩).trans
            (huniq z₂ ⟨(Finset.mem_filter.mp (Finset.mem_of_mem_erase hz₂)).1, (dvd_mul_left t 2).trans (Finset.mem_filter.mp ht₂).2⟩).symm
      have hUₑ_eq : (R.erase q).biUnion Uz = Uₑ := by
        ext t
        simp only [Finset.mem_biUnion, Uz, Finset.mem_filter]
        exact ⟨fun ⟨_, _, ht, _⟩ => ht, fun ht => let ⟨_, _, z, hz, htz⟩ := Finset.mem_filter.mp ht; ⟨z, hz, ht, htz⟩⟩
      have hUₑ_sum : 2 * (∑ t ∈ Uₑ, (t - 1)) ≤ ∑ z ∈ R.erase q, z ^ n.factorization z := by
        rw [← hUₑ_eq, Finset.sum_biUnion hUz_disj, Finset.mul_sum]
        refine Finset.sum_le_sum fun z hz => ?_
        obtain ⟨hzp, hz2, _, _⟩ := mem_repeated_props (Finset.mem_of_mem_erase hz)
        have h2 : 2 ∣ 1 + z ^ n.factorization z := (odd_one.add_odd (hzp.odd_of_ne_two hz2).pow).two_dvd
        have hdvd : 2 * (∏ t ∈ Uz z, t) ∣ 1 + z ^ n.factorization z := two_mul_prod_odd_primes_dvd h2 fun t ht => by
          obtain ⟨htp, ht2, _, _⟩ := mem_simple_props hpos (hUₑS (Finset.mem_filter.mp ht).1)
          exact ⟨htp, ht2, (dvd_mul_left t 2).trans (Finset.mem_filter.mp ht).2⟩
        exact twice_le_of_add_one_le_of_twice_le (sum_sub_one_add_one_le_prod fun t ht =>
          (mem_simple_props hpos (hUₑS (Finset.mem_filter.mp ht).1)).2.2.1) (Nat.le_of_dvd (by positivity) hdvd)
      exact twice_le_of_chain (Finset.sum_le_sum_of_subset_of_nonneg hLW fun _ _ _ => Nat.zero_le _) htel hUₑ_sum
    let Leaves := S.filter (fun l => ¬(∃ s ∈ S, s ∣ l + 1))
    obtain ⟨hLsmooth_all, hLprod_all⟩ := bottom_leaves_props hpos hbal
    have hLₑ_sub : Lₑ ⊆ Leaves := fun l hl => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.2.1⟩
    have hLₑ_card : Lₑ.card ≤ K₁ := hK₁ n hn hS4 hqR hR2 h5 hSRcard hLₑsum (fun l hl => hLsmooth_all l (hLₑ_sub hl))
      ((Finset.prod_dvd_prod_of_subset Lₑ Leaves (fun l => l + 1) hLₑ_sub).trans hLprod_all)
    let Fib : ℕ → Finset ℕ := fun l => E.filter (fun x =>
      ∃ z ∈ R.erase q, ∃ t ∈ S, ¬(∃ u ∈ S, t ∣ u + 1) ∧ 2 * t ∣ 1 + z ^ n.factorization z ∧
        2 ^ ((n.factorization z).factorization 2 + 1) ∣ t - 1 ∧ 2 * q ^ q < t ∧
        ∃ (k : ℕ) (h : ℕ → ℕ), 1 ≤ k ∧ h 0 = l ∧ h k = t ∧ (∀ i ≤ k, h i ∈ S) ∧
          (∀ i < k, 2 * h i ≤ h (i + 1) + 1 ∧ h i ∣ h (i + 1) + 1) ∧ (∃ i < k, h i = x))
    let Leaves_E := Leaves.filter (fun l => (Fib l).Nonempty)
    have hE_cov : E ⊆ Leaves_E.biUnion Fib := fun x hxE => by
      obtain ⟨_, _, z, hzR, hzq, t, htS, htop, htz, htord, ht_gt, k, f, hk1, _, hf0, hfk, _, hfS, hfstep⟩ := Finset.mem_filter.mp hxE
      obtain ⟨l, hlS, hlleaf, k', h, hk'1, hh0, hhk', hhS, hhstep, hix⟩ :=
        descends_to_leaf hpos (f 0) x t k f le_rfl hk1 hfk hfS hfstep ⟨0, hk1, hf0⟩
      have hxFib : x ∈ Fib l := Finset.mem_filter.mpr ⟨hxE, z, Finset.mem_erase.mpr ⟨hzq, hzR⟩,
        t, htS, htop, htz, htord, ht_gt, k', h, hk'1, hh0, hhk', hhS, hhstep, hix⟩
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hlS, hlleaf⟩, ⟨x, hxFib⟩⟩, hxFib⟩
    have hl_both : ∀ l ∈ Leaves_E, (Fib l).card ≤ K₂ + K₃ ∧ (2 * q ^ q < l → l ∈ Lₑ) := by
      intro l hlLE
      obtain ⟨hlLf, x₀, hx₀Fib⟩ := Finset.mem_filter.mp hlLE
      obtain ⟨hlS, hlleaf⟩ := Finset.mem_filter.mp hlLf
      obtain ⟨_, z, hz_er, t, htS, htop, htz, htord, ht_gt, k, h, hk1, hh0, hhk, hhS, hhstep, _⟩ := Finset.mem_filter.mp hx₀Fib
      have hpow : 2 ^ k * (l - 1) ≤ t - 1 := by simpa only [hh0, hhk] using chain_pow_two_mul_le fun i hi => (hhstep i hi).1
      have hlen := chain_length_le_card (fun x hx => (mem_simple_props hpos hx).2.2.1) hhS fun i hi => (hhstep i hi).1
      let I := (Finset.range k).filter (fun i => q ^ q < h i ∧ q ∣ h i + 1)
      have hFib_sub : Fib l ⊆ I.image h := fun x hx => by
        obtain ⟨hxE, _, _, tx, _, htopx, _, _, _, kx, hx_fn, _, hhx0, hhxk, hhxS, hhxstep, ix, hix, hhxix⟩ := Finset.mem_filter.mp hx
        have hkx_eq : k = kx := chain_top_eq hbal (by rwa [hhk]) (by rwa [hhxk]) hhS
          (fun i hi => (hhstep i hi).2) hhxS (fun i hi => (hhxstep i hi).2) (hh0.trans hhx0.symm)
        subst hkx_eq
        have hhix : h ix = x := (chain_eq_at hbal hhS (fun i hi => (hhstep i hi).2) hhxS
          (fun i hi => (hhxstep i hi).2) (hh0.trans hhx0.symm) ix (Nat.le_of_lt hix) (Nat.le_of_lt hix)).trans hhxix
        obtain ⟨hxD, hx_qq, _⟩ := Finset.mem_filter.mp hxE
        exact Finset.mem_image.mpr ⟨ix, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hix,
          by rwa [hhix], by rw [hhix]; exact (Finset.mem_filter.mp hxD).2⟩, hhix⟩
      have hI_pos : 1 ≤ I.card := Nat.pos_of_ne_zero fun h0 => Nat.lt_irrefl 0 ((Finset.card_pos.mpr ⟨x₀, hx₀Fib⟩).trans_le
        ((Finset.card_le_card hFib_sub).trans (Finset.card_image_le.trans (by rw [h0]))))
      have hI_sub0 : I ⊆ (Finset.range k).filter (fun i => q ∣ h i + 1) := fun i hi =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.2⟩
      have hI_le_q := (chain_donors_card_le hpos hhS (fun i hi => (hhstep i hi).2) I hI_sub0).trans hDcard
      have hqpow : 2 ^ k * q ^ (I.card - 1) * (l - 1) ≤ t - 1 :=
        (Nat.mul_le_mul_right (l - 1) (Nat.mul_le_mul_left (2 ^ k) (Nat.pow_le_pow_right hqp.pos
          (Nat.sub_le_sub_right (Finset.card_le_card hI_sub0) 1)))).trans
            (by simpa only [hh0, hhk] using chain_q_pow_mul_le hpos hqR hhS hhstep)
      have h2le : 2 * (l - 1) ≤ 2 ^ k * (l - 1) := Nat.mul_le_mul_right (l - 1) (by simpa using Nat.pow_le_pow_right (by decide) hk1)
      obtain ⟨hzp, hz2, _, hze2⟩ := mem_repeated_props (Finset.mem_of_mem_erase hz_er)
      obtain ⟨htp, ht2, _, _⟩ := mem_simple_props hpos htS
      have hFib_le_I := (Finset.card_le_card hFib_sub).trans Finset.card_image_le
      refine ⟨?_, fun hl_gt => Finset.mem_filter.mpr ⟨hlS, hl_gt, hlleaf, z, hz_er, t, htS, htop, htz,
        htord, four_mul_lt_of_chain hl_gt h2le hpow htp.pos, k, h, hk1, hlen, hh0, hhk, hpow, hhS, hhstep⟩⟩
      rcases external_top_dichotomy htp ht2 hzp hz2 (by omega) ((dvd_mul_left t 2).trans htz) with
        hdyad | ⟨h3pow, hnt_dyad, hcof_dvd, r₀, hr₀p, hr₀2, hr₀_dvd, hr₀_ord⟩
      · exact hFib_le_I.trans ((hK₂ n hn hS4 hqR hR2 h5 hSRcard z l t k h hz_er hze2 hlS hlleaf
          (hLsmooth_all l hlLf) htS htop hdyad htord ht_gt hk1 hlen hh0 hhk hhS hhstep hI_pos hI_le_q hqpow).trans
            (Nat.le_add_right K₂ K₃))
      · exact hFib_le_I.trans ((hK₃ n hn hS4 hqR hR2 h5 hSRcard z r₀ l t k h hz_er h3pow hr₀p hr₀2 hr₀_dvd hlS hlleaf
          (hLsmooth_all l hlLf) htS htop hnt_dyad hcof_dvd hr₀_ord ht_gt hk1 hlen hh0 hhk hhS hhstep hI_pos hI_le_q hqpow).trans
            (Nat.le_add_left K₃ K₂))
    have hLE_card : Leaves_E.card ≤ 2 * q ^ q + 1 + K₁ := by
      have hincl : Leaves_E ⊆ Finset.range (2 * q ^ q + 1) ∪ Lₑ := fun l hlLE => by
        by_cases hle : l ≤ 2 * q ^ q
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        · exact Finset.mem_union_right _ ((hl_both l hlLE).2 (Nat.lt_of_not_ge hle))
      exact (Finset.card_le_card hincl).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (by rw [Finset.card_range]) hLₑ_card))
    calc E.card ≤ (Leaves_E.biUnion Fib).card := Finset.card_le_card hE_cov
      _ ≤ ∑ l ∈ Leaves_E, (Fib l).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ Leaves_E, (K₂ + K₃) := Finset.sum_le_sum fun l hl => (hl_both l hl).1
      _ = Leaves_E.card * (K₂ + K₃) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * q ^ q + 1 + K₁) * (K₂ + K₃) := Nat.mul_le_mul_right _ hLE_card
  · have hEmpty : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hpE => by
      obtain ⟨_, _, z, hzR, hzq, _⟩ := Finset.mem_filter.mp hpE
      have hze : z ∈ R.erase q := Finset.mem_erase.mpr ⟨hzq, hzR⟩
      have hcard0 : (R.erase q).card = 0 := by
        have := Finset.card_erase_of_mem hqR
        omega
      rw [Finset.card_eq_zero.mp hcard0] at hze
      exact Finset.notMem_empty z hze
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _
end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H2_R1_H2_R1
