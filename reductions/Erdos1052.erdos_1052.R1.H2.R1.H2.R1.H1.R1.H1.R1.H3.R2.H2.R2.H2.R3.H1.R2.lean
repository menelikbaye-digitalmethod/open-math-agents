import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3

/-!
The repeated primes at a Fermat level can contribute at most 65542/65537 to the
product left after erasing a receiver and its deep donor. A receiver at least
15449 therefore needs a third repeated prime outside that Fermat number. With
exactly three repeated primes the donor is the unique repeated Fermat prime.
The two residual cases distinguish three repeated primes from four to twenty.
The unitary-divisor identity is from the root reduction, and the Fermat seed
and supplier-parity lemmas are from reduction 61626, building on 52964.
-/
namespace Erdos1052Crossing

/- Joint gcd for the numerically possible primes outside the listed divisors. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private lemma coprime_block {t : ℕ} (M : ℕ → Finset ℕ) (hM : M = (fun t : ℕ => match t with | 4 => ({65537} : Finset ℕ) | 6 => {274177} | 9 => {2424833} | 11 => {319489,974849} | 12 => {114689} | _ => ∅)) (lo : 6 ≤ t) (hi : t ≤ 19) :
 (2^(2^t)+1).Coprime (∏ k ∈ Finset.range (2^(20-t)), (if k*2^(t+2)+1 ∈ M t then 1 else k*2^(t+2)+1)) := by
  subst M
  interval_cases t <;> decide +kernel

theorem four_prime {q : ℕ} (hq : q.Prime) (hF : q ∣ 2^(2^4)+1) : q = 65537 :=
  (Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 65537)).mp hF

theorem prime_mem_tinyMenu (M : ℕ → Finset ℕ) (hM : M = (fun t : ℕ => match t with | 4 => ({65537} : Finset ℕ) | 6 => {274177} | 9 => {2424833} | 11 => {319489,974849} | 12 => {114689} | _ => ∅)) {q t : ℕ} (hq : q.Prime) (ht : 4 ≤ t) (nt5 : t ≠ 5)
    (hF : q ∣ 2^(2^t)+1) (small : q ≤ 4000000) : q ∈ M t := by
  by_cases four : t = 4
  · subst t
    simp [hM, four_prime hq hF]
  have lo : 6 ≤ t := by omega
  obtain ⟨m,eq⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hq hF
  have mp : 0 < m := by
    by_contra! hz
    have hm : m = 0 := by omega
    simp [hm] at eq
    exact hq.ne_one eq
  have p_le : 2 ^ (t+2) ≤ q := by nlinarith [Nat.mul_le_mul_right (2^(t+2)) mp]
  have hi : t ≤ 19 := by
    by_contra! large
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 22 ≤ t+2 by omega)
    omega
  have power : 2^(20-t) * 2^(t+2) = (4194304 : ℕ) := by
    rw [← pow_add, show 20-t+(t+2)=22 by omega]
    decide
  have msmall : m < 2^(20-t) := by
    by_contra! bad
    have h := Nat.mul_le_mul_right (2^(t+2)) bad
    omega
  by_contra miss
  have div : q ∣ (∏ k ∈ Finset.range (2^(20-t)), (if k*2^(t+2)+1 ∈ M t then 1 else k*2^(t+2)+1)) := by
    have mem := Finset.mem_range.mpr msmall
    have h := Finset.dvd_prod_of_mem (fun k : ℕ => if k*2^(t+2)+1 ∈ M t then 1 else k*2^(t+2)+1) mem
    rw [←eq, if_neg miss] at h
    exact h
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes (coprime_block M hM lo hi) hF div)

end Erdos1052Crossing

namespace Erdos1052Crossing
open Finset

private theorem weight_one_le (p : ℕ) : 1 ≤ 1 + 5 / (p : ℚ) := by
  exact le_add_of_nonneg_right (by positivity)

private theorem menu_product_le (M : ℕ → Finset ℕ) (hM : M = (fun t : ℕ => match t with | 4 => ({65537} : Finset ℕ) | 6 => {274177} | 9 => {2424833} | 11 => {319489,974849} | 12 => {114689} | _ => ∅)) {t : ℕ} (ht : t ≠ 4) :
    (∏ z ∈ M t, (1 + 5 / (z : ℚ))) * (1 + 5 / (4000000 : ℚ))^26 ≤ 65542/65537 := by
  subst M
  dsimp only
  split <;> first | contradiction | norm_num

/-- The menu classification and a bound of 27 donors suffice for the
same uniform product bound as a single level-four Fermat prime. -/
theorem fermat_donor_product_le (M : ℕ → Finset ℕ) (hM : M = (fun t : ℕ => match t with | 4 => ({65537} : Finset ℕ) | 6 => {274177} | 9 => {2424833} | 11 => {319489,974849} | 12 => {114689} | _ => ∅)) {T : Finset ℕ} {t : ℕ} (hcard : T.card ≤ 27)
    (hsmall : ∀ q ∈ T, q ≤ 4000000 → q ∈ M t)
    (hfour : t = 4 → T ⊆ {65537}) :
    (∏ q ∈ T, (1+5/(q:ℚ))) ≤ 65542/65537 := by
  let W (p : ℕ) : ℚ := 1 + 5 / (p : ℚ)
  change (∏ q ∈ T, W q) ≤ _
  by_cases ht : t = 4
  · calc
      _ ≤ ∏ q ∈ ({65537} : Finset ℕ), W q :=
        prod_le_prod_of_subset_of_one_le (hfour ht)
          (fun q _ => zero_le_one.trans (weight_one_le q)) (fun q _ _ => weight_one_le q)
      _ ≤ _ := by norm_num [W]
  let A := T.filter (· ≤ 4000000)
  let B := T.filter (fun q => ¬ q ≤ 4000000)
  have splitT : (∏ q ∈ A, W q)*(∏ q ∈ B, W q) = ∏ q ∈ T, W q :=
    prod_filter_mul_prod_filter_not ..
  have smallBound : (∏ q ∈ A, W q) ≤ ∏ q ∈ M t, W q := by
    apply prod_le_prod_of_subset_of_one_le
    · intro q hq
      exact hsmall q (mem_filter.mp hq).1 (mem_filter.mp hq).2
    · exact fun q _ => zero_le_one.trans (weight_one_le q)
    · exact fun q _ _ => weight_one_le q
  have largeBound : (∏ q ∈ B, W q) ≤ W 4000000 ^ B.card := by
    rw [← prod_const]
    apply prod_le_prod (fun q _ => zero_le_one.trans (weight_one_le q))
    intro q hq
    have h := (mem_filter.mp hq).2
    have hz : 4000000 ≤ q := by omega
    unfold W
    gcongr
  have cards : A.card + B.card = T.card := card_filter_add_card_filter_not ..
  rw [← splitT]
  by_cases empty : A = ∅
  · rw [empty,prod_empty,one_mul]
    calc
      _ ≤ W 4000000 ^ B.card := largeBound
      _ ≤ W 4000000 ^ 27 := pow_le_pow_right₀ (weight_one_le _) (by omega)
      _ ≤ _ := by norm_num [W]
  · have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
    calc
      _ ≤ (∏ q ∈ M t, W q) * W 4000000^26 := by
        apply mul_le_mul smallBound
        · exact largeBound.trans (pow_le_pow_right₀ (weight_one_le _) (by omega))
        · exact prod_nonneg fun q _ => zero_le_one.trans (weight_one_le q)
        · exact prod_nonneg fun q _ => zero_le_one.trans (weight_one_le q)
      _ ≤ _ := menu_product_le M hM ht

/-- After removing a receiver and an above-square donor, the remaining
product alone must exceed the uniform Fermat bound. -/
theorem crossing_after_two_erasures {S : Finset ℕ} {r p : ℕ}
    (hrS : r ∈ S) (hpS : p ∈ S) (hne : p ≠ r)
    (hr : 15449 ≤ r) (hp : r^2 < p)
    (h : 2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ))) :
    65542/65537 < ∏ z ∈ (S.erase r).erase p, (1+5/(z:ℚ)) := by
  let W (p : ℕ) : ℚ := 1 + 5 / (p : ℚ)
  change (65542:ℚ)/65537 < ∏ z ∈ (S.erase r).erase p, W z
  change (2501:ℚ)/2500 < ∏ z ∈ S, W z at h
  by_contra! hb
  have hpe := mem_erase.mpr ⟨hne,hpS⟩
  rw [← mul_prod_erase S W hrS, ← mul_prod_erase (S.erase r) W hpe] at h
  have high : 15449^2 ≤ p := (Nat.pow_le_pow_left hr 2).trans hp.le
  have hrb : W r ≤ W 15449 := by
    have h' : (15449:ℚ) ≤ r := by exact_mod_cast hr
    unfold W
    gcongr
  have hpb : W p ≤ W (15449^2) := by
    have h' : ((15449^2:ℕ):ℚ) ≤ p := by exact_mod_cast high
    unfold W
    gcongr
  have leftover : 0 ≤ ∏ z ∈ (S.erase r).erase p, W z :=
    prod_nonneg fun z _ => zero_le_one.trans (weight_one_le z)
  have bound := mul_le_mul hrb
    (mul_le_mul hpb hb leftover (zero_le_one.trans (weight_one_le _)))
    (mul_nonneg (zero_le_one.trans (weight_one_le _)) leftover)
    (zero_le_one.trans (weight_one_le _))
  exact (by norm_num [W] : ¬ (2501:ℚ)/2500 < W 15449 * (W (15449^2) * (65542/65537)))
    (h.trans_le bound)

end Erdos1052Crossing

namespace Erdos1052Crossing
open Finset

theorem another_repeat {S : Finset ℕ} {r p t : ℕ} (ht : 4 ≤ t) (nt5 : t ≠ 5)
    (hrS : r ∈ S) (hpS : p ∈ S) (ne : p ≠ r) (c20 : S.card ≤ 20)
    (pr : ∀ q ∈ S, q.Prime) (high : 15449 ≤ r) (deep : r^2 < p)
    (thick : 2501/2500 < ∏z∈S, (1+5/(z:ℚ))) :
    ∃ z ∈ S, z ≠ r ∧ z ≠ p ∧ ¬ z ∣ 2^(2^t)+1 := by
  let M : ℕ → Finset ℕ := (fun t : ℕ => match t with | 4 => ({65537} : Finset ℕ) | 6 => {274177} | 9 => {2424833} | 11 => {319489,974849} | 12 => {114689} | _ => ∅)
  let T := (S.erase r).erase p
  have sub : T ⊆ S := fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have card : T.card ≤ 27 := (card_le_card sub).trans (c20.trans (by decide))
  have gap := crossing_after_two_erasures hrS hpS ne high deep thick
  by_contra! no
  have divides {z : ℕ} (hz : z ∈ T) : z ∣ 2^(2^t)+1 :=
    no z (sub hz) (mem_erase.mp (mem_erase.mp hz).2).1 (mem_erase.mp hz).1
  have small : ∀ q ∈ T, q ≤ 4000000 → q ∈ M t :=
    fun q hq b => prime_mem_tinyMenu M rfl (pr q (sub hq)) ht nt5 (divides hq) b
  have low : t = 4 → T ⊆ {65537} := by
    rintro rfl q hq
    exact mem_singleton.mpr (four_prime (pr q (sub hq)) (divides hq))
  exact (not_lt_of_ge (fermat_donor_product_le M rfl card small low)) gap

private lemma index_ne_five {a : ℕ} (ha : a ≠ 0) (hc : a % 64 ≠ 32) : a.factorization 2 ≠ 5 := by
  intro h
  have d32 : 32 ∣ a := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr (by omega : 5 ≤ a.factorization 2)
  have nd64 : ¬ 64 ∣ a := fun d => by
    have six := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp (show 2^6 ∣ a from d)
    omega
  omega

private lemma sole_seed {S : Finset ℕ} {r p q z : ℕ} (card : S.card = 3)
    (hr : r ∈ S) (hp : p ∈ S) (hq : q ∈ S) (hz : z ∈ S)
    (pr : p ≠ r) (qr : q ≠ r) (zr : z ≠ r) (zp : z ≠ p) (zq : z ≠ q) : q = p := by
  by_contra qp
  have sub : ({r,p,q,z} : Finset ℕ) ⊆ S := insert_subset hr (insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hz)))
  have bad := card_le_card sub
  simp [pr.symm,qr.symm,zr.symm,Ne.symm qp,zp.symm,zq.symm,card] at bad

end Erdos1052Crossing

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H1_R2

open Erdos1052Crossing
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3 (repeated_dyadic_seed)

/-- In a three-prime support the large receiver needs the donor itself to be the Fermat seed. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    S.card = 3 → ∀ p ∈ S, p ≠ r → r ^ 2 < p →
    r ∣ p ^ (n.factorization p % (r - 1)) + 1 → r ^ 2 ∣ p ^ (r - 1) - 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p)) →
    (15449 ≤ r → r % 4 ≠ 3 ∧ p % 3 = 2 ∧ Even (n.factorization p) ∧ p ∣ 2^(2^(padicValNat 2 n).factorization 2)+1 ∧ (∃ z ∈ S, z ≠ r ∧ z ≠ p ∧ ¬ z ∣ 2^(2^(padicValNat 2 n).factorization 2)+1)) →
    padicValNat r (p ^ (r - 1) - 1) ≤ B

/-- In a larger support there is a separate repeated prime outside the Fermat seed. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    4 ≤ S.card → ∀ p ∈ S, p ≠ r → r ^ 2 < p →
    r ∣ p ^ (n.factorization p % (r - 1)) + 1 → r ^ 2 ∣ p ^ (r - 1) - 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p)) →
    (15449 ≤ r → (∃ z ∈ S, z ≠ r ∧ z ≠ p ∧ ¬ z ∣ 2^(2^(padicValNat 2 n).factorization 2)+1)) →
    padicValNat r (p ^ (r - 1) - 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3.H1 := by
  classical
  intro h₁ h₂ r rsmall
  obtain ⟨B₁,b₁⟩ := h₁ r rsmall
  obtain ⟨B₂,b₂⟩ := h₂ r rsmall
  refine ⟨max B₁ B₂, ?_⟩
  intro n hn hns S hS adm thin h4 h3 five h7 h19 hN h16 h64 h31 low h223 h991 h1783 h48 thick c20 hr off donors c3 p hp ne big live deep oddDonor
  have value := Nat.factorization_def n Nat.prime_two
  have a0 : n.factorization 2 ≠ 0 := by
    rw [value]
    exact (lt_of_lt_of_le (by decide : 0 < 48) h48).ne'
  have a16 : 16 ∣ n.factorization 2 := by rwa [value]
  have index : 4 ≤ (n.factorization 2).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization a0).mp a16
  have nt5 := index_ne_five a0 (by rwa [value])
  have outside (high : 15449 ≤ r) := another_repeat index nt5 hr hp ne c20
    (fun z hz => ((hS z).mp hz).1) high big thick
  by_cases c4 : 4 ≤ S.card
  · apply le_trans _ (le_max_right B₁ B₂)
    apply b₂ n hn hns S hS adm thin h4 h3 five h7 h19 hN h16 h64 h31 low h223 h991 h1783 h48 thick c20 hr off donors c4 p hp ne big live deep oddDonor
    simpa only [value] using outside
  have card : S.card = 3 := le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge c4)) c3
  apply le_trans _ (le_max_left B₁ B₂)
  apply b₁ n hn hns S hS adm thin h4 h3 five h7 h19 hN h16 h64 h31 low h223 h991 h1783 h48 thick c20 hr off donors card p hp ne big live deep oddDonor
  intro high
  obtain ⟨z,hz,zr,zp,hnF⟩ := outside high
  have large : ∀ p ∈ S, 128 ≤ p := fun j hj => (adm j hj).1
  obtain ⟨q,hq,q3,_,qF,qSeed⟩ := repeated_dyadic_seed hn.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn) hS large five a0 a16
  have qr : q ≠ r := by rintro rfl; exact off (value ▸ qSeed)
  have zq : z ≠ q := fun eq => hnF (eq ▸ qF)
  have qp := sole_seed card hr hp hq hz ne qr zr zp zq
  subst q
  have parity := (hN S (Finset.Subset.refl S) (fun j hj => ⟨((hS j).mp hj).1,adm j hj⟩) thin).2 p hp q3
  have nf : r % 4 ≠ 3 := fun h => (by decide : ¬ (1:ℕ) = 2) ((oddDonor h).1.symm.trans q3)
  exact ⟨nf,q3,parity,by rwa [←value],z,hz,zr,zp,by rwa [←value]⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R3_H1_R2
