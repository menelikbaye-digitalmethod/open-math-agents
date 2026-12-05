import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2.H1.R1.H3
-- Credit: @Nif00

/-!
# Forest leaf-excess conservation for internal-supplied terminal primes

In the branch where `3` is the sole repeated odd prime of a unitary perfect number `n`, every
simple odd prime `r ∈ S = (n.primeFactors.erase 2).erase 3` has `v_r(n) = 1`, hence `r^2 ∤ 2n`.
Consequently `r` divides a unique factor of `(1 + 2^a)(1 + 3^e) ∏_{p ∈ S} (p + 1) = 2n`, giving a
disjoint decomposition of `S` into binary-seed primes `R₂`, ternary-seed primes `R₃`, and child
sets `ch(p) = {r ∈ S | r ∣ p + 1}` for `p ∈ S`.

Splitting `S` into terminal primes `L` (`ch(l) = ∅`) and non-terminal primes `S \ L` (`|ch(p)| ≥ 1`),
and subtracting the seed-supplied leaves `L ∩ R₂` and `L ∩ R₃` (already bounded by sibling steps
`H1` and `H2` of the parent reduction), yields the exact forest leaf-excess identity
(`non_seed_terminal_card_eq`):

  `|T₃| = |R₂ \ L| + |R₃ \ L| + ∑_{p ∈ S} (|ch(p)| - 1)`

where `T₃` is the set of terminal primes dividing `q + 1` for some `q ∈ S`. Earlier attempts
stalled because elements `l = 2^i * 3^j - 1 ∈ T₃` are leaves not directly constrained by the
congruence sieves on `a = v₂(n)` and `e = v₃(n)`. The exact identity rewrites `|T₃|` into:
- `H1`: non-terminal binary-seed primes `R₂ \ L` (directly subject to the `a`-sieve),
- `H2`: non-terminal ternary-seed primes `R₃ \ L` (directly subject to the `e`-sieve),
- `H3`: internal shift-branching excess `∑_{p ∈ S} (|ch(p)| - 1)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H3_R1

open scoped BigOperators Classical

/-- Non-terminal simple primes dividing the binary seed `1 + 2^a` are uniformly bounded in number. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun p => (∃ q ∈ S, q < p ∧ q ∣ p + 1) ∧ p ∣ 1 + 2 ^ n.factorization 2).card ≤ K

/-- Non-terminal simple primes dividing the ternary seed `1 + 3^e` are uniformly bounded in number. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun p => (∃ q ∈ S, q < p ∧ q ∣ p + 1) ∧ p ∣ 1 + 3 ^ n.factorization 3).card ≤ K

/-- Total internal shift-branching excess inside `S` is uniformly bounded. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    (∑ p ∈ S, ((S.filter fun r => r ∣ p + 1).card - 1)) ≤ K

/-- No simple prime `r ∈ S` can divide two distinct unitary factors `1 + a^(v_a(n))` and `1 + b^(v_b(n))`. -/
theorem no_double_unitary_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    {r a b : ℕ} (hr : r ∈ (n.primeFactors.erase 2).erase 3)
    (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors) (hab : a ≠ b)
    (hda : r ∣ 1 + a ^ n.factorization a) (hdb : r ∣ 1 + b ^ n.factorization b) : False := by
  have hr3 : r ≠ 3 := (Finset.mem_erase.mp hr).1
  have hr2 : r ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
  have hr_pf : r ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
  have hsub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hprod := Finset.prod_dvd_prod_of_subset ({a, b} : Finset ℕ) n.primeFactors
    (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair hab,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.prod_eq hn] at hprod
  have hsq2 : r ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hda hdb).trans hprod
  have hcop : (r ^ 2).Coprime 2 := ((Nat.coprime_primes hrp Nat.prime_two).mpr hr2).pow_left 2
  have hsqn : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq2
  exact hr3 ((hsq r).mp ⟨hrp, hr2, hsqn⟩)

/-- If a prime `r ∈ S` divides `1 + p^(v_p(n))` for `p ∈ {2, 3}`, then `p ∈ n.primeFactors`. -/
theorem seed_mem_primeFactors {n p r : ℕ} (_hn : Erdos1052.IsUnitaryPerfect n)
    (_hp : p.Prime) (hr : r ∈ (n.primeFactors.erase 2).erase 3)
    (hd : r ∣ 1 + p ^ n.factorization p) : p ∈ n.primeFactors := by
  have hr2 : r ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
  by_contra hnp
  have hfz : n.factorization p = 0 := by
    by_contra hnz
    exact hnp (Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr hnz)
  rw [hfz, pow_zero] at hd
  exact hr2 ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd)

/-- For `r, p ∈ S`, `r ∣ p + 1` forces `r < p` because both `r` and `p` are odd primes. -/
theorem child_lt_of_dvd {n r p : ℕ}
    (hr : r ∈ (n.primeFactors.erase 2).erase 3)
    (hp : p ∈ (n.primeFactors.erase 2).erase 3)
    (hd : r ∣ p + 1) : r < p := by
  have hr2 : r ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
  have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)).1
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  have hle : r ≤ p + 1 := Nat.le_of_dvd (by omega) hd
  obtain ⟨a, ha⟩ := hrp.odd_of_ne_two hr2
  obtain ⟨b, hb⟩ := hpp.odd_of_ne_two hp2
  have hne : r ≠ p := by
    rintro rfl
    exact hrp.not_dvd_one ((Nat.dvd_add_right (dvd_refl r)).mp hd)
  omega

/-- Exact in-degree-one cardinality decomposition of `S` across the two seeds and internal shifts. -/
theorem in_degree_one_card {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    let S := (n.primeFactors.erase 2).erase 3
    S.card =
      (S.filter fun r => r ∣ 1 + 2 ^ n.factorization 2).card +
      (S.filter fun r => r ∣ 1 + 3 ^ n.factorization 3).card +
      ∑ p ∈ S, (S.filter fun r => r ∣ p + 1).card := by
  set S := (n.primeFactors.erase 2).erase 3
  let R2 := S.filter fun r => r ∣ 1 + 2 ^ n.factorization 2
  let R3 := S.filter fun r => r ∣ 1 + 3 ^ n.factorization 3
  let ch : ℕ → Finset ℕ := fun p => S.filter fun r => r ∣ p + 1
  have h_unit_dvd {p r : ℕ} (hp : p ∈ S) (hd : r ∣ p + 1) : r ∣ 1 + p ^ n.factorization p := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.simple_of_mem hsq hp,
      pow_one, add_comm]
    exact hd
  have hdisj23 : Disjoint R2 R3 := by
    rw [Finset.disjoint_left]
    intro r hr2 hr3
    obtain ⟨hrS, hd2⟩ := Finset.mem_filter.mp hr2
    obtain ⟨_, hd3⟩ := Finset.mem_filter.mp hr3
    exact no_double_unitary_factor hn hsq hrS
      (seed_mem_primeFactors hn Nat.prime_two hrS hd2)
      (seed_mem_primeFactors hn Nat.prime_three hrS hd3)
      (by decide) hd2 hd3
  have hdisj_seed_ch : Disjoint (R2 ∪ R3) (S.biUnion ch) := by
    rw [Finset.disjoint_left]
    intro r hseed hbi
    obtain ⟨p, hpS, hrch⟩ := Finset.mem_biUnion.mp hbi
    obtain ⟨hrS, hdp⟩ := Finset.mem_filter.mp hrch
    have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpS).1
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hpS)).1
    have hp_pf : p ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
    rcases Finset.mem_union.mp hseed with hr2 | hr3
    · obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hr2
      exact no_double_unitary_factor hn hsq hrS
        (seed_mem_primeFactors hn Nat.prime_two hrS hd2) hp_pf hp2.symm hd2 (h_unit_dvd hpS hdp)
    · obtain ⟨_, hd3⟩ := Finset.mem_filter.mp hr3
      exact no_double_unitary_factor hn hsq hrS
        (seed_mem_primeFactors hn Nat.prime_three hrS hd3) hp_pf hp3.symm hd3 (h_unit_dvd hpS hdp)
  have hpair : (S : Set ℕ).PairwiseDisjoint ch := by
    intro p1 hp1 p2 hp2 hne
    refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
    obtain ⟨hrS, hd1⟩ := Finset.mem_filter.mp hr1
    obtain ⟨_, hd2⟩ := Finset.mem_filter.mp hr2
    have hp1_pf : p1 ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp1)
    have hp2_pf : p2 ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2)
    exact no_double_unitary_factor hn hsq hrS hp1_pf hp2_pf hne
      (h_unit_dvd hp1 hd1) (h_unit_dvd hp2 hd2)
  have heq : S = (R2 ∪ R3) ∪ S.biUnion ch := by
    ext r
    simp only [R2, R3, ch, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro hrS
      rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.supplied hn hsq hrS with
        hd2 | hd3 | ⟨q, hqS, _, hdq⟩
      · exact Or.inl (Or.inl ⟨hrS, hd2⟩)
      · exact Or.inl (Or.inr ⟨hrS, hd3⟩)
      · exact Or.inr ⟨q, hqS, hrS, hdq⟩
    · rintro ((⟨hrS, _⟩ | ⟨hrS, _⟩) | ⟨_, _, hrS, _⟩) <;> exact hrS
  calc S.card
      = ((R2 ∪ R3) ∪ S.biUnion ch).card := congrArg Finset.card heq
    _ = (R2 ∪ R3).card + (S.biUnion ch).card := Finset.card_union_of_disjoint hdisj_seed_ch
    _ = R2.card + R3.card + ∑ p ∈ S, (ch p).card := by
          rw [Finset.card_union_of_disjoint hdisj23, Finset.card_biUnion hpair]

/-- Exact forest leaf-excess identity expressing internal-supplied terminal primes via
non-terminal seed primes and shift-branching excess. -/
theorem non_seed_terminal_card_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun l => (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) ∧ ∃ q ∈ S, q ≠ l ∧ l ∣ q + 1).card =
      (S.filter fun p => (∃ q ∈ S, q < p ∧ q ∣ p + 1) ∧ p ∣ 1 + 2 ^ n.factorization 2).card +
      (S.filter fun p => (∃ q ∈ S, q < p ∧ q ∣ p + 1) ∧ p ∣ 1 + 3 ^ n.factorization 3).card +
      ∑ p ∈ S, ((S.filter fun r => r ∣ p + 1).card - 1) := by
  set S := (n.primeFactors.erase 2).erase 3
  let isTerm : ℕ → Prop := fun l => ∀ q ∈ S, ¬ (q < l ∧ q ∣ l + 1)
  let L := S.filter isTerm
  let N := S.filter fun p => ∃ q ∈ S, q < p ∧ q ∣ p + 1
  let R2 := S.filter fun r => r ∣ 1 + 2 ^ n.factorization 2
  let R3 := S.filter fun r => r ∣ 1 + 3 ^ n.factorization 3
  let R2L := S.filter fun l => isTerm l ∧ l ∣ 1 + 2 ^ n.factorization 2
  let R2N := S.filter fun p => (∃ q ∈ S, q < p ∧ q ∣ p + 1) ∧ p ∣ 1 + 2 ^ n.factorization 2
  let R3L := S.filter fun l => isTerm l ∧ l ∣ 1 + 3 ^ n.factorization 3
  let R3N := S.filter fun p => (∃ q ∈ S, q < p ∧ q ∣ p + 1) ∧ p ∣ 1 + 3 ^ n.factorization 3
  let T3 := S.filter fun l => isTerm l ∧ ∃ q ∈ S, q ≠ l ∧ l ∣ q + 1
  let ch : ℕ → Finset ℕ := fun p => S.filter fun r => r ∣ p + 1
  have hindeg := in_degree_one_card hn hsq
  change S.card = R2.card + R3.card + ∑ p ∈ S, (ch p).card at hindeg
  have hSLN_disj : Disjoint L N := by
    rw [Finset.disjoint_left]
    intro p hpL hpN
    obtain ⟨_, ht⟩ := Finset.mem_filter.mp hpL
    obtain ⟨_, q, hqS, hql, hqd⟩ := Finset.mem_filter.mp hpN
    exact ht q hqS ⟨hql, hqd⟩
  have hSLN_eq : S = L ∪ N := by
    ext p
    simp only [L, N, isTerm, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpS
      by_cases ht : ∀ q ∈ S, ¬ (q < p ∧ q ∣ p + 1)
      · exact Or.inl ⟨hpS, ht⟩
      · simp only [not_forall, Classical.not_not] at ht
        obtain ⟨q, hqS, hqp⟩ := ht
        exact Or.inr ⟨hpS, ⟨q, hqS, hqp⟩⟩
    · rintro (⟨hpS, _⟩ | ⟨hpS, _⟩) <;> exact hpS
  have hS_card : S.card = L.card + N.card := by
    rw [hSLN_eq, Finset.card_union_of_disjoint hSLN_disj]
  have hch_split : ∀ p ∈ S,
      (ch p).card = (if ∃ q ∈ S, q < p ∧ q ∣ p + 1 then 1 else 0) + ((ch p).card - 1) := by
    intro p hpS
    split_ifs with hex
    · obtain ⟨q, hqS, _, hqd⟩ := hex
      have hpos : 0 < (ch p).card := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqS, hqd⟩⟩
      omega
    · have hempty : ch p = ∅ := by
        ext q
        simp only [ch, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hqS, hqd⟩
        exact hex ⟨q, hqS, child_lt_of_dvd hqS hpS hqd, hqd⟩
      simp [hempty]
  have hch_sum : ∑ p ∈ S, (ch p).card = N.card + ∑ p ∈ S, ((ch p).card - 1) := by
    rw [Finset.sum_congr rfl hch_split, Finset.sum_add_distrib, ← Finset.card_filter]
  have hR2_disj : Disjoint R2L R2N := by
    rw [Finset.disjoint_left]
    intro p hpL hpN
    obtain ⟨_, ht, _⟩ := Finset.mem_filter.mp hpL
    obtain ⟨_, ⟨q, hqS, hql, hqd⟩, _⟩ := Finset.mem_filter.mp hpN
    exact ht q hqS ⟨hql, hqd⟩
  have hR2_eq : R2 = R2L ∪ R2N := by
    ext p
    simp only [R2, R2L, R2N, isTerm, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hpS, hd⟩
      by_cases ht : ∀ q ∈ S, ¬ (q < p ∧ q ∣ p + 1)
      · exact Or.inl ⟨hpS, ht, hd⟩
      · simp only [not_forall, Classical.not_not] at ht
        obtain ⟨q, hqS, hqp⟩ := ht
        exact Or.inr ⟨hpS, ⟨q, hqS, hqp⟩, hd⟩
    · rintro (⟨hpS, _, hd⟩ | ⟨hpS, _, hd⟩) <;> exact ⟨hpS, hd⟩
  have hR2_card : R2.card = R2L.card + R2N.card := by
    rw [hR2_eq, Finset.card_union_of_disjoint hR2_disj]
  have hR3_disj : Disjoint R3L R3N := by
    rw [Finset.disjoint_left]
    intro p hpL hpN
    obtain ⟨_, ht, _⟩ := Finset.mem_filter.mp hpL
    obtain ⟨_, ⟨q, hqS, hql, hqd⟩, _⟩ := Finset.mem_filter.mp hpN
    exact ht q hqS ⟨hql, hqd⟩
  have hR3_eq : R3 = R3L ∪ R3N := by
    ext p
    simp only [R3, R3L, R3N, isTerm, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hpS, hd⟩
      by_cases ht : ∀ q ∈ S, ¬ (q < p ∧ q ∣ p + 1)
      · exact Or.inl ⟨hpS, ht, hd⟩
      · simp only [not_forall, Classical.not_not] at ht
        obtain ⟨q, hqS, hqp⟩ := ht
        exact Or.inr ⟨hpS, ⟨q, hqS, hqp⟩, hd⟩
    · rintro (⟨hpS, _, hd⟩ | ⟨hpS, _, hd⟩) <;> exact ⟨hpS, hd⟩
  have hR3_card : R3.card = R3L.card + R3N.card := by
    rw [hR3_eq, Finset.card_union_of_disjoint hR3_disj]
  have hL23_disj : Disjoint R2L R3L := by
    rw [Finset.disjoint_left]
    intro l hl2 hl3
    obtain ⟨hlS, _, hd2⟩ := Finset.mem_filter.mp hl2
    obtain ⟨_, _, hd3⟩ := Finset.mem_filter.mp hl3
    exact no_double_unitary_factor hn hsq hlS
      (seed_mem_primeFactors hn Nat.prime_two hlS hd2)
      (seed_mem_primeFactors hn Nat.prime_three hlS hd3)
      (by decide) hd2 hd3
  have hLT3_disj : Disjoint (R2L ∪ R3L) T3 := by
    rw [Finset.disjoint_left]
    intro l hseed hlT
    obtain ⟨hlS, _, q, hqS, _, hdq⟩ := Finset.mem_filter.mp hlT
    have hq3 : q ≠ 3 := (Finset.mem_erase.mp hqS).1
    have hq2 : q ≠ 2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hqS)).1
    have hq_pf : q ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqS)
    have hdq_unit : l ∣ 1 + q ^ n.factorization q := by
      rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.simple_of_mem hsq hqS,
        pow_one, add_comm]
      exact hdq
    rcases Finset.mem_union.mp hseed with hl2 | hl3
    · obtain ⟨_, _, hd2⟩ := Finset.mem_filter.mp hl2
      exact no_double_unitary_factor hn hsq hlS
        (seed_mem_primeFactors hn Nat.prime_two hlS hd2) hq_pf hq2.symm hd2 hdq_unit
    · obtain ⟨_, _, hd3⟩ := Finset.mem_filter.mp hl3
      exact no_double_unitary_factor hn hsq hlS
        (seed_mem_primeFactors hn Nat.prime_three hlS hd3) hq_pf hq3.symm hd3 hdq_unit
  have hL_eq : L = (R2L ∪ R3L) ∪ T3 := by
    ext l
    simp only [L, R2L, R3L, T3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hlS, ht⟩
      rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.supplied hn hsq hlS with
        hd2 | hd3 | hq
      · exact Or.inl (Or.inl ⟨hlS, ht, hd2⟩)
      · exact Or.inl (Or.inr ⟨hlS, ht, hd3⟩)
      · exact Or.inr ⟨hlS, ht, hq⟩
    · rintro ((⟨hlS, ht, _⟩ | ⟨hlS, ht, _⟩) | ⟨hlS, ht, _⟩) <;> exact ⟨hlS, ht⟩
  have hL_card : L.card = R2L.card + R3L.card + T3.card := by
    rw [hL_eq, Finset.card_union_of_disjoint hLT3_disj, Finset.card_union_of_disjoint hL23_disj]
  change T3.card = R2N.card + R3N.card + ∑ p ∈ S, ((ch p).card - 1)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1.H3 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩
  refine ⟨K1 + K2 + K3, fun n hn hsq he1 he2 hd1 hd2 hd3 hd4 => ?_⟩
  have a1 := h1 n hn hsq he1 he2 hd1 hd2 hd3 hd4
  have a2 := h2 n hn hsq he1 he2 hd1 hd2 hd3 hd4
  have a3 := h3 n hn hsq he1 he2 hd1 hd2 hd3 hd4
  simp only at a1 a2 a3 ⊢
  rw [non_seed_terminal_card_eq hn hsq]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H3_R1
