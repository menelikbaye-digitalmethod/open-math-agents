import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

/-!
# The `4 ∣ a` branch split by the cause of non-admissibility, with seed primes `1 mod 16`

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3` (bounding `a = padicValNat 2 n` over
unitary perfect `n` with at least two repeated odd primes forming a non-admissible set `S`, in the
residue class `4 ∣ a`).

Two facts are proved here and handed to every branch:
* every prime `q ∣ 2 ^ a + 1` satisfies `q % 16 = 1` (the parent gives `q % 8 = 1`, so `2` is a
  square `y * y` modulo `q`, and then `y ^ (a / 4)` has order `16` in `(ZMod q)ˣ`);
* every such `q` divides `n` (as `2 ^ a + 1 ∣ 2 * n` and `q` is odd).

The non-admissibility hypothesis is then split by its cause:
* `H1`: some repeated prime is below `128`;
* `H2`: all repeated primes are at least `128`, but one is below `S.card + 3`, so `126 ≤ S.card`;
* `H3`: both size conditions hold and only the weight product exceeds `2101 / 2097`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3
-- Credit: @survexman

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3 (mod_eight_of_dvd_two_pow_four_mul_add_one
  seed_dvd_two_mul)

/-- Small repeated prime: some `z ∈ S` is below `128`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < 128) →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

/-- Crowded kernel: all repeated primes are at least `128`, one of them is below `S.card + 3`,
hence there are at least `126` repeated odd primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 126 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z) → (∃ z ∈ S, z < S.card + 3) →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

/-- Heavy kernel: both size conditions hold and the weight product exceeds `2101 / 2097`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    2101 / 2097 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

/-- For `4 ∣ a`, `4 ≤ a`, every prime divisor of `2 ^ a + 1` is `1 mod 16`. -/
lemma mod_sixteen_of_dvd_two_pow_four_mul_add_one {q a : ℕ} (hq : q.Prime) (ha : 4 ≤ a)
    (h4 : 4 ∣ a) (hdvd : q ∣ 2 ^ a + 1) : q % 16 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h8 : q % 8 = 1 := mod_eight_of_dvd_two_pow_four_mul_add_one hq ha h4 hdvd
  have hq2 : q ≠ 2 := by rintro rfl; omega
  obtain ⟨y, hy⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
  obtain ⟨k, rfl⟩ := h4
  have hcast : ((2 ^ (4 * k) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hcast
  have hneg : (y ^ k) ^ 8 = -1 := by
    have h1 : (y ^ k) ^ 8 = (y * y) ^ (4 * k) := by ring
    rw [h1, ← hy]
    exact eq_neg_of_add_eq_zero_left hcast
  have hone : (1 : ZMod q) ≠ -1 := by
    intro heq
    have h2z : (2 : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        nth_rewrite 2 [heq]
        exact add_neg_cancel 1
      simpa [one_add_one_eq_two] using this
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2dvd).symm
  have hne0 : y ^ k ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 8 ≠ 0)] at hneg
    have h01 : (0 : ZMod q) = 1 := by
      have := congrArg Neg.neg hneg
      simp at this
    exact zero_ne_one h01
  let u : (ZMod q)ˣ := Units.mk0 (y ^ k) hne0
  have hu8 : u ^ 8 = -1 := Units.ext (by simpa [u] using hneg)
  have hu16 : u ^ 16 = 1 := by
    calc
      u ^ 16 = (u ^ 8) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hu8]
      _ = 1 := Units.ext (by simp)
  have hne1 : u ^ 8 ≠ 1 := by
    rw [hu8]
    intro heq
    have hval := congrArg Units.val heq
    simp only [Units.val_neg, Units.val_one] at hval
    exact hone hval.symm
  have hord : orderOf u = 16 := by
    have hd : orderOf u ∣ 2 ^ 4 := orderOf_dvd_of_pow_eq_one hu16
    have hnd : ¬ orderOf u ∣ 2 ^ 3 := fun h => hne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hj4 : j = 4 := by
      by_contra hne
      exact hnd (hjeq ▸ pow_dvd_pow 2 (by omega : j ≤ 3))
    rw [hjeq, hj4]
    norm_num
  have hdiv : 16 ∣ Fintype.card (ZMod q)ˣ := by
    rw [← hord]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdiv
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H3 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn S hS hcard hnot ha4 h4dvd hbud _ _ _
  have hseed := seed_dvd_two_mul hn (by omega : 1 ≤ padicValNat 2 n)
  have hq16 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n := by
    intro q hq hd
    have h16 := mod_sixteen_of_dvd_two_pow_four_mul_add_one hq ha4 h4dvd hd
    refine ⟨h16, (hq.dvd_mul.mp (hd.trans hseed)).resolve_left ?_⟩
    intro h2
    have := Nat.le_of_dvd (by decide) h2
    have := hq.two_le
    omega
  by_cases hsmall : ∃ z ∈ S, z < 128
  · exact (hA₁ n hn S hS hcard hsmall ha4 h4dvd hbud hq16).trans (le_max_left _ _)
  · have hbig : ∀ z ∈ S, 128 ≤ z := fun z hz => by
      by_contra hlt
      exact hsmall ⟨z, hz, by omega⟩
    by_cases hcrowd : ∃ z ∈ S, z < S.card + 3
    · have h126 : 126 ≤ S.card := by
        obtain ⟨z, hz, hlt⟩ := hcrowd
        have := hbig z hz
        omega
      exact (hA₂ n hn S hS h126 hbig hcrowd ha4 h4dvd hbud hq16).trans
        ((le_max_left A₂ A₃).trans (le_max_right A₁ _))
    · have hside : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
        ⟨hbig z hz, by
          by_contra hlt
          exact hcrowd ⟨z, hz, by omega⟩⟩
      have hheavy : 2101 / 2097 <
          ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
        by_contra hle
        exact hnot ⟨hside, not_lt.mp hle⟩
      exact (hA₃ n hn S hS hcard hside hheavy ha4 h4dvd hbud hq16).trans
        ((le_max_right A₂ A₃).trans (le_max_right A₁ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1
