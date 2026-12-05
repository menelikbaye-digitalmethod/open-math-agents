import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
# Repeated support for the high half-orders divisible by three

Additional divisors of the binary seed force repeated components when their
first powers would spend a small prime already allocated in the unitary
product. The same obstruction rules out exact two-adic valuations of their
exponents. In two classes, an odd exponent forces a further repeated
component down the successor chain.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1

def H1 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      (∃ (d m : ℕ) (L : List (ℕ × ℕ)), (r,d,m,L) ∈ [(12289, 3072, 2, [(12289, 8)]),
          (76801, 19200, 3, [(76801, 128), (1689601, 4)]),
          (86017, 21504, 3, [(12289, 8), (86017, 4)]),
          (95233, 23808, 2, [(95233, 4)]),
          (101377, 2304, 2, [(101377, 4)]),
          (147457, 9216, 3, [(12289, 8), (147457, 4)])] ∧
        padicValNat 2 n % (2 * d) = d ∧ m ≤ S.card ∧
        ∀ v ∈ L, v.1 ∈ S ∧ v.2 ∣ n.factorization v.1) →
      padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      (∃ (d m : ℕ) (L : List (ℕ × ℕ)), (r,d,m,L) ∈ [(64513, 16128, 4, [(64513, 1), (101377, 4), (1376257, 4)]),
          (79873, 19968, 4, [(79873, 1), (2424833, 4), (3993601, 64)])] ∧
        padicValNat 2 n % (2 * d) = d ∧ m ≤ S.card ∧
        ∀ v ∈ L, v.1 ∈ S ∧ v.2 ∣ n.factorization v.1) →

      (r = 64513 → (Even (n.factorization 64513) → 16 ∣ n.factorization 64513) ∧
        (Odd (n.factorization 64513) → 32257 ∈ S ∧ 8 ∣ n.factorization 32257 ∧ 5 ≤ S.card)) →
      (r = 79873 → (Even (n.factorization 79873) → 64 ∣ n.factorization 79873) ∧
        (Odd (n.factorization 79873) → 39937 ∈ S ∧ 64 ∣ n.factorization 39937 ∧ 5 ≤ S.card)) →
      padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ r : ℕ,
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      (∃ (d m : ℕ) (L : List (ℕ × ℕ)), (r,d,m,L) ∈ [(119809, 29952, 4, [(13313, 8), (39937, 64), (101377, 4), (119809, 16)]),
          (184321, 46080, 4, [(12289, 8), (40961, 2), (147457, 4), (184321, 256)]),
          (187393, 46848, 5, [(187393, 8), (812033, 32), (2810881, 128), (6433793, 4)])] ∧
        padicValNat 2 n % (2 * d) = d ∧ m ≤ S.card ∧
        ∀ v ∈ L, v.1 ∈ S ∧ v.2 ∣ n.factorization v.1) →
      padicValNat 2 n ≤ A

section
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem repeated_floor {S : Finset ℕ} (hcard : 2 ≤ S.card)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) :
    ∀ p ∈ S, 2626 ≤ p := by
  let weight := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have hc : (2 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hden {p : ℕ} (hp : p ∈ S) : 0 < (p : ℚ) - 2 - (S.card : ℚ) := by
    have hd : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hdom p hp
    linarith only [hd]
  have hw : ∀ p ∈ S, 1 ≤ weight p := by
    intro p hp
    apply (le_div_iff₀ (hden hp)).2
    linarith only [hc]
  intro p hp
  have hwp : weight p ≤ (2101 : ℚ) / 2097 := calc
    _ ≤ ∏ q ∈ S, weight q := by
      rw [← Finset.mul_prod_erase S weight hp]
      exact le_mul_of_one_le_right (zero_le_one.trans (hw p hp))
        (Finset.one_le_prod fun q hq => hw q (Finset.mem_of_mem_erase hq))
    _ ≤ _ := hcap
  have hineq : (p : ℚ) + 1 ≤ 2101 / 2097 * ((p : ℚ) - 2 - (S.card : ℚ)) :=
    (div_le_iff₀ (hden hp)).1 hwp
  by_contra! hsmall
  have hb : (p : ℚ) ≤ 2625 := by exact_mod_cast Nat.le_of_lt_succ hsmall
  linarith only [hineq, hc, hb]

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem no_repeated_small_supplier {n b q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 2626 ≤ p) (hb : b.Prime) (hb2 : b ≠ 2) (hbd : b ∣ n) (hbmin : b < 2626)
    (hq : q.Prime) (hqd : q ∣ n) (hqb : q ≠ b)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcmin : c < 2626)
    (hsrc : c ∣ b + 1) (hdup : c ∣ q ^ n.factorization q + 1) : False := by
  let f := fun x : ℕ => 1 + x ^ n.factorization x
  have hbout : b ∉ S := fun hh => (not_le_of_gt hbmin) (hmin _ hh)
  have he := simple_factorization hn.2.ne' hS hb hb2 hbd hbout
  have hbmem := Nat.mem_primeFactors.mpr ⟨hb, hbd, hn.2.ne'⟩
  have hqmem := Finset.mem_erase.mpr ⟨hqb, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩⟩
  have hfirst : c ∣ f b := by simpa [f, he, add_comm] using hsrc
  have hsecond : c ∣ ∏ x ∈ n.primeFactors.erase b, f x :=
    (by simpa only [f, add_comm] using hdup : c ∣ f q).trans (Finset.dvd_prod_of_mem f hqmem)
  have hsq : c ^ 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f hbmem]
    simpa [pow_two] using mul_dvd_mul hfirst hsecond
  have hcop : (c ^ 2).Coprime 2 :=
    (hc.coprime_iff_not_dvd.mpr
      (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))).pow_left 2
  have hcn : c ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  exact (not_le_of_gt hcmin) (hmin _ ((hS c).mpr ⟨hc, hc2, hcn⟩))

private theorem seed_two_dvd {n : ℕ} (ha : 0 < padicValNat 2 n) : 2 ∣ n := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_def n Nat.prime_two]
  exact ha.ne'

private theorem member_after_excluding_simple {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hno : n.factorization q ≠ 1) : q ∈ S := by
  by_contra h
  exact hno (simple_factorization hn hS hq hq2 hd h)

private theorem add_residue_two {S T : Finset ℕ} (hsub : T ⊆ S)
    (hT : ∀ q ∈ T, q % 3 = 1) (h2 : ∃ q ∈ S, q % 3 = 2) :
    T.card + 1 ≤ S.card := by
  obtain ⟨q,hq, hq2⟩ := h2
  have hnot : q ∉ T := fun hx => by have := hT q hx; omega
  simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card (Finset.insert_subset hq hsub)

private theorem add_from_product {S T : Finset ℕ} (hsub : T ⊆ S)
    (hT : (∏ q ∈ T, (1 + 5 / (q : ℚ))) ≤ 2501 / 2500)
    (hS : (2501 : ℚ) / 2500 < ∏ q ∈ S, (1 + 5 / (q : ℚ))) :
    T.card + 1 ≤ S.card := by
  by_contra! h
  have heq := Finset.eq_of_subset_of_card_le hsub (Nat.le_of_lt_succ h)
  exact hS.not_ge (heq ▸ hT)


private theorem squareResidue_spec (p b k : ℕ) :
    ((Nat.rec (b % p) (fun _ r : ℕ => r ^ 2 % p) k : ℕ) : ZMod p) =
      (b : ZMod p) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (((Nat.rec (b % p) (fun _ r : ℕ => r ^ 2 % p) k : ℕ) ^ 2 % p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_pow, ih, pow_succ (2 : ℕ), pow_mul]

private theorem square_power_dvd {p b k : ℕ}
    (h : Nat.rec (b % p) (fun _ r : ℕ => r ^ 2 % p) k + 1 = p) :
    p ∣ b ^ (2 ^ k : ℕ) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  change (b : ZMod p) ^ (2 ^ k : ℕ) + 1 = 0
  rw [← squareResidue_spec p b k, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]

private theorem lift_half_order {b d e q : ℕ} (hr : e % (2 * d) = d) (hq : q ∣ b ^ d + 1) :
    q ∣ b ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hh := Nat.div_add_mod e (2 * d)
    rw [hr] at hh
    nlinarith only [hh]
  have ht := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1
    (n := 2 * (e / (2 * d)) + 1) ⟨_, rfl⟩
  rw [one_pow, ← pow_mul, ← he] at ht
  exact hq.trans ht

private theorem next_residue {e d : ℕ} (hd : d ∣ e) :
    e % (2 * d) = d ∨ 2 * d ∣ e := by
  obtain ⟨t, ht⟩ := hd
  have hsplit : e = (2 * d) * (t / 2) + (t % 2) * d := calc
    e = d * t := ht
    _ = d * (t % 2 + 2 * (t / 2)) := congrArg (d * ·) (Nat.mod_add_div t 2).symm
    _ = _ := by ring
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · exact Or.inr ⟨t / 2, by simpa [h] using hsplit⟩
  · left
    by_cases hz : d = 0
    · simp [hz, ht]
    rw [h, one_mul, add_comm] at hsplit
    rw [hsplit, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)

private theorem bump_residue {e d : ℕ} (hd : d ∣ e) (hx : e % (2 * d) ≠ d) :
    2 * d ∣ e :=
  (next_residue hd).resolve_left hx


private theorem prime_1376257 : Nat.Prime 1376257 := by
  refine lucas_primality 1376257 (5 : ZMod 1376257) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1376257) (a := 5)
      (e1 := 0) (e2 := 1376256) (r1 := 1) (r2 := 1)
      [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1376257 - 1 = 2^16 * 3 * 7 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1376257 - 1) / 7 = 196608 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1376257) (a := 5)
        (e1 := 0) (e2 := 196608) (r1 := 1) (r2 := 1159947)
        [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 1376257) ^ 196608 = ((1159947 : ℕ) : ZMod 1376257) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1376257 - 1) / 3 = 458752 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1376257) (a := 5)
        (e1 := 0) (e2 := 458752) (r1 := 1) (r2 := 216821)
        [true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (5 : ZMod 1376257) ^ 458752 = ((216821 : ℕ) : ZMod 1376257) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1376257 - 1) / 2 = 688128 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1376257) (a := 5)
      (e1 := 0) (e2 := 688128) (r1 := 1) (r2 := 1376256)
      [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (5 : ZMod 1376257) ^ 688128 = ((1376256 : ℕ) : ZMod 1376257) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_1689601 : Nat.Prime 1689601 := by
  refine lucas_primality 1689601 (17 : ZMod 1689601) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 1689601) (a := 17)
      (e1 := 0) (e2 := 1689600) (r1 := 1) (r2 := 1)
      [true, true, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 1689601 - 1 = 2^11 * 3 * 5^2 * 11 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1689601 - 1) / 11 = 153600 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1689601) (a := 17)
        (e1 := 0) (e2 := 153600) (r1 := 1) (r2 := 1642465)
        [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (17 : ZMod 1689601) ^ 153600 = ((1642465 : ℕ) : ZMod 1689601) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (1689601 - 1) / 5 = 337920 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1689601) (a := 17)
        (e1 := 0) (e2 := 337920) (r1 := 1) (r2 := 464309)
        [true, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (17 : ZMod 1689601) ^ 337920 = ((464309 : ℕ) : ZMod 1689601) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (1689601 - 1) / 3 = 563200 by norm_num]
      have proof0 := zmod_pow_chunk (p := 1689601) (a := 17)
        (e1 := 0) (e2 := 563200) (r1 := 1) (r2 := 1412477)
        [true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (17 : ZMod 1689601) ^ 563200 = ((1412477 : ℕ) : ZMod 1689601) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (1689601 - 1) / 2 = 844800 by norm_num]
    have proof0 := zmod_pow_chunk (p := 1689601) (a := 17)
      (e1 := 0) (e2 := 844800) (r1 := 1) (r2 := 1689600)
      [true, true, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (17 : ZMod 1689601) ^ 844800 = ((1689600 : ℕ) : ZMod 1689601) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_2424833 : Nat.Prime 2424833 := by
  refine lucas_primality 2424833 (3 : ZMod 2424833) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 2424833) (a := 3)
      (e1 := 0) (e2 := 2424832) (r1 := 1) (r2 := 1)
      [true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 2424833 - 1 = 2^16 * 37 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2424833 - 1) / 37 = 65536 by norm_num]
      have proof0 := zmod_pow_chunk (p := 2424833) (a := 3)
        (e1 := 0) (e2 := 65536) (r1 := 1) (r2 := 2139377)
        [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 2424833) ^ 65536 = ((2139377 : ℕ) : ZMod 2424833) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (2424833 - 1) / 2 = 1212416 by norm_num]
    have proof0 := zmod_pow_chunk (p := 2424833) (a := 3)
      (e1 := 0) (e2 := 1212416) (r1 := 1) (r2 := 2424832)
      [true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 2424833) ^ 1212416 = ((2424832 : ℕ) : ZMod 2424833) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_3993601 : Nat.Prime 3993601 := by
  refine lucas_primality 3993601 (11 : ZMod 3993601) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 3993601) (a := 11)
      (e1 := 0) (e2 := 3993600) (r1 := 1) (r2 := 1)
      [true, true, true, true, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 3993601 - 1 = 2^12 * 3 * 5^2 * 13 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (3993601 - 1) / 13 = 307200 by norm_num]
      have proof0 := zmod_pow_chunk (p := 3993601) (a := 11)
        (e1 := 0) (e2 := 307200) (r1 := 1) (r2 := 1567134)
        [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (11 : ZMod 3993601) ^ 307200 = ((1567134 : ℕ) : ZMod 3993601) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (3993601 - 1) / 5 = 798720 by norm_num]
      have proof0 := zmod_pow_chunk (p := 3993601) (a := 11)
        (e1 := 0) (e2 := 798720) (r1 := 1) (r2 := 298388)
        [true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (11 : ZMod 3993601) ^ 798720 = ((298388 : ℕ) : ZMod 3993601) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (3993601 - 1) / 3 = 1331200 by norm_num]
      have proof0 := zmod_pow_chunk (p := 3993601) (a := 11)
        (e1 := 0) (e2 := 1331200) (r1 := 1) (r2 := 1194088)
        [true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (11 : ZMod 3993601) ^ 1331200 = ((1194088 : ℕ) : ZMod 3993601) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (3993601 - 1) / 2 = 1996800 by norm_num]
    have proof0 := zmod_pow_chunk (p := 3993601) (a := 11)
      (e1 := 0) (e2 := 1996800) (r1 := 1) (r2 := 3993600)
      [true, true, true, true, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (11 : ZMod 3993601) ^ 1996800 = ((3993600 : ℕ) : ZMod 3993601) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_2810881 : Nat.Prime 2810881 := by
  refine lucas_primality 2810881 (7 : ZMod 2810881) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 2810881) (a := 7)
      (e1 := 0) (e2 := 2810880) (r1 := 1) (r2 := 1)
      [true, false, true, false, true, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 2810881 - 1 = 2^10 * 3^2 * 5 * 61 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2810881 - 1) / 61 = 46080 by norm_num]
      have proof0 := zmod_pow_chunk (p := 2810881) (a := 7)
        (e1 := 0) (e2 := 46080) (r1 := 1) (r2 := 991915)
        [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (7 : ZMod 2810881) ^ 46080 = ((991915 : ℕ) : ZMod 2810881) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (2810881 - 1) / 5 = 562176 by norm_num]
      have proof0 := zmod_pow_chunk (p := 2810881) (a := 7)
        (e1 := 0) (e2 := 562176) (r1 := 1) (r2 := 1956062)
        [true, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (7 : ZMod 2810881) ^ 562176 = ((1956062 : ℕ) : ZMod 2810881) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (2810881 - 1) / 3 = 936960 by norm_num]
      have proof0 := zmod_pow_chunk (p := 2810881) (a := 7)
        (e1 := 0) (e2 := 936960) (r1 := 1) (r2 := 700799)
        [true, true, true, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (7 : ZMod 2810881) ^ 936960 = ((700799 : ℕ) : ZMod 2810881) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (2810881 - 1) / 2 = 1405440 by norm_num]
    have proof0 := zmod_pow_chunk (p := 2810881) (a := 7)
      (e1 := 0) (e2 := 1405440) (r1 := 1) (r2 := 2810880)
      [true, false, true, false, true, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (7 : ZMod 2810881) ^ 1405440 = ((2810880 : ℕ) : ZMod 2810881) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


private theorem prime_6433793 : Nat.Prime 6433793 := by
  refine lucas_primality 6433793 (3 : ZMod 6433793) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 6433793) (a := 3)
      (e1 := 0) (e2 := 3216896) (r1 := 1) (r2 := 6433792)
      [true, true, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 6433793) (a := 3)
      (e1 := 3216896) (e2 := 6433792) (r1 := 6433792) (r2 := 1)
      [false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 6433793 - 1 = 2^10 * 61 * 103 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6433793 - 1) / 103 = 62464 by norm_num]
      have proof0 := zmod_pow_chunk (p := 6433793) (a := 3)
        (e1 := 0) (e2 := 62464) (r1 := 1) (r2 := 155561)
        [true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 6433793) ^ 62464 = ((155561 : ℕ) : ZMod 6433793) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (6433793 - 1) / 61 = 105472 by norm_num]
      have proof0 := zmod_pow_chunk (p := 6433793) (a := 3)
        (e1 := 0) (e2 := 105472) (r1 := 1) (r2 := 3137212)
        [true, true, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (3 : ZMod 6433793) ^ 105472 = ((3137212 : ℕ) : ZMod 6433793) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (6433793 - 1) / 2 = 3216896 by norm_num]
    have proof0 := zmod_pow_chunk (p := 6433793) (a := 3)
      (e1 := 0) (e2 := 3216896) (r1 := 1) (r2 := 6433792)
      [true, true, false, false, false, true, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (3 : ZMod 6433793) ^ 3216896 = ((6433792 : ℕ) : ZMod 6433793) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1.H2 := by
  classical
  intro h1 h2 h3 r
  obtain ⟨A₁,hA₁⟩ := h1 r
  obtain ⟨A₂,hA₂⟩ := h2 r
  obtain ⟨A₃,hA₃⟩ := h3 r
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
    hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh hd
  let a := padicValNat 2 n
  let e := n.factorization
  have hn0 := hn.2.ne'
  have h2N : 2 ∣ n := seed_two_dvd ((by decide : 0 < 2304).trans_le ha2304)
  have hfloor := repeated_floor hcard (fun z hz => (hdom z hz).2) hcap
  have hex : ∃ z ∈ S, z % 3 = 2 := by
    obtain ⟨⟨z,hz,_,hz3⟩,_⟩ :=
      hN S (by simp) (fun p hp => ⟨((hS p).mp hp).1, hdom p hp⟩) hcap
    exact ⟨z,hz,hz3⟩
  have seed_member {q : ℕ} (hp : q.Prime) (hp2 : q ≠ 2) (hs : q ∣ 2 ^ a + 1) : q ∣ n := by
    apply component_dvd hn (b := 2) Nat.prime_two h2N hp hp2
    rwa [Nat.factorization_def n Nat.prime_two]
  have blocked {q c : ℕ} (hq : q.Prime) (hqN : q ∣ n) (hqbig : 223 < q)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcsmall : c < 1899)
      (hwhy : c = 3 ∨ c = 5 ∨ c = 7 ∨
        ¬ (c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 223 ∨ c = 991 ∨ c = 1783))
      (hdc : c ∣ q ^ e q + 1) : False := by
    rcases hwhy with rfl | rfl | rfl | hwhy
    · exact no_repeated_small_supplier hn hS hfloor (b := 5) (by norm_num) (by decide) h5N
        (by decide) hq hqN (ne_of_gt ((by decide : 5 < 223).trans hqbig)) hc hc2 (by decide) (by decide) hdc
    · exact no_repeated_small_supplier hn hS hfloor (b := 19) (by norm_num) (by decide) h19N
        (by decide) hq hqN (ne_of_gt ((by decide : 19 < 223).trans hqbig)) hc hc2 (by decide) (by decide) hdc
    · exact no_repeated_small_supplier hn hS hfloor (b := 223) (by norm_num) (by decide) h223N
        (by decide) hq hqN (ne_of_gt hqbig) hc hc2 (by decide) (by decide) hdc
    · have hq2 : q ≠ 2 := ne_of_gt ((by decide : 2 < 223).trans hqbig)
      exact hwhy (hall c hc (component_dvd hn hq hqN hc hc2 hdc) hcsmall)
  have forbid_exp {q c d : ℕ} (hq : q.Prime) (hqN : q ∣ n) (hqbig : 223 < q)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcsmall : c < 1899)
      (hwhy : c = 3 ∨ c = 5 ∨ c = 7 ∨
        ¬ (c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 223 ∨ c = 991 ∨ c = 1783))
      (hsmall : c ∣ q ^ d + 1) : e q % (2 * d) ≠ d :=
    fun hcase => blocked hq hqN hqbig hc hc2 hcsmall hwhy (lift_odd_dvd hcase hsmall)
  have force_repeat {q c : ℕ} (hq : q.Prime) (hqN : q ∣ n) (hqbig : 223 < q)
      (hc : c.Prime) (hc2 : c ≠ 2) (hcsmall : c < 1899)
      (hwhy : c = 3 ∨ c = 5 ∨ c = 7 ∨
        ¬ (c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 19 ∨ c = 31 ∨ c = 223 ∨ c = 991 ∨ c = 1783))
      (hsmall : c ∣ q + 1) : q ∈ S := by
    apply member_after_excluding_simple hn0 hS hq (ne_of_gt ((by decide : 2 < 223).trans hqbig)) hqN
    intro he
    exact blocked hq hqN hqbig hc hc2 hcsmall hwhy (by simpa [e, he] using hsmall)
  obtain ⟨d,hpair,hprogress⟩ := hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have qN12289 : 12289 ∣ n := seed_member (by norm_num : Nat.Prime 12289) (by decide) hseed
    have qS12289 : 12289 ∈ S := hr
    have cut12289_0 : e 12289 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 12289) (k := 0) (by decide +kernel))
    have cut12289_1 : e 12289 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 181) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 181) (b := 12289) (k := 1) (by decide +kernel))
    have cut12289_2 : e 12289 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 12289) (k := 2) (by decide +kernel))
    have dvd12289_1 : 2 ∣ e 12289 := bump_residue (one_dvd _) cut12289_0
    have dvd12289_2 : 4 ∣ e 12289 := bump_residue dvd12289_1 cut12289_1
    have dvd12289_3 : 8 ∣ e 12289 := bump_residue dvd12289_2 cut12289_2
    have hsub : ({12289} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS12289]
    have hcount : 2 ≤ S.card := by
      refine (by decide : 2 ≤ ({12289} : Finset ℕ).card + 1).trans ?_
      apply add_residue_two hsub ?_ hex
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl <;> decide
    have hreps : ∀ v ∈ ([(12289, 8)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0
      · subst v; exact ⟨qS12289, dvd12289_3⟩
    exact (hA₁ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨3072, 2, [(12289, 8)], by decide, hprogress, hcount, hreps⟩).trans (le_max_left _ _)
  · have qN64513 : 64513 ∣ n := seed_member (by norm_num : Nat.Prime 64513) (by decide) hseed
    have qS64513 : 64513 ∈ S := hr
    have dvd64513_0 : 1 ∣ e 64513 := (one_dvd _)
    have qN101377 : 101377 ∣ n := seed_member (by norm_num : Nat.Prime 101377) (by decide) (lift_odd_dvd (d := 16128) hprogress (dvd_pow_add_one_bits (p := 101377) (b := 2) (a := 16128) (by decide) [true, true, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS101377 : 101377 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 101377) qN101377 (by decide) (c := 173) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut101377_0 : e 101377 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 101377) qN101377 (by decide)
        (c := 173) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 173) (b := 101377) (k := 0) (by decide +kernel))
    have cut101377_1 : e 101377 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 101377) qN101377 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 101377) (k := 1) (by decide +kernel))
    have dvd101377_1 : 2 ∣ e 101377 := bump_residue (one_dvd _) cut101377_0
    have dvd101377_2 : 4 ∣ e 101377 := bump_residue dvd101377_1 cut101377_1
    have qN1376257 : 1376257 ∣ n := seed_member prime_1376257 (by decide) (lift_odd_dvd (d := 16128) hprogress (dvd_pow_add_one_bits (p := 1376257) (b := 2) (a := 16128) (by decide) [true, true, true, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS1376257 : 1376257 ∈ S :=
      force_repeat prime_1376257 qN1376257 (by decide) (c := 13) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut1376257_0 : e 1376257 % 2 ≠ 1 :=
      forbid_exp (d := 1) prime_1376257 qN1376257 (by decide)
        (c := 13) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 13) (b := 1376257) (k := 0) (by decide +kernel))
    have cut1376257_1 : e 1376257 % 4 ≠ 2 :=
      forbid_exp (d := 2) prime_1376257 qN1376257 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 1376257) (k := 1) (by decide +kernel))
    have dvd1376257_1 : 2 ∣ e 1376257 := bump_residue (one_dvd _) cut1376257_0
    have dvd1376257_2 : 4 ∣ e 1376257 := bump_residue dvd1376257_1 cut1376257_1
    have hsub : ({64513, 101377, 1376257} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS64513, qS101377, qS1376257]
    have hcount : 4 ≤ S.card := by
      refine (by decide : 4 ≤ ({64513, 101377, 1376257} : Finset ℕ).card + 1).trans ?_
      apply add_residue_two hsub ?_ hex
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> decide
    have hreps : ∀ v ∈ ([(64513, 1), (101377, 4), (1376257, 4)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h1 | h2
      · subst v; exact ⟨qS64513, dvd64513_0⟩
      · subst v; exact ⟨qS101377, dvd101377_2⟩
      · subst v; exact ⟨qS1376257, dvd1376257_2⟩
    have hx64513 : (Even (e 64513) → 16 ∣ e 64513) ∧
        (Odd (e 64513) → 32257 ∈ S ∧ 8 ∣ e 32257 ∧ 5 ≤ S.card) := by
      constructor
      · intro hev
        have cut64513_1 : e 64513 % 4 ≠ 2 :=
          forbid_exp (d := 2) (by norm_num : Nat.Prime 64513) qN64513 (by decide)
            (c := 5) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 5) (b := 64513) (k := 1) (by decide +kernel))
        have cut64513_2 : e 64513 % 8 ≠ 4 :=
          forbid_exp (d := 4) (by norm_num : Nat.Prime 64513) qN64513 (by decide)
            (c := 17) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 17) (b := 64513) (k := 2) (by decide +kernel))
        have cut64513_3 : e 64513 % 16 ≠ 8 :=
          forbid_exp (d := 8) (by norm_num : Nat.Prime 64513) qN64513 (by decide)
            (c := 97) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 97) (b := 64513) (k := 3) (by decide +kernel))
        have dvd64513_2 : 4 ∣ e 64513 := bump_residue (even_iff_two_dvd.mp hev) cut64513_1
        have dvd64513_3 : 8 ∣ e 64513 := bump_residue dvd64513_2 cut64513_2
        have dvd64513_4 : 16 ∣ e 64513 := bump_residue dvd64513_3 cut64513_3
        exact dvd64513_4
      · intro ho
        have hsrc : 32257 ∣ 64513 ^ e 64513 + 1 :=
          (by decide : 32257 ∣ 64513 + 1).trans (by
            simpa using ho.nat_add_dvd_pow_add_pow 64513 1)
        have qN32257 := component_dvd hn (by norm_num : Nat.Prime 64513) qN64513
          (by norm_num : Nat.Prime 32257) (by decide) hsrc
        have qS32257 : 32257 ∈ S :=
          force_repeat (by norm_num : Nat.Prime 32257) qN32257 (by decide)
            (c := 127) (by norm_num) (by decide) (by decide) (by decide) (by decide)
        have cut32257_0 : e 32257 % 2 ≠ 1 :=
          forbid_exp (d := 1) (by norm_num : Nat.Prime 32257) qN32257 (by decide)
            (c := 127) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 127) (b := 32257) (k := 0) (by decide +kernel))
        have cut32257_1 : e 32257 % 4 ≠ 2 :=
          forbid_exp (d := 2) (by norm_num : Nat.Prime 32257) qN32257 (by decide)
            (c := 5) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 5) (b := 32257) (k := 1) (by decide +kernel))
        have cut32257_2 : e 32257 % 8 ≠ 4 :=
          forbid_exp (d := 4) (by norm_num : Nat.Prime 32257) qN32257 (by decide)
            (c := 17) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 17) (b := 32257) (k := 2) (by decide +kernel))
        have dvd32257_1 : 2 ∣ e 32257 := bump_residue (one_dvd _) cut32257_0
        have dvd32257_2 : 4 ∣ e 32257 := bump_residue dvd32257_1 cut32257_1
        have dvd32257_3 : 8 ∣ e 32257 := bump_residue dvd32257_2 cut32257_2
        have hspecial : ({64513, 101377, 1376257, 32257} : Finset ℕ) ⊆ S := by
          simp [Finset.insert_subset_iff, qS64513, qS101377, qS1376257, qS32257]
        have hmore : 5 ≤ S.card := by
          refine (by decide : 5 ≤ ({64513, 101377, 1376257, 32257} : Finset ℕ).card + 1).trans ?_
          apply add_residue_two hspecial ?_ hex
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> decide
        exact ⟨qS32257, dvd32257_3, hmore⟩
    exact (hA₂ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨16128, 4, [(64513, 1), (101377, 4), (1376257, 4)], by decide, hprogress, hcount, hreps⟩ (fun _ => hx64513) (by intro h; norm_num at h)).trans (le_max_of_le_right (le_max_left _ _))
  · have qN76801 : 76801 ∣ n := seed_member (by norm_num : Nat.Prime 76801) (by decide) hseed
    have qS76801 : 76801 ∈ S := hr
    have cut76801_0 : e 76801 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 76801) qN76801 (by decide)
        (c := 11) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 11) (b := 76801) (k := 0) (by decide +kernel))
    have cut76801_1 : e 76801 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 76801) qN76801 (by decide)
        (c := 157) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 157) (b := 76801) (k := 1) (by decide +kernel))
    have cut76801_2 : e 76801 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 76801) qN76801 (by decide)
        (c := 1361) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 1361) (b := 76801) (k := 2) (by decide +kernel))
    have cut76801_3 : e 76801 % 16 ≠ 8 :=
      forbid_exp (d := 8) (by norm_num : Nat.Prime 76801) qN76801 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 76801) (k := 3) (by decide +kernel))
    have cut76801_4 : e 76801 % 32 ≠ 16 :=
      forbid_exp (d := 16) (by norm_num : Nat.Prime 76801) qN76801 (by decide)
        (c := 449) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 449) (b := 76801) (k := 4) (by decide +kernel))
    have cut76801_5 : e 76801 % 64 ≠ 32 :=
      forbid_exp (d := 32) (by norm_num : Nat.Prime 76801) qN76801 (by decide)
        (c := 193) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 193) (b := 76801) (k := 5) (by decide +kernel))
    have cut76801_6 : e 76801 % 128 ≠ 64 :=
      forbid_exp (d := 64) (by norm_num : Nat.Prime 76801) qN76801 (by decide)
        (c := 257) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 257) (b := 76801) (k := 6) (by decide +kernel))
    have dvd76801_1 : 2 ∣ e 76801 := bump_residue (one_dvd _) cut76801_0
    have dvd76801_2 : 4 ∣ e 76801 := bump_residue dvd76801_1 cut76801_1
    have dvd76801_3 : 8 ∣ e 76801 := bump_residue dvd76801_2 cut76801_2
    have dvd76801_4 : 16 ∣ e 76801 := bump_residue dvd76801_3 cut76801_3
    have dvd76801_5 : 32 ∣ e 76801 := bump_residue dvd76801_4 cut76801_4
    have dvd76801_6 : 64 ∣ e 76801 := bump_residue dvd76801_5 cut76801_5
    have dvd76801_7 : 128 ∣ e 76801 := bump_residue dvd76801_6 cut76801_6
    have qN1689601 : 1689601 ∣ n := seed_member prime_1689601 (by decide) (lift_odd_dvd (d := 19200) hprogress (dvd_pow_add_one_bits (p := 1689601) (b := 2) (a := 19200) (by decide) [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS1689601 : 1689601 ∈ S :=
      force_repeat prime_1689601 qN1689601 (by decide) (c := 443) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut1689601_0 : e 1689601 % 2 ≠ 1 :=
      forbid_exp (d := 1) prime_1689601 qN1689601 (by decide)
        (c := 443) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 443) (b := 1689601) (k := 0) (by decide +kernel))
    have cut1689601_1 : e 1689601 % 4 ≠ 2 :=
      forbid_exp (d := 2) prime_1689601 qN1689601 (by decide)
        (c := 41) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 41) (b := 1689601) (k := 1) (by decide +kernel))
    have dvd1689601_1 : 2 ∣ e 1689601 := bump_residue (one_dvd _) cut1689601_0
    have dvd1689601_2 : 4 ∣ e 1689601 := bump_residue dvd1689601_1 cut1689601_1
    have hsub : ({76801, 1689601} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS76801, qS1689601]
    have hcount : 3 ≤ S.card := by
      refine (by decide : 3 ≤ ({76801, 1689601} : Finset ℕ).card + 1).trans ?_
      apply add_residue_two hsub ?_ hex
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> decide
    have hreps : ∀ v ∈ ([(76801, 128), (1689601, 4)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h1
      · subst v; exact ⟨qS76801, dvd76801_7⟩
      · subst v; exact ⟨qS1689601, dvd1689601_2⟩
    exact (hA₁ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨19200, 3, [(76801, 128), (1689601, 4)], by decide, hprogress, hcount, hreps⟩).trans (le_max_left _ _)
  · have qN79873 : 79873 ∣ n := seed_member (by norm_num : Nat.Prime 79873) (by decide) hseed
    have qS79873 : 79873 ∈ S := hr
    have dvd79873_0 : 1 ∣ e 79873 := (one_dvd _)
    have qN2424833 : 2424833 ∣ n := seed_member prime_2424833 (by decide) (lift_odd_dvd (d := 19968) hprogress (dvd_pow_add_one_bits (p := 2424833) (b := 2) (a := 19968) (by decide) [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS2424833 : 2424833 ∈ S :=
      force_repeat prime_2424833 qN2424833 (by decide) (c := 3) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut2424833_0 : e 2424833 % 2 ≠ 1 :=
      forbid_exp (d := 1) prime_2424833 qN2424833 (by decide)
        (c := 3) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 3) (b := 2424833) (k := 0) (by decide +kernel))
    have cut2424833_1 : e 2424833 % 4 ≠ 2 :=
      forbid_exp (d := 2) prime_2424833 qN2424833 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 2424833) (k := 1) (by decide +kernel))
    have dvd2424833_1 : 2 ∣ e 2424833 := bump_residue (one_dvd _) cut2424833_0
    have dvd2424833_2 : 4 ∣ e 2424833 := bump_residue dvd2424833_1 cut2424833_1
    have qN3993601 : 3993601 ∣ n := seed_member prime_3993601 (by decide) (lift_odd_dvd (d := 19968) hprogress (dvd_pow_add_one_bits (p := 3993601) (b := 2) (a := 19968) (by decide) [true, false, false, true, true, true, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS3993601 : 3993601 ∈ S :=
      force_repeat prime_3993601 qN3993601 (by decide) (c := 67) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut3993601_0 : e 3993601 % 2 ≠ 1 :=
      forbid_exp (d := 1) prime_3993601 qN3993601 (by decide)
        (c := 67) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 67) (b := 3993601) (k := 0) (by decide +kernel))
    have cut3993601_1 : e 3993601 % 4 ≠ 2 :=
      forbid_exp (d := 2) prime_3993601 qN3993601 (by decide)
        (c := 37) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 37) (b := 3993601) (k := 1) (by decide +kernel))
    have cut3993601_2 : e 3993601 % 8 ≠ 4 :=
      forbid_exp (d := 4) prime_3993601 qN3993601 (by decide)
        (c := 73) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 73) (b := 3993601) (k := 2) (by decide +kernel))
    have cut3993601_3 : e 3993601 % 16 ≠ 8 :=
      forbid_exp (d := 8) prime_3993601 qN3993601 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 3993601) (k := 3) (by decide +kernel))
    have cut3993601_4 : e 3993601 % 32 ≠ 16 :=
      forbid_exp (d := 16) prime_3993601 qN3993601 (by decide)
        (c := 929) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 929) (b := 3993601) (k := 4) (by decide +kernel))
    have cut3993601_5 : e 3993601 % 64 ≠ 32 :=
      forbid_exp (d := 32) prime_3993601 qN3993601 (by decide)
        (c := 1409) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 1409) (b := 3993601) (k := 5) (by decide +kernel))
    have dvd3993601_1 : 2 ∣ e 3993601 := bump_residue (one_dvd _) cut3993601_0
    have dvd3993601_2 : 4 ∣ e 3993601 := bump_residue dvd3993601_1 cut3993601_1
    have dvd3993601_3 : 8 ∣ e 3993601 := bump_residue dvd3993601_2 cut3993601_2
    have dvd3993601_4 : 16 ∣ e 3993601 := bump_residue dvd3993601_3 cut3993601_3
    have dvd3993601_5 : 32 ∣ e 3993601 := bump_residue dvd3993601_4 cut3993601_4
    have dvd3993601_6 : 64 ∣ e 3993601 := bump_residue dvd3993601_5 cut3993601_5
    have hsub : ({79873, 2424833, 3993601} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS79873, qS2424833, qS3993601]
    have hcount : 4 ≤ S.card := by
      refine (by decide : 4 ≤ ({79873, 2424833, 3993601} : Finset ℕ).card + 1).trans ?_
      exact add_from_product hsub (by norm_num [Finset.prod_insert]) hthick
    have hreps : ∀ v ∈ ([(79873, 1), (2424833, 4), (3993601, 64)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h1 | h2
      · subst v; exact ⟨qS79873, dvd79873_0⟩
      · subst v; exact ⟨qS2424833, dvd2424833_2⟩
      · subst v; exact ⟨qS3993601, dvd3993601_6⟩
    have hx79873 : (Even (e 79873) → 64 ∣ e 79873) ∧
        (Odd (e 79873) → 39937 ∈ S ∧ 64 ∣ e 39937 ∧ 5 ≤ S.card) := by
      constructor
      · intro hev
        have cut79873_1 : e 79873 % 4 ≠ 2 :=
          forbid_exp (d := 2) (by norm_num : Nat.Prime 79873) qN79873 (by decide)
            (c := 5) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 5) (b := 79873) (k := 1) (by decide +kernel))
        have cut79873_2 : e 79873 % 8 ≠ 4 :=
          forbid_exp (d := 4) (by norm_num : Nat.Prime 79873) qN79873 (by decide)
            (c := 113) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 113) (b := 79873) (k := 2) (by decide +kernel))
        have cut79873_3 : e 79873 % 16 ≠ 8 :=
          forbid_exp (d := 8) (by norm_num : Nat.Prime 79873) qN79873 (by decide)
            (c := 17) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 17) (b := 79873) (k := 3) (by decide +kernel))
        have cut79873_4 : e 79873 % 32 ≠ 16 :=
          forbid_exp (d := 16) (by norm_num : Nat.Prime 79873) qN79873 (by decide)
            (c := 97) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 97) (b := 79873) (k := 4) (by decide +kernel))
        have cut79873_5 : e 79873 % 64 ≠ 32 :=
          forbid_exp (d := 32) (by norm_num : Nat.Prime 79873) qN79873 (by decide)
            (c := 193) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 193) (b := 79873) (k := 5) (by decide +kernel))
        have dvd79873_2 : 4 ∣ e 79873 := bump_residue (even_iff_two_dvd.mp hev) cut79873_1
        have dvd79873_3 : 8 ∣ e 79873 := bump_residue dvd79873_2 cut79873_2
        have dvd79873_4 : 16 ∣ e 79873 := bump_residue dvd79873_3 cut79873_3
        have dvd79873_5 : 32 ∣ e 79873 := bump_residue dvd79873_4 cut79873_4
        have dvd79873_6 : 64 ∣ e 79873 := bump_residue dvd79873_5 cut79873_5
        exact dvd79873_6
      · intro ho
        have hsrc : 39937 ∣ 79873 ^ e 79873 + 1 :=
          (by decide : 39937 ∣ 79873 + 1).trans (by
            simpa using ho.nat_add_dvd_pow_add_pow 79873 1)
        have qN39937 := component_dvd hn (by norm_num : Nat.Prime 79873) qN79873
          (by norm_num : Nat.Prime 39937) (by decide) hsrc
        have qS39937 : 39937 ∈ S :=
          force_repeat (by norm_num : Nat.Prime 39937) qN39937 (by decide)
            (c := 1051) (by norm_num) (by decide) (by decide) (by decide) (by decide)
        have cut39937_0 : e 39937 % 2 ≠ 1 :=
          forbid_exp (d := 1) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
            (c := 1051) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 1051) (b := 39937) (k := 0) (by decide +kernel))
        have cut39937_1 : e 39937 % 4 ≠ 2 :=
          forbid_exp (d := 2) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
            (c := 5) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 5) (b := 39937) (k := 1) (by decide +kernel))
        have cut39937_2 : e 39937 % 8 ≠ 4 :=
          forbid_exp (d := 4) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
            (c := 41) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 41) (b := 39937) (k := 2) (by decide +kernel))
        have cut39937_3 : e 39937 % 16 ≠ 8 :=
          forbid_exp (d := 8) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
            (c := 97) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 97) (b := 39937) (k := 3) (by decide +kernel))
        have cut39937_4 : e 39937 % 32 ≠ 16 :=
          forbid_exp (d := 16) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
            (c := 193) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 193) (b := 39937) (k := 4) (by decide +kernel))
        have cut39937_5 : e 39937 % 64 ≠ 32 :=
          forbid_exp (d := 32) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
            (c := 449) (by norm_num) (by decide) (by decide) (by decide)
            (square_power_dvd (p := 449) (b := 39937) (k := 5) (by decide +kernel))
        have dvd39937_1 : 2 ∣ e 39937 := bump_residue (one_dvd _) cut39937_0
        have dvd39937_2 : 4 ∣ e 39937 := bump_residue dvd39937_1 cut39937_1
        have dvd39937_3 : 8 ∣ e 39937 := bump_residue dvd39937_2 cut39937_2
        have dvd39937_4 : 16 ∣ e 39937 := bump_residue dvd39937_3 cut39937_3
        have dvd39937_5 : 32 ∣ e 39937 := bump_residue dvd39937_4 cut39937_4
        have dvd39937_6 : 64 ∣ e 39937 := bump_residue dvd39937_5 cut39937_5
        have hspecial : ({79873, 2424833, 3993601, 39937} : Finset ℕ) ⊆ S := by
          simp [Finset.insert_subset_iff, qS79873, qS2424833, qS3993601, qS39937]
        have hmore : 5 ≤ S.card := by
          refine (by decide : 5 ≤ ({79873, 2424833, 3993601, 39937} : Finset ℕ).card + 1).trans ?_
          exact add_from_product hspecial (by norm_num [Finset.prod_insert]) hthick
        exact ⟨qS39937, dvd39937_6, hmore⟩
    exact (hA₂ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨19968, 4, [(79873, 1), (2424833, 4), (3993601, 64)], by decide, hprogress, hcount, hreps⟩ (by intro h; norm_num at h) (fun _ => hx79873)).trans (le_max_of_le_right (le_max_left _ _))
  · have qN12289 : 12289 ∣ n := seed_member (by norm_num : Nat.Prime 12289) (by decide) (lift_odd_dvd (d := 21504) hprogress (dvd_pow_add_one_bits (p := 12289) (b := 2) (a := 21504) (by decide) [true, false, true, false, true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS12289 : 12289 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 12289) qN12289 (by decide) (c := 5) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut12289_0 : e 12289 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 12289) (k := 0) (by decide +kernel))
    have cut12289_1 : e 12289 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 181) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 181) (b := 12289) (k := 1) (by decide +kernel))
    have cut12289_2 : e 12289 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 12289) (k := 2) (by decide +kernel))
    have dvd12289_1 : 2 ∣ e 12289 := bump_residue (one_dvd _) cut12289_0
    have dvd12289_2 : 4 ∣ e 12289 := bump_residue dvd12289_1 cut12289_1
    have dvd12289_3 : 8 ∣ e 12289 := bump_residue dvd12289_2 cut12289_2
    have qN86017 : 86017 ∣ n := seed_member (by norm_num : Nat.Prime 86017) (by decide) hseed
    have qS86017 : 86017 ∈ S := hr
    have cut86017_0 : e 86017 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 86017) qN86017 (by decide)
        (c := 41) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 41) (b := 86017) (k := 0) (by decide +kernel))
    have cut86017_1 : e 86017 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 86017) qN86017 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 86017) (k := 1) (by decide +kernel))
    have dvd86017_1 : 2 ∣ e 86017 := bump_residue (one_dvd _) cut86017_0
    have dvd86017_2 : 4 ∣ e 86017 := bump_residue dvd86017_1 cut86017_1
    have hsub : ({12289, 86017} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS12289, qS86017]
    have hcount : 3 ≤ S.card := by
      refine (by decide : 3 ≤ ({12289, 86017} : Finset ℕ).card + 1).trans ?_
      apply add_residue_two hsub ?_ hex
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> decide
    have hreps : ∀ v ∈ ([(12289, 8), (86017, 4)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h1
      · subst v; exact ⟨qS12289, dvd12289_3⟩
      · subst v; exact ⟨qS86017, dvd86017_2⟩
    exact (hA₁ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨21504, 3, [(12289, 8), (86017, 4)], by decide, hprogress, hcount, hreps⟩).trans (le_max_left _ _)
  · have qN95233 : 95233 ∣ n := seed_member (by norm_num : Nat.Prime 95233) (by decide) hseed
    have qS95233 : 95233 ∈ S := hr
    have cut95233_0 : e 95233 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 95233) qN95233 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 95233) (k := 0) (by decide +kernel))
    have cut95233_1 : e 95233 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 95233) qN95233 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 95233) (k := 1) (by decide +kernel))
    have dvd95233_1 : 2 ∣ e 95233 := bump_residue (one_dvd _) cut95233_0
    have dvd95233_2 : 4 ∣ e 95233 := bump_residue dvd95233_1 cut95233_1
    have hsub : ({95233} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS95233]
    have hcount : 2 ≤ S.card := by
      refine (by decide : 2 ≤ ({95233} : Finset ℕ).card + 1).trans ?_
      apply add_residue_two hsub ?_ hex
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl <;> decide
    have hreps : ∀ v ∈ ([(95233, 4)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0
      · subst v; exact ⟨qS95233, dvd95233_2⟩
    exact (hA₁ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨23808, 2, [(95233, 4)], by decide, hprogress, hcount, hreps⟩).trans (le_max_left _ _)
  · have qN101377 : 101377 ∣ n := seed_member (by norm_num : Nat.Prime 101377) (by decide) hseed
    have qS101377 : 101377 ∈ S := hr
    have cut101377_0 : e 101377 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 101377) qN101377 (by decide)
        (c := 173) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 173) (b := 101377) (k := 0) (by decide +kernel))
    have cut101377_1 : e 101377 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 101377) qN101377 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 101377) (k := 1) (by decide +kernel))
    have dvd101377_1 : 2 ∣ e 101377 := bump_residue (one_dvd _) cut101377_0
    have dvd101377_2 : 4 ∣ e 101377 := bump_residue dvd101377_1 cut101377_1
    have hsub : ({101377} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS101377]
    have hcount : 2 ≤ S.card := by
      refine (by decide : 2 ≤ ({101377} : Finset ℕ).card + 1).trans ?_
      apply add_residue_two hsub ?_ hex
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl <;> decide
    have hreps : ∀ v ∈ ([(101377, 4)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0
      · subst v; exact ⟨qS101377, dvd101377_2⟩
    exact (hA₁ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨2304, 2, [(101377, 4)], by decide, hprogress, hcount, hreps⟩).trans (le_max_left _ _)
  · have qN13313 : 13313 ∣ n := seed_member (by norm_num : Nat.Prime 13313) (by decide) (lift_odd_dvd (d := 29952) hprogress (dvd_pow_add_one_bits (p := 13313) (b := 2) (a := 29952) (by decide) [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS13313 : 13313 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 13313) qN13313 (by decide) (c := 3) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut13313_0 : e 13313 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 13313) qN13313 (by decide)
        (c := 3) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 3) (b := 13313) (k := 0) (by decide +kernel))
    have cut13313_1 : e 13313 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 13313) qN13313 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 13313) (k := 1) (by decide +kernel))
    have cut13313_2 : e 13313 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 13313) qN13313 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 13313) (k := 2) (by decide +kernel))
    have dvd13313_1 : 2 ∣ e 13313 := bump_residue (one_dvd _) cut13313_0
    have dvd13313_2 : 4 ∣ e 13313 := bump_residue dvd13313_1 cut13313_1
    have dvd13313_3 : 8 ∣ e 13313 := bump_residue dvd13313_2 cut13313_2
    have qN39937 : 39937 ∣ n := seed_member (by norm_num : Nat.Prime 39937) (by decide) (lift_odd_dvd (d := 29952) hprogress (dvd_pow_add_one_bits (p := 39937) (b := 2) (a := 29952) (by decide) [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS39937 : 39937 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 39937) qN39937 (by decide) (c := 1051) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut39937_0 : e 39937 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
        (c := 1051) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 1051) (b := 39937) (k := 0) (by decide +kernel))
    have cut39937_1 : e 39937 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 39937) (k := 1) (by decide +kernel))
    have cut39937_2 : e 39937 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
        (c := 41) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 41) (b := 39937) (k := 2) (by decide +kernel))
    have cut39937_3 : e 39937 % 16 ≠ 8 :=
      forbid_exp (d := 8) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
        (c := 97) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 97) (b := 39937) (k := 3) (by decide +kernel))
    have cut39937_4 : e 39937 % 32 ≠ 16 :=
      forbid_exp (d := 16) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
        (c := 193) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 193) (b := 39937) (k := 4) (by decide +kernel))
    have cut39937_5 : e 39937 % 64 ≠ 32 :=
      forbid_exp (d := 32) (by norm_num : Nat.Prime 39937) qN39937 (by decide)
        (c := 449) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 449) (b := 39937) (k := 5) (by decide +kernel))
    have dvd39937_1 : 2 ∣ e 39937 := bump_residue (one_dvd _) cut39937_0
    have dvd39937_2 : 4 ∣ e 39937 := bump_residue dvd39937_1 cut39937_1
    have dvd39937_3 : 8 ∣ e 39937 := bump_residue dvd39937_2 cut39937_2
    have dvd39937_4 : 16 ∣ e 39937 := bump_residue dvd39937_3 cut39937_3
    have dvd39937_5 : 32 ∣ e 39937 := bump_residue dvd39937_4 cut39937_4
    have dvd39937_6 : 64 ∣ e 39937 := bump_residue dvd39937_5 cut39937_5
    have qN101377 : 101377 ∣ n := seed_member (by norm_num : Nat.Prime 101377) (by decide) (lift_odd_dvd (d := 29952) hprogress (dvd_pow_add_one_bits (p := 101377) (b := 2) (a := 29952) (by decide) [true, true, true, false, true, false, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS101377 : 101377 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 101377) qN101377 (by decide) (c := 173) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut101377_0 : e 101377 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 101377) qN101377 (by decide)
        (c := 173) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 173) (b := 101377) (k := 0) (by decide +kernel))
    have cut101377_1 : e 101377 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 101377) qN101377 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 101377) (k := 1) (by decide +kernel))
    have dvd101377_1 : 2 ∣ e 101377 := bump_residue (one_dvd _) cut101377_0
    have dvd101377_2 : 4 ∣ e 101377 := bump_residue dvd101377_1 cut101377_1
    have qN119809 : 119809 ∣ n := seed_member (by norm_num : Nat.Prime 119809) (by decide) hseed
    have qS119809 : 119809 ∈ S := hr
    have cut119809_0 : e 119809 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 119809) qN119809 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 119809) (k := 0) (by decide +kernel))
    have cut119809_1 : e 119809 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 119809) qN119809 (by decide)
        (c := 173) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 173) (b := 119809) (k := 1) (by decide +kernel))
    have cut119809_2 : e 119809 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 119809) qN119809 (by decide)
        (c := 1049) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 1049) (b := 119809) (k := 2) (by decide +kernel))
    have cut119809_3 : e 119809 % 16 ≠ 8 :=
      forbid_exp (d := 8) (by norm_num : Nat.Prime 119809) qN119809 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 119809) (k := 3) (by decide +kernel))
    have dvd119809_1 : 2 ∣ e 119809 := bump_residue (one_dvd _) cut119809_0
    have dvd119809_2 : 4 ∣ e 119809 := bump_residue dvd119809_1 cut119809_1
    have dvd119809_3 : 8 ∣ e 119809 := bump_residue dvd119809_2 cut119809_2
    have dvd119809_4 : 16 ∣ e 119809 := bump_residue dvd119809_3 cut119809_3
    have hsub : ({13313, 39937, 101377, 119809} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS13313, qS39937, qS101377, qS119809]
    have hcount : 4 ≤ S.card := by
      exact (by decide : 4 ≤ ({13313, 39937, 101377, 119809} : Finset ℕ).card).trans (Finset.card_le_card hsub)
    have hreps : ∀ v ∈ ([(13313, 8), (39937, 64), (101377, 4), (119809, 16)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h1 | h2 | h3
      · subst v; exact ⟨qS13313, dvd13313_3⟩
      · subst v; exact ⟨qS39937, dvd39937_6⟩
      · subst v; exact ⟨qS101377, dvd101377_2⟩
      · subst v; exact ⟨qS119809, dvd119809_4⟩
    exact (hA₃ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨29952, 4, [(13313, 8), (39937, 64), (101377, 4), (119809, 16)], by decide, hprogress, hcount, hreps⟩).trans (le_max_of_le_right (le_max_right _ _))
  · have qN12289 : 12289 ∣ n := seed_member (by norm_num : Nat.Prime 12289) (by decide) (lift_odd_dvd (d := 9216) hprogress (dvd_pow_add_one_bits (p := 12289) (b := 2) (a := 9216) (by decide) [true, false, false, true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS12289 : 12289 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 12289) qN12289 (by decide) (c := 5) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut12289_0 : e 12289 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 12289) (k := 0) (by decide +kernel))
    have cut12289_1 : e 12289 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 181) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 181) (b := 12289) (k := 1) (by decide +kernel))
    have cut12289_2 : e 12289 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 12289) (k := 2) (by decide +kernel))
    have dvd12289_1 : 2 ∣ e 12289 := bump_residue (one_dvd _) cut12289_0
    have dvd12289_2 : 4 ∣ e 12289 := bump_residue dvd12289_1 cut12289_1
    have dvd12289_3 : 8 ∣ e 12289 := bump_residue dvd12289_2 cut12289_2
    have qN147457 : 147457 ∣ n := seed_member (by norm_num : Nat.Prime 147457) (by decide) hseed
    have qS147457 : 147457 ∈ S := hr
    have cut147457_0 : e 147457 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 147457) qN147457 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 147457) (k := 0) (by decide +kernel))
    have cut147457_1 : e 147457 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 147457) qN147457 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 147457) (k := 1) (by decide +kernel))
    have dvd147457_1 : 2 ∣ e 147457 := bump_residue (one_dvd _) cut147457_0
    have dvd147457_2 : 4 ∣ e 147457 := bump_residue dvd147457_1 cut147457_1
    have hsub : ({12289, 147457} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS12289, qS147457]
    have hcount : 3 ≤ S.card := by
      refine (by decide : 3 ≤ ({12289, 147457} : Finset ℕ).card + 1).trans ?_
      apply add_residue_two hsub ?_ hex
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> decide
    have hreps : ∀ v ∈ ([(12289, 8), (147457, 4)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h1
      · subst v; exact ⟨qS12289, dvd12289_3⟩
      · subst v; exact ⟨qS147457, dvd147457_2⟩
    exact (hA₁ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨9216, 3, [(12289, 8), (147457, 4)], by decide, hprogress, hcount, hreps⟩).trans (le_max_left _ _)
  · have qN12289 : 12289 ∣ n := seed_member (by norm_num : Nat.Prime 12289) (by decide) (lift_odd_dvd (d := 46080) hprogress (dvd_pow_add_one_bits (p := 12289) (b := 2) (a := 46080) (by decide) [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS12289 : 12289 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 12289) qN12289 (by decide) (c := 5) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut12289_0 : e 12289 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 12289) (k := 0) (by decide +kernel))
    have cut12289_1 : e 12289 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 181) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 181) (b := 12289) (k := 1) (by decide +kernel))
    have cut12289_2 : e 12289 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 12289) qN12289 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 12289) (k := 2) (by decide +kernel))
    have dvd12289_1 : 2 ∣ e 12289 := bump_residue (one_dvd _) cut12289_0
    have dvd12289_2 : 4 ∣ e 12289 := bump_residue dvd12289_1 cut12289_1
    have dvd12289_3 : 8 ∣ e 12289 := bump_residue dvd12289_2 cut12289_2
    have qN40961 : 40961 ∣ n := seed_member (by norm_num : Nat.Prime 40961) (by decide) (lift_odd_dvd (d := 46080) hprogress (dvd_pow_add_one_bits (p := 40961) (b := 2) (a := 46080) (by decide) [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS40961 : 40961 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 40961) qN40961 (by decide) (c := 3) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut40961_0 : e 40961 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 40961) qN40961 (by decide)
        (c := 3) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 3) (b := 40961) (k := 0) (by decide +kernel))
    have dvd40961_1 : 2 ∣ e 40961 := bump_residue (one_dvd _) cut40961_0
    have qN147457 : 147457 ∣ n := seed_member (by norm_num : Nat.Prime 147457) (by decide) (lift_odd_dvd (d := 46080) hprogress (dvd_pow_add_one_bits (p := 147457) (b := 2) (a := 46080) (by decide) [true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS147457 : 147457 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 147457) qN147457 (by decide) (c := 17) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut147457_0 : e 147457 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 147457) qN147457 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 147457) (k := 0) (by decide +kernel))
    have cut147457_1 : e 147457 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 147457) qN147457 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 147457) (k := 1) (by decide +kernel))
    have dvd147457_1 : 2 ∣ e 147457 := bump_residue (one_dvd _) cut147457_0
    have dvd147457_2 : 4 ∣ e 147457 := bump_residue dvd147457_1 cut147457_1
    have qN184321 : 184321 ∣ n := seed_member (by norm_num : Nat.Prime 184321) (by decide) hseed
    have qS184321 : 184321 ∈ S := hr
    have cut184321_0 : e 184321 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 184321) qN184321 (by decide)
        (c := 23) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 23) (b := 184321) (k := 0) (by decide +kernel))
    have cut184321_1 : e 184321 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 184321) qN184321 (by decide)
        (c := 877) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 877) (b := 184321) (k := 1) (by decide +kernel))
    have cut184321_2 : e 184321 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 184321) qN184321 (by decide)
        (c := 113) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 113) (b := 184321) (k := 2) (by decide +kernel))
    have cut184321_3 : e 184321 % 16 ≠ 8 :=
      forbid_exp (d := 8) (by norm_num : Nat.Prime 184321) qN184321 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 184321) (k := 3) (by decide +kernel))
    have cut184321_4 : e 184321 % 32 ≠ 16 :=
      forbid_exp (d := 16) (by norm_num : Nat.Prime 184321) qN184321 (by decide)
        (c := 1601) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 1601) (b := 184321) (k := 4) (by decide +kernel))
    have cut184321_5 : e 184321 % 64 ≠ 32 :=
      forbid_exp (d := 32) (by norm_num : Nat.Prime 184321) qN184321 (by decide)
        (c := 577) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 577) (b := 184321) (k := 5) (by decide +kernel))
    have cut184321_6 : e 184321 % 128 ≠ 64 :=
      forbid_exp (d := 64) (by norm_num : Nat.Prime 184321) qN184321 (by decide)
        (c := 257) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 257) (b := 184321) (k := 6) (by decide +kernel))
    have cut184321_7 : e 184321 % 256 ≠ 128 :=
      forbid_exp (d := 128) (by norm_num : Nat.Prime 184321) qN184321 (by decide)
        (c := 769) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 769) (b := 184321) (k := 7) (by decide +kernel))
    have dvd184321_1 : 2 ∣ e 184321 := bump_residue (one_dvd _) cut184321_0
    have dvd184321_2 : 4 ∣ e 184321 := bump_residue dvd184321_1 cut184321_1
    have dvd184321_3 : 8 ∣ e 184321 := bump_residue dvd184321_2 cut184321_2
    have dvd184321_4 : 16 ∣ e 184321 := bump_residue dvd184321_3 cut184321_3
    have dvd184321_5 : 32 ∣ e 184321 := bump_residue dvd184321_4 cut184321_4
    have dvd184321_6 : 64 ∣ e 184321 := bump_residue dvd184321_5 cut184321_5
    have dvd184321_7 : 128 ∣ e 184321 := bump_residue dvd184321_6 cut184321_6
    have dvd184321_8 : 256 ∣ e 184321 := bump_residue dvd184321_7 cut184321_7
    have hsub : ({12289, 40961, 147457, 184321} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS12289, qS40961, qS147457, qS184321]
    have hcount : 4 ≤ S.card := by
      exact (by decide : 4 ≤ ({12289, 40961, 147457, 184321} : Finset ℕ).card).trans (Finset.card_le_card hsub)
    have hreps : ∀ v ∈ ([(12289, 8), (40961, 2), (147457, 4), (184321, 256)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h1 | h2 | h3
      · subst v; exact ⟨qS12289, dvd12289_3⟩
      · subst v; exact ⟨qS40961, dvd40961_1⟩
      · subst v; exact ⟨qS147457, dvd147457_2⟩
      · subst v; exact ⟨qS184321, dvd184321_8⟩
    exact (hA₃ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨46080, 4, [(12289, 8), (40961, 2), (147457, 4), (184321, 256)], by decide, hprogress, hcount, hreps⟩).trans (le_max_of_le_right (le_max_right _ _))
  · have qN187393 : 187393 ∣ n := seed_member (by norm_num : Nat.Prime 187393) (by decide) hseed
    have qS187393 : 187393 ∈ S := hr
    have cut187393_0 : e 187393 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 187393) qN187393 (by decide)
        (c := 43) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 43) (b := 187393) (k := 0) (by decide +kernel))
    have cut187393_1 : e 187393 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 187393) qN187393 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 187393) (k := 1) (by decide +kernel))
    have cut187393_2 : e 187393 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 187393) qN187393 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 187393) (k := 2) (by decide +kernel))
    have dvd187393_1 : 2 ∣ e 187393 := bump_residue (one_dvd _) cut187393_0
    have dvd187393_2 : 4 ∣ e 187393 := bump_residue dvd187393_1 cut187393_1
    have dvd187393_3 : 8 ∣ e 187393 := bump_residue dvd187393_2 cut187393_2
    have qN812033 : 812033 ∣ n := seed_member (by norm_num : Nat.Prime 812033) (by decide) (lift_odd_dvd (d := 46848) hprogress (dvd_pow_add_one_bits (p := 812033) (b := 2) (a := 46848) (by decide) [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS812033 : 812033 ∈ S :=
      force_repeat (by norm_num : Nat.Prime 812033) qN812033 (by decide) (c := 3) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut812033_0 : e 812033 % 2 ≠ 1 :=
      forbid_exp (d := 1) (by norm_num : Nat.Prime 812033) qN812033 (by decide)
        (c := 3) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 3) (b := 812033) (k := 0) (by decide +kernel))
    have cut812033_1 : e 812033 % 4 ≠ 2 :=
      forbid_exp (d := 2) (by norm_num : Nat.Prime 812033) qN812033 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 812033) (k := 1) (by decide +kernel))
    have cut812033_2 : e 812033 % 8 ≠ 4 :=
      forbid_exp (d := 4) (by norm_num : Nat.Prime 812033) qN812033 (by decide)
        (c := 521) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 521) (b := 812033) (k := 2) (by decide +kernel))
    have cut812033_3 : e 812033 % 16 ≠ 8 :=
      forbid_exp (d := 8) (by norm_num : Nat.Prime 812033) qN812033 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 812033) (k := 3) (by decide +kernel))
    have cut812033_4 : e 812033 % 32 ≠ 16 :=
      forbid_exp (d := 16) (by norm_num : Nat.Prime 812033) qN812033 (by decide)
        (c := 97) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 97) (b := 812033) (k := 4) (by decide +kernel))
    have dvd812033_1 : 2 ∣ e 812033 := bump_residue (one_dvd _) cut812033_0
    have dvd812033_2 : 4 ∣ e 812033 := bump_residue dvd812033_1 cut812033_1
    have dvd812033_3 : 8 ∣ e 812033 := bump_residue dvd812033_2 cut812033_2
    have dvd812033_4 : 16 ∣ e 812033 := bump_residue dvd812033_3 cut812033_3
    have dvd812033_5 : 32 ∣ e 812033 := bump_residue dvd812033_4 cut812033_4
    have qN2810881 : 2810881 ∣ n := seed_member prime_2810881 (by decide) (lift_odd_dvd (d := 46848) hprogress (dvd_pow_add_one_bits (p := 2810881) (b := 2) (a := 46848) (by decide) [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS2810881 : 2810881 ∈ S :=
      force_repeat prime_2810881 qN2810881 (by decide) (c := 17) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut2810881_0 : e 2810881 % 2 ≠ 1 :=
      forbid_exp (d := 1) prime_2810881 qN2810881 (by decide)
        (c := 17) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 17) (b := 2810881) (k := 0) (by decide +kernel))
    have cut2810881_1 : e 2810881 % 4 ≠ 2 :=
      forbid_exp (d := 2) prime_2810881 qN2810881 (by decide)
        (c := 13) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 13) (b := 2810881) (k := 1) (by decide +kernel))
    have cut2810881_2 : e 2810881 % 8 ≠ 4 :=
      forbid_exp (d := 4) prime_2810881 qN2810881 (by decide)
        (c := 41) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 41) (b := 2810881) (k := 2) (by decide +kernel))
    have cut2810881_3 : e 2810881 % 16 ≠ 8 :=
      forbid_exp (d := 8) prime_2810881 qN2810881 (by decide)
        (c := 977) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 977) (b := 2810881) (k := 3) (by decide +kernel))
    have cut2810881_4 : e 2810881 % 32 ≠ 16 :=
      forbid_exp (d := 16) prime_2810881 qN2810881 (by decide)
        (c := 577) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 577) (b := 2810881) (k := 4) (by decide +kernel))
    have cut2810881_5 : e 2810881 % 64 ≠ 32 :=
      forbid_exp (d := 32) prime_2810881 qN2810881 (by decide)
        (c := 193) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 193) (b := 2810881) (k := 5) (by decide +kernel))
    have cut2810881_6 : e 2810881 % 128 ≠ 64 :=
      forbid_exp (d := 64) prime_2810881 qN2810881 (by decide)
        (c := 257) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 257) (b := 2810881) (k := 6) (by decide +kernel))
    have dvd2810881_1 : 2 ∣ e 2810881 := bump_residue (one_dvd _) cut2810881_0
    have dvd2810881_2 : 4 ∣ e 2810881 := bump_residue dvd2810881_1 cut2810881_1
    have dvd2810881_3 : 8 ∣ e 2810881 := bump_residue dvd2810881_2 cut2810881_2
    have dvd2810881_4 : 16 ∣ e 2810881 := bump_residue dvd2810881_3 cut2810881_3
    have dvd2810881_5 : 32 ∣ e 2810881 := bump_residue dvd2810881_4 cut2810881_4
    have dvd2810881_6 : 64 ∣ e 2810881 := bump_residue dvd2810881_5 cut2810881_5
    have dvd2810881_7 : 128 ∣ e 2810881 := bump_residue dvd2810881_6 cut2810881_6
    have qN6433793 : 6433793 ∣ n := seed_member prime_6433793 (by decide) (lift_odd_dvd (d := 46848) hprogress (dvd_pow_add_one_bits (p := 6433793) (b := 2) (a := 46848) (by decide) [true, false, true, true, false, true, true, true, false, false, false, false, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    have qS6433793 : 6433793 ∈ S :=
      force_repeat prime_6433793 qN6433793 (by decide) (c := 3) (by norm_num)
        (by decide) (by decide) (by decide) (by decide)
    have cut6433793_0 : e 6433793 % 2 ≠ 1 :=
      forbid_exp (d := 1) prime_6433793 qN6433793 (by decide)
        (c := 3) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 3) (b := 6433793) (k := 0) (by decide +kernel))
    have cut6433793_1 : e 6433793 % 4 ≠ 2 :=
      forbid_exp (d := 2) prime_6433793 qN6433793 (by decide)
        (c := 5) (by norm_num) (by decide) (by decide) (by decide)
        (square_power_dvd (p := 5) (b := 6433793) (k := 1) (by decide +kernel))
    have dvd6433793_1 : 2 ∣ e 6433793 := bump_residue (one_dvd _) cut6433793_0
    have dvd6433793_2 : 4 ∣ e 6433793 := bump_residue dvd6433793_1 cut6433793_1
    have hsub : ({187393, 812033, 2810881, 6433793} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, qS187393, qS812033, qS2810881, qS6433793]
    have hcount : 5 ≤ S.card := by
      refine (by decide : 5 ≤ ({187393, 812033, 2810881, 6433793} : Finset ℕ).card + 1).trans ?_
      exact add_from_product hsub (by norm_num [Finset.prod_insert]) hthick
    have hreps : ∀ v ∈ ([(187393, 8), (812033, 32), (2810881, 128), (6433793, 4)] : List (ℕ × ℕ)), v.1 ∈ S ∧ v.2 ∣ e v.1 := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with h0 | h1 | h2 | h3
      · subst v; exact ⟨qS187393, dvd187393_3⟩
      · subst v; exact ⟨qS812033, dvd812033_5⟩
      · subst v; exact ⟨qS2810881, dvd2810881_7⟩
      · subst v; exact ⟨qS6433793, dvd6433793_2⟩
    exact (hA₃ n hn hns S hS hdom hcap h4 h3N h5N h7N h19N hN h16 h64 h31N
      hall h223N h991N h1783N ha2304 hthick hcard h20 hr hseed h256 hhigh
      ⟨46848, 5, [(187393, 8), (812033, 32), (2810881, 128), (6433793, 4)], by decide, hprogress, hcount, hreps⟩).trans (le_max_of_le_right (le_max_right _ _))


end
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H2_R1
