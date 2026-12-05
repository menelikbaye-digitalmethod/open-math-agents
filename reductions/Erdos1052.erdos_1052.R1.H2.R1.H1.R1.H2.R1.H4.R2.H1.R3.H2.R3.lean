import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3

/-!
Structural odd-valuation and generalized-chain reduction for the repeated-257
branch of Erdos 1052 (a = v_2(n) = 8 mod 16, even e = v_257(n) <= E).

In the canonical descendant fibre T of F = (2^(8*l) + 1) / 257 for an odd prime
l dividing a / 8, every wide ordinary prime q (4 | q + 1) outside the 257-marked
set and three globally shared exceptions {3, h, g} satisfies both q = 7 mod 24
and Odd ((q + 1).factorization 2). Combining this with the root-sibling
localization yields the uniform window bound
  #(T.filter (4 | . + 1)) <= #(oddPlaced P F) + 2 * (e + 2),
reducing the fixed-E dyadic exponent bound to:
  H1: the canonical-fibre wide-vertex cutoff (wide count <= W implies l <= L),
  H2: a uniform divisor-count bound on a / 8,
  H3: a uniform bound on oddPlaced in canonical prime fibres.

This module also exports reusable structural obstructions for downstream work
on H3: the uniform mod-11 top-stem length-12 collapse below (2^(8*l) + 1)/257,
the unconditional Pigeonhole + Fermat length bound for unmarked generalized
unary prime chains, the forest Euler-characteristic chain-base count, and the
exact leaf window for a single generalized chain.

Builds on the kernel balance and seed-valuation reductions of @AlfredMelson and
earlier contributors, the canonical-fibre width framework of @tctx and
@physbuzz, and the 7-mod-24 positioned-vertex localization of @anuragbhatnagar.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3

open Finset
open Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3
  (exclude_seed_multiple seed_valuation)

/-- Bounding wide vertices (4 | q + 1) in the canonical fibre of (2^(8*l)+1)/257
uniformly bounds any prime divisor l of v_2(n)/8. -/
def H1 : Prop :=
  ∀ E W : ℕ, ∃ L : ℕ, ∀ n l : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → l.Prime → l ∣ padicValNat 2 n / 8 →
    let P := (n.primeFactors.erase 2).erase 257
    let F := (2 ^ (8 * l) + 1) / 257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
    (T.filter fun q => 4 ∣ q + 1).card ≤ W →
    l ≤ L

/-- For bounded repeat exponent E, the divisor count of v_2(n)/8 is uniformly bounded. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → (padicValNat 2 n / 8).divisors.card ≤ D

/-- For bounded repeat exponent E, the sharpened odd-valuation target set in the
canonical fibre of (2^(8*l)+1)/257 has uniformly bounded cardinality for every
prime l dividing v_2(n)/8. -/
def H3 : Prop :=
  ∀ E : ℕ, ∃ W : ℕ, ∀ n l : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    n.factorization 257 ≤ E → l.Prime → l ∣ padicValNat 2 n / 8 →
    let P := (n.primeFactors.erase 2).erase 257
    let F := (2 ^ (8 * l) + 1) / 257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
    let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
    (T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
      (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)).card ≤ W

/- ### Part 1: Odd 2-adic valuation sharpening and canonical-fibre window bound -/

theorem supply_local {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p)) :
    (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p + 1 → q ∈ P) ∧
    (∀ q ∈ P, ∀ p ∈ P, ∀ r ∈ P, q ∣ p + 1 → q ∣ r + 1 → p = r) ∧
    (∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q * q ∣ p + 1) := by
  have hz : Nat.Prime 257 := by norm_num
  have hP2 : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  obtain ⟨cl, _, own, _, _, sq, _, _⟩ := facts hP2 (prime_dvd_prime_pow (e := e) hz) bal
  exact ⟨fun q hq h2 h7 => cl q hq h2 (by simpa using h7),
    fun q hq => own q (hP q hq).1 (hP q hq).2.1 (by simpa using (hP q hq).2.2),
    fun q hq h2 h7 => sq q hq h2 (by simpa using h7)⟩

private theorem parent_slot_local {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (q : ℕ) :
    ∃ r : ℕ, ∀ p ∈ P, q ∈ P → q ∣ p + 1 → p = r := by
  by_cases h : ∃ r ∈ P, q ∈ P ∧ q ∣ r + 1
  · obtain ⟨r, hr, _, hd⟩ := h
    exact ⟨r, fun p hp hq hd' => (supply_local hP bal).2.1 q hq p hp r hr hd' hd⟩
  · exact ⟨0, fun p hp hq hd => (h ⟨p, hp, hq, hd⟩).elim⟩

private theorem odd_part_of_even_val {p : ℕ} (hp1 : p % 3 = 1)
    (heven : Even ((p + 1).factorization 2)) :
    ∃ u : ℕ, u ∣ p + 1 ∧ ¬ 2 ∣ u ∧ u % 3 = 2 := by
  obtain ⟨k, u, hu_odd, hmul⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero p) 2 (by norm_num)
  change p + 1 = 2 ^ k * u at hmul
  have hk : (p + 1).factorization 2 = k := by
    have hu0 : u ≠ 0 := fun h => by simp [h] at hmul
    rw [hmul, Nat.factorization_mul (by positivity) hu0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hu_odd, add_zero]
  rw [hk] at heven
  obtain ⟨j, hj⟩ := heven
  have hpow : (2 ^ k) % 3 = 1 := by
    rw [hj, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have hmod := congrArg (· % 3) hmul
  rw [Nat.mul_mod, hpow] at hmod
  exact ⟨u, hmul ▸ dvd_mul_left u (2 ^ k), hu_odd, by omega⟩

/-- Every non-exceptional wide prime in P satisfies p = 7 mod 24, 257 not dividing p + 1,
and Odd ((p + 1).factorization 2). -/
theorem wide_count_odd {a e : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (sub : T ⊆ P) :
    (T.filter fun p => 4 ∣ p + 1).card ≤
      (T.filter fun p => p % 24 = 7 ∧ ¬ 257 ∣ p + 1 ∧ Odd ((p + 1).factorization 2)).card +
      (T.filter fun p => 257 ∣ p + 1).card + 3 := by
  obtain ⟨h, own3⟩ := parent_slot_local hP bal 3
  obtain ⟨g, ownh⟩ := parent_slot_local hP bal h
  have residue (p : ℕ) (hp : p ∈ P) (r : p % 3 = 2) : p = h := by
    have hd : 3 ∣ p + 1 := by omega
    exact own3 p hp ((supply_local hP bal).1 3 Nat.prime_three (by omega) (by omega) p hp hd) hd
  let oddSeven := fun p : ℕ => p % 24 = 7 ∧ ¬ 257 ∣ p + 1 ∧ Odd ((p + 1).factorization 2)
  let X := T.filter oddSeven
  let M := T.filter (fun p => 257 ∣ p + 1)
  let exc : Finset ℕ := {3, h, g}
  have incl : T.filter (fun p => 4 ∣ p + 1) ⊆ (X ∪ M) ∪ exc := by
    intro p hp
    obtain ⟨ht, hw⟩ := mem_filter.mp hp
    have pp := (hP p (sub ht)).1
    by_cases mark : 257 ∣ p + 1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, mark⟩))
    by_cases div3 : 3 ∣ p
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp div3
      exact mem_union_right _ (by simp [exc, eq])
    by_cases r2 : p % 3 = 2
    · exact mem_union_right _ (by simp [exc, residue p (sub ht) r2])
    have hp1 : p % 3 = 1 := by
      have : p % 3 ≠ 0 := fun h0 => div3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    by_cases hodd : Odd ((p + 1).factorization 2)
    · have hge2 : 2 ≤ (p + 1).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (by simpa using hw)
      have hge3 : 3 ≤ (p + 1).factorization 2 := by
        obtain ⟨k, hk⟩ := hodd; omega
      have h8 : 8 ∣ p + 1 := by
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hge3
        simpa using this
      have h24 : p % 24 = 7 := by omega
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, h24, mark, hodd⟩))
    · have heven : Even ((p + 1).factorization 2) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨u, hud, uodd, u2⟩ := odd_part_of_even_val hp1 heven
      obtain ⟨q, qprime, du, rq⟩ := exists_prime_mod3 u u2
      have q2 : q ≠ 2 := by rintro rfl; exact uodd du
      have hd : q ∣ p + 1 := du.trans hud
      have q257 : q ≠ 257 := fun eq => mark (eq ▸ hd)
      have qm := (supply_local hP bal).1 q qprime q2 q257 p (sub ht) hd
      have eq := residue q qm rq
      have pg := ownh p (sub ht) (eq ▸ qm) (eq ▸ hd)
      exact mem_union_right _ (by simp [exc, pg])
  have a1 := card_le_card incl
  have a2 := card_union_le (X ∪ M) exc
  have a3 := card_union_le X M
  have a4 : exc.card ≤ 3 := by
    calc
      _ ≤ ({h, g} : Finset ℕ).card + 1 := card_insert_le _ _
      _ ≤ _ := by have := card_insert_le h ({g} : Finset ℕ); simp at this; omega
  change _ ≤ X.card + M.card + 3
  omega

private theorem mark_count_local {a e : ℕ} {P U : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (he : 0 < e) (hseed : (2 ^ a + 1).factorization 257 = 1) (sub : U ⊆ P) :
    (U.filter fun p => 257 ∣ p + 1).card ≤ e - 1 := by
  have hz : Nat.Prime 257 := by norm_num
  have hunit : ¬ 257 ∣ 1 + 257 ^ e := by
    have hpow : 257 ∣ 257 ^ e := dvd_pow_self 257 he.ne'
    omega
  have hprod : (∏ p ∈ P, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p
  have hplain : (∏ p ∈ P, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hP p hp).1.ne_zero
  have hfac := congrArg (fun z : ℕ => z.factorization 257) bal
  have hplain0 : (∏ p ∈ P, p).factorization 257 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hP p hp).1.ne_zero)]
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact (hP p hp).2.2 ((Nat.prime_dvd_prime_iff_eq hz (hP p hp).1).mp hd).symm
  have htwo0 : (2 ^ (a + 1)).factorization 257 = 0 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_apply, if_neg (by norm_num)]
  have h257e : (257 ^ e).factorization 257 = e := by
    rw [hz.factorization_pow, Finsupp.single_eq_same]
  rw [Nat.factorization_mul (by positivity) hprod, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    hseed, Nat.factorization_eq_zero_of_not_dvd hunit, add_zero,
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_mul (by positivity) hplain, Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    htwo0, zero_add, h257e, hplain0, add_zero] at hfac
  calc
    (U.filter fun p => 257 ∣ p + 1).card
        = ∑ _p ∈ U.filter (fun p => 257 ∣ p + 1), 1 := by simp
    _ ≤ ∑ p ∈ U.filter (fun p => 257 ∣ p + 1), (p + 1).factorization 257 :=
        sum_le_sum fun p hp =>
          (hz.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (mem_filter.mp hp).2
    _ ≤ ∑ p ∈ P, (p + 1).factorization 257 :=
        sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans sub) (by simp)
    _ ≤ e - 1 := by
        have hfac' : 1 + ∑ p ∈ P, (p + 1).factorization 257 = e := by
          simpa only [Finsupp.finsetSum_apply] using hfac
        omega

private theorem root_residue {l r : ℕ} (hl : Odd l) (hr : r.Prime) (h2 : r ≠ 2)
    (hd : r ∣ (2 ^ (8 * l) + 1) / 257) : r % 16 = 1 := by
  have hd257 : 257 ∣ 2 ^ (8 * l) + 1 := by
    rw [← show (2 : ℕ) ^ 8 + 1 = 257 by norm_num, pow_mul]
    simpa only [one_pow] using hl.nat_add_dvd_pow_add_pow (2 ^ 8) 1
  have hF : 257 * ((2 ^ (8 * l) + 1) / 257) = 2 ^ (8 * l) + 1 := Nat.mul_div_cancel' hd257
  have hrpow : r ∣ 1 + (2 ^ l) ^ 8 := by
    have h1 := hd.trans (dvd_mul_left _ 257)
    rw [hF, add_comm, mul_comm 8 l, pow_mul] at h1
    exact h1
  have : Fact r.Prime := ⟨hr⟩
  have hcast := (ZMod.natCast_eq_zero_iff (1 + (2 ^ l) ^ 8) r).mpr hrpow
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at hcast
  have hpow : ((2 ^ l : ℕ) : ZMod r) ^ 8 = -1 := by linear_combination hcast
  have hminus : (-1 : ZMod r) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod r) = 0 := by linear_combination -h
    have hdv := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast htwo)
    exact h2 ((Nat.dvd_prime Nat.prime_two).mp hdv |>.resolve_left hr.ne_one)
  have hnz : ((2 ^ l : ℕ) : ZMod r) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num : (8 : ℕ) ≠ 0)] at hpow
    exact one_ne_zero (neg_eq_zero.mp hpow.symm)
  have hord : orderOf ((2 ^ l : ℕ) : ZMod r) = 2 ^ (3 + 1) := by
    apply orderOf_eq_prime_pow (p := 2) (n := 3)
    · exact hpow.trans_ne hminus
    · change ((2 ^ l : ℕ) : ZMod r) ^ 16 = 1
      rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, hpow]
      norm_num
  have h16 : 16 ∣ r - 1 := by
    change 2 ^ (3 + 1) ∣ r - 1
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one hnz
  have hr2 : 2 ≤ r := hr.two_le
  obtain ⟨k, hk⟩ := h16
  omega

private theorem factor_three_mod_four (n : ℕ) :
    n % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 4 = 3 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p b hp ih =>
    intro h
    by_cases h3 : p % 4 = 3
    · exact ⟨p, hp, dvd_mul_right .., h3⟩
    · have hb : b % 4 = 3 := by
        rw [Nat.mul_mod] at h
        have := Nat.mod_lt p (by norm_num : 0 < 4)
        have := Nat.mod_lt b (by norm_num : 0 < 4)
        interval_cases x : p % 4 <;> interval_cases y : b % 4 <;> omega
      obtain ⟨q, hq, hd, hr⟩ := ih hb
      exact ⟨q, hq, dvd_mul_of_dvd_right hd _, hr⟩

/-- At most e + 2 unmarked odd-valuation 7-mod-24 vertices in the canonical fibre
fail the positioned test. -/
theorem position_exceptions_odd {a e l : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (he : 0 < e) (hseed : (2 ^ a + 1).factorization 257 = 1) (hl : Odd l) :
    let F := (2 ^ (8 * l) + 1) / 257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
    let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
    let G := T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
      (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)
    ((T.filter oddSeven) \ G).card ≤ e + 2 := by
  let F := (2 ^ (8 * l) + 1) / 257
  set T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
  let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
  let G := T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
    (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)
  let A := (T.filter oddSeven) \ G
  let V := T.filter (fun p => ¬ oddSeven p)
  let B := V.filter (fun p => 4 ∣ p + 1)
  have sub : T ⊆ P := filter_subset _ _
  have sevenParent : ∀ q ∈ T, q % 8 = 7 → ∃ p ∈ T, q ∣ p + 1 := by
    intro q hq hres
    obtain ⟨qm, r, rm, hroot, path⟩ := mem_filter.mp hq
    cases path with
    | refl =>
      have := root_residue hl (hP q qm).1 (hP q qm).2.1 hroot
      omega
    | @tail p _ prev step =>
      exact ⟨p, mem_filter.mpr ⟨step.1, r, rm, hroot, prev⟩, step.2.2⟩
  have rootSibling : ∀ p ∈ P, p ∣ F → ∀ q ∈ P, q % 8 = 7 → q ∣ p + 1 →
      ∃ z ∈ T, z ≠ q ∧ 4 ∣ z + 1 ∧ z ∣ p + 1 := by
    intro p pm hroot q qm hres hedge
    have rp := root_residue hl (hP p pm).1 (hP p pm).2.1 hroot
    have q2 := (hP q qm).2.1
    have cop := (Nat.coprime_primes (hP q qm).1 Nat.prime_two).mpr q2
    have half : q ∣ (p + 1) / 2 := cop.dvd_of_dvd_mul_left (by
      simpa only [show 2 * ((p + 1) / 2) = p + 1 by omega] using hedge)
    obtain ⟨s, hs⟩ := half
    have three : s % 4 = 3 := by
      have mod := congrArg (· % 4) hs
      simp only [Nat.mul_mod q s 4, show q % 4 = 3 by omega] at mod
      omega
    obtain ⟨z, hz, dz, rz⟩ := factor_three_mod_four s three
    have pd : 2 * (q * s) = p + 1 := by omega
    have zhd : z ∣ p + 1 := pd ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right dz q) 2
    have zm := (supply_local hP bal).1 z hz (by omega) (by omega) p pm zhd
    have zT : z ∈ T :=
      mem_filter.mpr ⟨zm, p, pm, hroot, Relation.ReflTransGen.tail .refl ⟨pm, zm, zhd⟩⟩
    refine ⟨z, zT, ?_, by omega, zhd⟩
    intro eq
    subst z
    exact (supply_local hP bal).2.2 q (hP q qm).1 q2 (hP q qm).2.2 p pm
      (pd ▸ dvd_mul_of_dvd_right (mul_dvd_mul_left q dz) 2)
  have targets (q : ℕ) (hq : q ∈ A) : q ∈ T ∧ oddSeven q ∧ q ∉ G := by
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hq
    exact ⟨(mem_filter.mp hm).1, (mem_filter.mp hm).2, hn⟩
  have chooseSibling (q : ℕ) (hq : q ∈ A) : ∃ z ∈ B, ∃ p ∈ T, q ∣ p + 1 ∧ z ∣ p + 1 := by
    obtain ⟨qt, good, missing⟩ := targets q hq
    have seven8 : q % 8 = 7 := by have := good.1; omega
    obtain ⟨p, pt, edge⟩ := sevenParent q qt seven8
    have root : p ∣ F := by
      by_contra nr
      exact missing (mem_filter.mpr ⟨qt, good, p, pt, edge, Or.inl nr⟩)
    obtain ⟨z, zt, ne, wide, ze⟩ := rootSibling p (sub pt) root q (sub qt) seven8 edge
    have bad : ¬ oddSeven z := fun zg =>
      missing (mem_filter.mpr ⟨qt, good, p, pt, edge, Or.inr ⟨z, zt, ne, zg, ze⟩⟩)
    exact ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨zt, bad⟩, wide⟩, p, pt, edge, ze⟩
  let f (q : ℕ) := if h : q ∈ A then (chooseSibling q h).choose else 0
  have spec {q : ℕ} (h : q ∈ A) : f q ∈ B ∧ ∃ p ∈ T, q ∣ p + 1 ∧ f q ∣ p + 1 := by
    simpa [f, h] using (chooseSibling q h).choose_spec
  have inj : (A : Set ℕ).InjOn f := by
    intro q hq r hr eq
    obtain ⟨zb, p, pt, qe, ze⟩ := spec hq
    obtain ⟨_, s, st, re, zs⟩ := spec hr
    rw [← eq] at zs
    have zt : f q ∈ T := (mem_filter.mp (mem_filter.mp zb).1).1
    have ps := (supply_local hP bal).2.1 (f q) (sub zt) p (sub pt) s (sub st) ze zs
    subst s
    by_contra neq
    obtain ⟨qt, qgood, missing⟩ := targets q hq
    obtain ⟨rt, rgood, _⟩ := targets r hr
    exact missing (mem_filter.mpr ⟨qt, qgood, p, pt, qe, Or.inr ⟨r, rt, Ne.symm neq, rgood, re⟩⟩)
  have card := card_le_card_of_injOn f (fun _ h => (spec h).1) inj
  have vs : V ⊆ P := (filter_subset _ _).trans sub
  have wide := wide_count_odd hP bal vs
  have zero : (V.filter oddSeven).card = 0 := by simp [V, Finset.filter_filter]
  have marks := mark_count_local hP bal he hseed vs
  change B.card ≤ (V.filter oddSeven).card + (V.filter fun p => 257 ∣ p + 1).card + 3 at wide
  change A.card ≤ e + 2
  omega

/-- Uniform window bound reducing wide vertices (4 | q + 1) to sharpened odd-valuation
positioned vertices at cost 2 * (e + 2). -/
theorem window_positions_odd {a e l : ℕ} {P U : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (he : 0 < e) (hseed : (2 ^ a + 1).factorization 257 = 1) (hl : Odd l)
    (subU : U ⊆ P.filter fun p => ∃ r ∈ P, r ∣ (2 ^ (8 * l) + 1) / 257 ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p) :
    let F := (2 ^ (8 * l) + 1) / 257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
    let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
    let G := T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
      (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)
    (U.filter fun q => 4 ∣ q + 1).card ≤ (U ∩ G).card + 2 * (e + 2) := by
  let F := (2 ^ (8 * l) + 1) / 257
  set T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
  let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
  let G := T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
    (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)
  have us : U ⊆ P := subU.trans (filter_subset _ _)
  have w := wide_count_odd hP bal us
  have m := mark_count_local hP bal he hseed us
  have h := position_exceptions_odd hP bal he hseed hl
  have incl : U.filter oddSeven ⊆ (U ∩ G) ∪ ((T.filter oddSeven) \ G) := by
    intro q hq
    obtain ⟨qu, qg⟩ := mem_filter.mp hq
    by_cases g : q ∈ G
    · exact mem_union_left _ (mem_inter.mpr ⟨qu, g⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨subU qu, qg⟩, g⟩)
  have le := (card_le_card incl).trans (card_union_le _ _)
  change (U.filter fun q => 4 ∣ q + 1).card ≤
    (U.filter oddSeven).card + (U.filter fun p => 257 ∣ p + 1).card + 3 at w
  change ((T.filter oddSeven) \ G).card ≤ e + 2 at h
  change (U.filter fun q => 4 ∣ q + 1).card ≤ (U ∩ G).card + 2 * (e + 2)
  omega

/- ### Part 2: Reusable structural obstructions for downstream work on H3 -/

/-- No odd l >= 5 admits an unmarked unbranched prime stem of length 12 descending
from x 0 = (2^(8*l) + 1) / 257: a proper multiple of 11 always occurs by step 12. -/
theorem no_unmarked_top_stem_len_twelve {l : ℕ} (hl : Odd l) (h5 : 5 ≤ l)
    {x v : ℕ → ℕ}
    (hx0 : 257 * x 0 = 2 ^ (8 * l) + 1)
    (hprime : ∀ t ≤ 12, (x t).Prime ∧ x t ≠ 2)
    (hstep : ∀ t < 12, 2 ^ (v t) * x (t + 1) = x t + 1) : False := by
  let stemConst : ℕ → ℕ := fun r => if r = 0 then 1 else 257 - 2 ^ (8 - r)
  let stemNum : ℕ → ℕ → ℕ := fun l t => 2 ^ (8 * (l - 2 * (t / 8)) - t % 8) + stemConst (t % 8)
  let hitStep11 : ℕ → ℕ := fun l =>
    match l % 10 with
    | 7 => 2
    | 9 => 3
    | 3 => 4
    | 1 => 11
    | _ => 12
  have hodd : ∀ t ≤ 12, Odd (x t) := fun t ht => (hprime t ht).1.odd_of_ne_two (hprime t ht).2
  have stemConst_odd : ∀ r < 8, Odd (stemConst r) := by
    intro r hr
    apply Nat.odd_iff.mpr
    dsimp only [stemConst]
    interval_cases r <;> norm_num
  have stemConst_step : ∀ r < 7, stemConst r + 257 = 2 * stemConst (r + 1) := by
    intro r hr
    dsimp only [stemConst]
    interval_cases r <;> norm_num
  have unique_odd : ∀ {k m a b : ℕ}, Odd a → Odd b → 2 ^ k * a = 2 ^ m * b → a = b := by
    intro k m a b ha hb heq
    have h1 : (2 ^ k * a).factorization 2 = (2 ^ m * b).factorization 2 :=
      congrArg (fun z => z.factorization 2) heq
    have ha0 : a ≠ 0 := by obtain ⟨r, rfl⟩ := ha; omega
    have hb0 : b ≠ 0 := by obtain ⟨r, rfl⟩ := hb; omega
    have hfa : a.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.odd_iff.mp ha |> fun h => by omega)
    have hfb : b.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.odd_iff.mp hb |> fun h => by omega)
    rw [Nat.factorization_mul (by positivity) ha0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hfa, add_zero,
      Nat.factorization_mul (by positivity) hb0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, hfb, add_zero] at h1
    rw [h1] at heq
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ m) heq
  have hform : ∀ t ≤ 12, 257 * x t = stemNum l t := by
    intro t ht
    induction t with
    | zero => simpa [stemNum, stemConst] using hx0
    | succ t ih =>
      have hprev := ih (by omega)
      have hst := hstep t (by omega)
      have hmul : 2 ^ (v t) * (257 * x (t + 1)) = stemNum l t + 257 := by
        calc
          2 ^ (v t) * (257 * x (t + 1)) = 257 * (2 ^ (v t) * x (t + 1)) := by ring
          _ = 257 * (x t + 1) := by rw [hst]
          _ = 257 * x t + 257 := by ring
          _ = stemNum l t + 257 := by rw [hprev]
      have hodd_next : Odd (257 * x (t + 1)) := (by decide : Odd 257).mul (hodd (t + 1) ht)
      have hodd_stem : Odd (stemNum l (t + 1)) := by
        dsimp only [stemNum]
        have hev : Even (2 ^ (8 * (l - 2 * ((t + 1) / 8)) - (t + 1) % 8)) :=
          even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        exact hev.add_odd (stemConst_odd _ (by omega))
      by_cases hlt : t % 8 < 7
      · have heq : stemNum l t + 257 = 2 ^ 1 * stemNum l (t + 1) := by
          dsimp only [stemNum]
          have hmod : (t + 1) % 8 = t % 8 + 1 := by omega
          have hexp : 8 * (l - 2 * (t / 8)) - t % 8 =
              (8 * (l - 2 * ((t + 1) / 8)) - (t + 1) % 8) + 1 := by omega
          have hcs := stemConst_step (t % 8) hlt
          rw [hexp, pow_succ', hmod, pow_one]
          omega
        exact unique_odd hodd_next hodd_stem (hmul.trans heq)
      · have ht7 : t = 7 := by omega
        subst ht7
        have heq : stemNum l 7 + 257 = 2 ^ 9 * stemNum l 8 := by
          dsimp only [stemNum]
          have h7 : stemConst (7 % 8) = 255 := by dsimp only [stemConst]; norm_num
          have h8 : stemConst (8 % 8) = 1 := by dsimp only [stemConst]; norm_num
          have hexp : 8 * (l - 2 * (7 / 8)) - 7 % 8 = 9 + (8 * (l - 2 * (8 / 8)) - 8 % 8) := by
            omega
          rw [h7, h8, hexp, pow_add]
          ring
        exact unique_odd hodd_next hodd_stem (hmul.trans heq)
  have hhit : hitStep11 l ≤ 12 ∧ 11 ∣ stemNum l (hitStep11 l) := by
    obtain ⟨m, rfl⟩ := hl
    have hmod : (2 * m + 1) % 10 = 1 ∨ (2 * m + 1) % 10 = 3 ∨
        (2 * m + 1) % 10 = 5 ∨ (2 * m + 1) % 10 = 7 ∨ (2 * m + 1) % 10 = 9 := by omega
    have h210 : 2 ^ 10 ≡ 1 [MOD 11] := by norm_num [Nat.ModEq]
    rcases hmod with h | h | h | h | h
    · refine ⟨by simp [hitStep11, h], ?_⟩
      obtain ⟨q, hq⟩ : ∃ q, 2 * m + 1 = 10 * q + 1 := ⟨(2 * m + 1) / 10, by omega⟩
      simp only [hitStep11, h, stemNum, stemConst]
      have hexp : 8 * (2 * m + 1 - 2 * (11 / 8)) - 11 % 8 = 10 * (8 * q - 2) + 9 := by omega
      rw [hexp]
      have hpow : 2 ^ (10 * (8 * q - 2) + 9) ≡ 2 ^ 9 [MOD 11] := by
        rw [pow_add, pow_mul]
        simpa only [one_pow, one_mul] using (h210.pow (8 * q - 2)).mul_right (2 ^ 9)
      exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_right _).trans (by norm_num [Nat.ModEq]))
    · refine ⟨by simp [hitStep11, h], ?_⟩
      obtain ⟨q, hq⟩ : ∃ q, 2 * m + 1 = 10 * q + 3 := ⟨(2 * m + 1) / 10, by omega⟩
      simp only [hitStep11, h, stemNum, stemConst]
      have hexp : 8 * (2 * m + 1 - 2 * (4 / 8)) - 4 % 8 = 10 * (8 * q + 2) := by omega
      rw [hexp]
      have hpow : 2 ^ (10 * (8 * q + 2)) ≡ 1 [MOD 11] := by
        rw [pow_mul]
        simpa only [one_pow] using h210.pow (8 * q + 2)
      exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_right _).trans (by norm_num [Nat.ModEq]))
    · refine ⟨by simp [hitStep11, h], ?_⟩
      obtain ⟨q, hq⟩ : ∃ q, 2 * m + 1 = 10 * q + 5 := ⟨(2 * m + 1) / 10, by omega⟩
      simp only [hitStep11, h, stemNum, stemConst]
      have hexp : 8 * (2 * m + 1 - 2 * (12 / 8)) - 12 % 8 = 10 * (8 * q + 2) := by omega
      rw [hexp]
      have hpow : 2 ^ (10 * (8 * q + 2)) ≡ 1 [MOD 11] := by
        rw [pow_mul]
        simpa only [one_pow] using h210.pow (8 * q + 2)
      exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_right _).trans (by norm_num [Nat.ModEq]))
    · refine ⟨by simp [hitStep11, h], ?_⟩
      obtain ⟨q, hq⟩ : ∃ q, 2 * m + 1 = 10 * q + 7 := ⟨(2 * m + 1) / 10, by omega⟩
      simp only [hitStep11, h, stemNum, stemConst]
      have hexp : 8 * (2 * m + 1 - 2 * (2 / 8)) - 2 % 8 = 10 * (8 * q + 5) + 4 := by omega
      rw [hexp]
      have hpow : 2 ^ (10 * (8 * q + 5) + 4) ≡ 2 ^ 4 [MOD 11] := by
        rw [pow_add, pow_mul]
        simpa only [one_pow, one_mul] using (h210.pow (8 * q + 5)).mul_right (2 ^ 4)
      exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_right _).trans (by norm_num [Nat.ModEq]))
    · refine ⟨by simp [hitStep11, h], ?_⟩
      obtain ⟨q, hq⟩ : ∃ q, 2 * m + 1 = 10 * q + 9 := ⟨(2 * m + 1) / 10, by omega⟩
      simp only [hitStep11, h, stemNum, stemConst]
      have hexp : 8 * (2 * m + 1 - 2 * (3 / 8)) - 3 % 8 = 10 * (8 * q + 6) + 9 := by omega
      rw [hexp]
      have hpow : 2 ^ (10 * (8 * q + 6) + 9) ≡ 2 ^ 9 [MOD 11] := by
        rw [pow_add, pow_mul]
        simpa only [one_pow, one_mul] using (h210.pow (8 * q + 6)).mul_right (2 ^ 9)
      exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_right _).trans (by norm_num [Nat.ModEq]))
  obtain ⟨htle, hdvd⟩ := hhit
  set t := hitStep11 l
  have hxt := hform t htle
  rw [← hxt] at hdvd
  have h11 : 11 ∣ x t := (by norm_num : Nat.Coprime 11 257).dvd_of_dvd_mul_left hdvd
  have heq : x t = 11 :=
    ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 11) (hprime t htle).1).mp h11).symm
  have hbig : 2 ^ 20 ≤ stemNum l t := by
    dsimp only [stemNum]
    have hexp : 20 ≤ 8 * (l - 2 * (t / 8)) - t % 8 := by omega
    exact (Nat.pow_le_pow_right (by norm_num : 0 < 2) hexp).trans (Nat.le_add_right _ _)
  rw [heq] at hxt
  norm_num at hbig
  omega

private theorem gap_lt_of_recurrence {A L : ℕ} {Δ M : ℕ → ℤ}
    (hM : ∀ r < L, 2 ≤ M r)
    (hrec : ∀ r < L, Δ (r + 1) = M r * Δ r - (A : ℤ))
    (htop : Δ L < A) :
    ∀ r ≤ L, Δ r < A := by
  intro r hr
  by_contra! hge
  have hge_all : ∀ k, r + k ≤ L → (A : ℤ) ≤ Δ (r + k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hge
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := hrec (r + k) (by omega)
      have hm := hM (r + k) (by omega)
      have : r + (k + 1) = (r + k) + 1 := by omega
      rw [this, hstep]
      nlinarith
  have := hge_all (L - r) (by omega)
  rw [Nat.add_sub_cancel' hr] at this
  linarith

private theorem unique_jump_of_window {A Δ v₁ v₂ : ℕ}
    (h1 : A < 2 ^ v₁ * Δ ∧ 2 ^ v₁ * Δ < 2 * A)
    (h2 : A < 2 ^ v₂ * Δ ∧ 2 ^ v₂ * Δ < 2 * A) : v₁ = v₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : 2 * (2 ^ v₁ * Δ) ≤ 2 ^ v₂ * Δ := by
      have : 2 ^ (v₁ + 1) ≤ 2 ^ v₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ'] at this
      calc 2 * (2 ^ v₁ * Δ) = (2 * 2 ^ v₁) * Δ := by ring
        _ ≤ 2 ^ v₂ * Δ := Nat.mul_le_mul_right Δ this
    omega
  · have hmul : 2 * (2 ^ v₂ * Δ) ≤ 2 ^ v₁ * Δ := by
      have : 2 ^ (v₂ + 1) ≤ 2 ^ v₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ'] at this
      calc 2 * (2 ^ v₂ * Δ) = (2 * 2 ^ v₂) * Δ := by ring
        _ ≤ 2 ^ v₁ * Δ := Nat.mul_le_mul_right Δ this
    omega

private lemma gap_rec_nat {A B C₀ L : ℕ} {p v V Δ : ℕ → ℕ}
    (hstep : ∀ r < L, p (r + 1) + 1 = 2 ^ (v r) * p r ∧ 1 ≤ v r)
    (hVstep : ∀ r < L, V (r + 1) = V r + v r)
    (hΔeq : ∀ r ≤ L, A * p r = B * 2 ^ (V r) * C₀ + Δ r) :
    ∀ r < L, Δ (r + 1) + A = 2 ^ (v r) * Δ r := by
  intro r hr
  have h1 := hΔeq r (by omega)
  have h2 := hΔeq (r + 1) (by omega)
  have hp := (hstep r hr).1
  have hV : 2 ^ (V (r + 1)) = 2 ^ (V r) * 2 ^ (v r) := by rw [hVstep r hr, pow_add]
  have hmul : A * (p (r + 1) + 1) = 2 ^ (v r) * (A * p r) := by rw [hp]; ring
  rw [mul_add, mul_one, h2, h1, hV] at hmul
  nlinarith

private lemma gap_lt_of_chain {A B C₀ L : ℕ} {p v V Δ : ℕ → ℕ}
    (hstep : ∀ r < L, p (r + 1) + 1 = 2 ^ (v r) * p r ∧ 1 ≤ v r)
    (hVstep : ∀ r < L, V (r + 1) = V r + v r)
    (hΔeq : ∀ r ≤ L, A * p r = B * 2 ^ (V r) * C₀ + Δ r)
    (hΔtop : Δ L < A) :
    ∀ r ≤ L, Δ r < A := by
  have hrec_nat := gap_rec_nat hstep hVstep hΔeq
  have hrec : ∀ r < L, (Δ (r + 1) : ℤ) = (2 ^ (v r) : ℤ) * (Δ r : ℤ) - (A : ℤ) := by
    intro r hr
    have h : (Δ (r + 1) : ℤ) + (A : ℤ) = (2 ^ (v r) : ℤ) * (Δ r : ℤ) := by
      exact_mod_cast hrec_nat r hr
    linarith
  have hM : ∀ r < L, (2 : ℤ) ≤ (2 ^ (v r) : ℤ) := by
    intro r hr
    have : 2 ^ 1 ≤ 2 ^ (v r) := Nat.pow_le_pow_right (by norm_num) (hstep r hr).2
    exact_mod_cast this
  intro r hr
  have hlt :=
    gap_lt_of_recurrence (A := A) (Δ := fun k => (Δ k : ℤ)) hM hrec (by exact_mod_cast hΔtop) r hr
  exact_mod_cast hlt

/-- Fermat's Little Theorem bounds any periodic unmarked generalized unary prime chain,
uniformly in arbitrary dyadic jump sizes v r >= 1. -/
theorem periodic_unmarked_chain_bounded {A B C₀ L r₀ T : ℕ} {p v V Δ : ℕ → ℕ}
    (hT : 0 < T) (hr₀ : r₀ ≤ L)
    (hprime : ∀ r ≤ L, (p r).Prime ∧ p r ≠ 2 ∧ ¬ p r ∣ A)
    (hstep : ∀ r < L, p (r + 1) + 1 = 2 ^ (v r) * p r ∧ 1 ≤ v r)
    (hVstep : ∀ r < L, V (r + 1) = V r + v r)
    (hΔeq : ∀ r ≤ L, A * p r = B * 2 ^ (V r) * C₀ + Δ r)
    (hΔpos : ∀ r ≤ L, 0 < Δ r)
    (hΔtop : Δ L < A)
    (hcyc : r₀ + T ≤ L ∧ Δ (r₀ + T) = Δ r₀) :
    L < r₀ + (p r₀ - 1) * T := by
  have hΔlt := gap_lt_of_chain hstep hVstep hΔeq hΔtop
  have hrec_nat := gap_rec_nat hstep hVstep hΔeq
  have hv_det : ∀ r₁ r₂, r₁ < L → r₂ < L → Δ r₁ = Δ r₂ →
      v r₁ = v r₂ ∧ Δ (r₁ + 1) = Δ (r₂ + 1) := by
    intro r₁ r₂ hr₁ hr₂ heq
    have hb1 : A < 2 ^ (v r₁) * Δ r₁ ∧ 2 ^ (v r₁) * Δ r₁ < 2 * A := by
      have := hrec_nat r₁ hr₁; have := hΔpos (r₁ + 1) (by omega)
      have := hΔlt (r₁ + 1) (by omega); omega
    have hb2 : A < 2 ^ (v r₂) * Δ r₁ ∧ 2 ^ (v r₂) * Δ r₁ < 2 * A := by
      have := hrec_nat r₂ hr₂; rw [← heq] at this
      have := hΔpos (r₂ + 1) (by omega); have := hΔlt (r₂ + 1) (by omega); omega
    have hv := unique_jump_of_window hb1 hb2
    have h1 := hrec_nat r₁ hr₁; have h2 := hrec_nat r₂ hr₂
    rw [hv, heq] at h1
    exact ⟨hv, by omega⟩
  have hper : ∀ j, r₀ + j + T ≤ L → Δ (r₀ + j + T) = Δ (r₀ + j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hcyc.2
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have := (hv_det (r₀ + j + T) (r₀ + j) (by omega) (by omega) hprev).2
      rw [show r₀ + (j + 1) + T = r₀ + j + T + 1 by omega,
        show r₀ + (j + 1) = r₀ + j + 1 by omega]
      exact this
  have hper_mul : ∀ k, r₀ + k * T ≤ L →
      Δ (r₀ + k * T) = Δ r₀ ∧ V (r₀ + k * T) = V r₀ + k * (V (r₀ + T) - V r₀) := by
    have hVmono : ∀ a b, a ≤ b → b ≤ L → V a ≤ V b := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha : a = 0 := by omega
        subst ha; exact le_rfl
      | succ b ih =>
        by_cases h : a = b + 1
        · subst h; exact le_rfl
        · have := ih (by omega) (by omega)
          have := hVstep b (by omega); omega
    have hVdiff : ∀ j, r₀ + j + T ≤ L → V (r₀ + j + T) - V (r₀ + j) = V (r₀ + T) - V r₀ := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hdj := hper j (by omega)
        have hvj := (hv_det (r₀ + j + T) (r₀ + j) (by omega) (by omega) hdj).1
        have h1 := hVstep (r₀ + j + T) (by omega)
        have h2 := hVstep (r₀ + j) (by omega)
        have hle1 := hVmono (r₀ + j) (r₀ + j + T) (by omega) (by omega)
        have hle2 := hVmono r₀ (r₀ + T) (by omega) hcyc.1
        rw [show r₀ + (j + 1) + T = r₀ + j + T + 1 by omega,
          show r₀ + (j + 1) = r₀ + j + 1 by omega, h1, h2, hvj]
        omega
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by nlinarith)
      have hdk : Δ (r₀ + (k + 1) * T) = Δ r₀ := by
        rw [show r₀ + (k + 1) * T = r₀ + k * T + T by ring]
        exact (hper (k * T) (by nlinarith)).trans hprev.1
      have hVk : V (r₀ + (k + 1) * T) = V r₀ + (k + 1) * (V (r₀ + T) - V r₀) := by
        have hd := hVdiff (k * T) (by nlinarith)
        have hle := hVmono (r₀ + k * T) (r₀ + k * T + T) (by omega) (by nlinarith)
        rw [show r₀ + (k + 1) * T = r₀ + k * T + T by ring]
        have hstepV : V (r₀ + k * T + T) = V (r₀ + k * T) + (V (r₀ + T) - V r₀) := by omega
        rw [hstepV, hprev.2]
        ring
      exact ⟨hdk, hVk⟩
  by_contra! hbig
  set q := p r₀
  set idx := r₀ + (q - 1) * T
  have hq : q.Prime := (hprime r₀ hr₀).1
  have hq2 : q ≠ 2 := (hprime r₀ hr₀).2.1
  have hqA : ¬ q ∣ A := (hprime r₀ hr₀).2.2
  have hidx_le : idx ≤ L := hbig
  obtain ⟨hΔsame, hVsame⟩ := hper_mul (q - 1) hidx_le
  have hp_lt : ∀ a b, a < b → b ≤ L → p a < p b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hst := (hstep b (by omega)).1
      have hv1 := (hstep b (by omega)).2
      have h2v : 2 ≤ 2 ^ (v b) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hv1; simpa using this
      have hpb : 2 ≤ p b := (hprime b (by omega)).1.two_le
      have hstep_lt : p b < p (b + 1) := by nlinarith
      by_cases he : a = b
      · subst he; exact hstep_lt
      · exact (ih (by omega) (by omega)).trans hstep_lt
  have hq_gt1 : 1 < q := hq.one_lt
  have hlt_idx : r₀ < idx := by
    dsimp only [idx]
    have : 0 < (q - 1) * T := Nat.mul_pos (by omega) hT
    omega
  have hgt : q < p idx := hp_lt r₀ idx hlt_idx hidx_le
  have heq1 := hΔeq r₀ hr₀
  have heq2 := hΔeq idx hidx_le
  rw [hΔsame, hVsame] at heq2
  set Vp := V (r₀ + T) - V r₀
  have hsub : A * (p idx - q) = B * 2 ^ (V r₀) * C₀ * (2 ^ ((q - 1) * Vp) - 1) := by
    have h1 : 1 ≤ 2 ^ ((q - 1) * Vp) := Nat.one_le_pow _ _ (by norm_num)
    have hpow : 2 ^ (V r₀ + (q - 1) * Vp) = 2 ^ (V r₀) * 2 ^ ((q - 1) * Vp) := pow_add ..
    rw [hpow] at heq2
    zify [hgt.le, h1] at heq1 heq2 ⊢
    linarith
  have hflt : q ∣ 2 ^ ((q - 1) * Vp) - 1 := by
    have : Fact q.Prime := ⟨hq⟩
    have h2nz : (2 : ZMod q) ≠ 0 := by
      intro h
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h)
      exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
    have h1 : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2nz
    have h2 : (2 : ZMod q) ^ ((q - 1) * Vp) = 1 := by rw [pow_mul, h1, one_pow]
    have hge1 : 1 ≤ 2 ^ ((q - 1) * Vp) := Nat.one_le_pow _ _ (by norm_num)
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h2, sub_self]
  have hdvd_lhs : q ∣ A * (p idx - q) := by
    rw [hsub]; exact dvd_mul_of_dvd_right hflt _
  have hcopA : Nat.Coprime q A := hq.coprime_iff_not_dvd.mpr hqA
  have hq_sub : q ∣ p idx - q := hcopA.dvd_of_dvd_mul_left hdvd_lhs
  have hq_pidx : q ∣ p idx := by
    have := Nat.dvd_add hq_sub (dvd_refl q)
    rwa [Nat.sub_add_cancel hgt.le] at this
  have hsame := (Nat.prime_dvd_prime_iff_eq hq (hprime idx hidx_le).1).mp hq_pidx
  omega

/-- Full Pigeonhole + Fermat length cutoff for an unmarked generalized unary prime chain. -/
theorem unmarked_chain_length_bound {A B C₀ L : ℕ} {p v V Δ : ℕ → ℕ}
    (hprime : ∀ r ≤ L, (p r).Prime ∧ p r ≠ 2 ∧ ¬ p r ∣ A)
    (hstep : ∀ r < L, p (r + 1) + 1 = 2 ^ (v r) * p r ∧ 1 ≤ v r)
    (hVstep : ∀ r < L, V (r + 1) = V r + v r)
    (hΔeq : ∀ r ≤ L, A * p r = B * 2 ^ (V r) * C₀ + Δ r)
    (hΔpos : ∀ r ≤ L, 0 < Δ r)
    (hΔtop : Δ L < A) :
    L < A ∨ ∃ r₀ < A, ∃ T < A, 0 < T ∧ L < r₀ + (p r₀ - 1) * T := by
  by_cases hshort : L < A
  · exact Or.inl hshort
  · right
    have hΔlt := gap_lt_of_chain hstep hVstep hΔeq hΔtop
    have hmaps : ∀ r ∈ Finset.range A, Δ r ∈ Finset.Ico 1 A := by
      intro r hr
      have hlt : r < A := Finset.mem_range.mp hr
      exact Finset.mem_Ico.mpr ⟨hΔpos r (by omega), hΔlt r (by omega)⟩
    have hcard : (Finset.Ico 1 A).card < (Finset.range A).card := by
      simp only [Nat.card_Ico, Finset.card_range]
      have hApos : 0 < A := by
        have := hΔlt 0 (by omega); omega
      omega
    obtain ⟨a, ha, b, hb, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    have haA : a < A := Finset.mem_range.mp ha
    have hbA : b < A := Finset.mem_range.mp hb
    rcases lt_or_gt_of_ne hne with hab | hba
    · refine ⟨a, haA, b - a, by omega, by omega, ?_⟩
      apply periodic_unmarked_chain_bounded (by omega) (by omega)
        hprime hstep hVstep hΔeq hΔpos hΔtop
      exact ⟨by omega, by rw [Nat.add_sub_cancel' hab.le]; exact heq.symm⟩
    · refine ⟨b, hbA, a - b, by omega, by omega, ?_⟩
      apply periodic_unmarked_chain_bounded (by omega) (by omega)
        hprime hstep hVstep hΔeq hΔpos hΔtop
      exact ⟨by omega, by rw [Nat.add_sub_cancel' hba.le]; exact heq⟩

/-- Forest Euler-characteristic bound on generalized chain bases:
bases + roots <= 2 * leaves + marks. -/
theorem generalized_chain_base_count {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ T, q ∣ p + 1 → q ∈ T)
    (owned : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p + 1 → q ∣ r + 1 → p = r)
    (square : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ T, ¬ q * q ∣ p + 1) :
    (T.filter fun p => ¬ ∃ q ∈ T, ∃ v ≥ 1, p + 1 = 2 ^ v * q).card +
      (T.filter fun q => ∀ p ∈ T, ¬ q ∣ p + 1).card ≤
    2 * (T.filter fun p => ∀ q ∈ T, ¬ q ∣ p + 1).card +
      (T.filter fun p => 257 ∣ p + 1).card := by
  let bases := T.filter (fun p => ¬ ∃ q ∈ T, ∃ v ≥ 1, p + 1 = 2 ^ v * q)
  let roots := T.filter (fun q => ∀ p ∈ T, ¬ q ∣ p + 1)
  let leaves := T.filter (fun p => ∀ q ∈ T, ¬ q ∣ p + 1)
  let marks := T.filter (fun p => 257 ∣ p + 1)
  let children := fun p => T.filter (fun q => q ∣ p + 1)
  have dis : (T : Set ℕ).PairwiseDisjoint children := by
    intro p hp r hr hne
    apply disjoint_left.mpr
    intro q hqp hqr
    exact hne (owned q (mem_filter.mp hqp).1 p hp r hr (mem_filter.mp hqp).2 (mem_filter.mp hqr).2)
  have hdis_r : Disjoint (T.biUnion children) roots := by
    rw [disjoint_left]
    intro q h1 h2
    obtain ⟨p, hp, hqp⟩ := mem_biUnion.mp h1
    exact (mem_filter.mp h2).2 p hp (mem_filter.mp hqp).2
  have hunion_r : T.biUnion children ∪ roots = T := by
    ext q
    simp only [mem_union, mem_biUnion, mem_filter, children, roots]
    constructor
    · rintro (⟨_, _, hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      by_cases h : ∃ p ∈ T, q ∣ p + 1
      · obtain ⟨p, hp, hd⟩ := h
        exact Or.inl ⟨p, hp, hq, hd⟩
      · push Not at h
        exact Or.inr ⟨hq, h⟩
  have heuler : (∑ p ∈ T, (children p).card) + roots.card = T.card := by
    rw [← card_biUnion dis, ← card_union_of_disjoint hdis_r, hunion_r]
  have hpt : ∀ p ∈ T,
      1 + (if p ∈ bases then 1 else 0) ≤
        (children p).card + 2 * (if p ∈ leaves then 1 else 0) + (if p ∈ marks then 1 else 0) := by
    intro p hp
    by_cases hleaf : p ∈ leaves
    · simp only [if_pos hleaf]
      split_ifs <;> omega
    have hpos : 1 ≤ (children p).card := by
      have hex : ∃ q ∈ T, q ∣ p + 1 := by
        by_contra hnone
        push Not at hnone
        exact hleaf (mem_filter.mpr ⟨hp, hnone⟩)
      obtain ⟨q, hq, hd⟩ := hex
      exact Finset.card_pos.mpr ⟨q, mem_filter.mpr ⟨hq, hd⟩⟩
    by_cases hmark : p ∈ marks
    · simp only [if_neg hleaf, if_pos hmark]
      split_ifs <;> omega
    by_cases hbase : p ∈ bases
    · simp only [if_neg hleaf, if_neg hmark, if_pos hbase]
      have h257 : ¬ 257 ∣ p + 1 := fun hd => hmark (mem_filter.mpr ⟨hp, hd⟩)
      have hp_odd : Odd p := (pr p hp).1.odd_of_ne_two (pr p hp).2
      have h2dvd : 2 ∣ p + 1 := by obtain ⟨k, hk⟩ := hp_odd; exact ⟨k + 1, by omega⟩
      obtain ⟨v, u, hu_odd, hmul⟩ :=
        Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero p) 2 (by norm_num)
      change p + 1 = 2 ^ v * u at hmul
      have hv1 : 1 ≤ v := by
        by_contra! hv0
        have hvz : v = 0 := by omega
        subst hvz
        simp only [pow_zero, one_mul] at hmul
        exact hu_odd (hmul ▸ h2dvd)
      have hu_ne1 : u ≠ 1 := by
        intro hu1
        rw [hu1, mul_one] at hmul
        apply hleaf
        refine mem_filter.mpr ⟨hp, fun q hq hd => ?_⟩
        rw [hmul] at hd
        exact (pr q hq).2 ((Nat.prime_dvd_prime_iff_eq (pr q hq).1 Nat.prime_two).mp
          ((pr q hq).1.dvd_of_dvd_pow hd))
      let q := u.minFac
      have hqp : q.Prime := Nat.minFac_prime hu_ne1
      have hqdu : q ∣ u := Nat.minFac_dvd u
      have hqd : q ∣ p + 1 := hqdu.trans (hmul ▸ dvd_mul_left u (2 ^ v))
      have hq2 : q ≠ 2 := fun h => hu_odd (h ▸ hqdu)
      have hq257 : q ≠ 257 := fun h => h257 (h ▸ hqd)
      have hqT : q ∈ T := closed q hqp hq2 hq257 p hp hqd
      have hqch : q ∈ children p := mem_filter.mpr ⟨hqT, hqd⟩
      obtain ⟨f, hf⟩ := hqdu
      have hf_ne1 : f ≠ 1 := by
        intro hf1
        rw [hf1, mul_one] at hf
        rw [hf] at hmul
        exact (mem_filter.mp hbase).2 ⟨q, hqT, v, hv1, hmul⟩
      let r := f.minFac
      have hrp : r.Prime := Nat.minFac_prime hf_ne1
      have hrdf : r ∣ f := Nat.minFac_dvd f
      have hrdu : r ∣ u := hf ▸ dvd_mul_of_dvd_right hrdf q
      have hrd : r ∣ p + 1 := hrdu.trans (hmul ▸ dvd_mul_left u (2 ^ v))
      have hr2 : r ≠ 2 := fun h => hu_odd (h ▸ hrdu)
      have hr257 : r ≠ 257 := fun h => h257 (h ▸ hrd)
      have hrT : r ∈ T := closed r hrp hr2 hr257 p hp hrd
      have hrch : r ∈ children p := mem_filter.mpr ⟨hrT, hrd⟩
      have hqr : q ≠ r := by
        intro heq
        have hsq_u : q * q ∣ u := by rw [hf]; exact Nat.mul_dvd_mul_left q (heq ▸ hrdf)
        exact square q hqp hq2 hq257 p hp (hsq_u.trans (hmul ▸ dvd_mul_left u (2 ^ v)))
      have h2 : 1 < (children p).card := Finset.one_lt_card.mpr ⟨q, hqch, r, hrch, hqr⟩
      omega
    · simp only [if_neg hleaf, if_neg hmark, if_neg hbase]
      omega
  have hsum := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  have hfilt_sub : ∀ S : Finset ℕ, S ⊆ T → T.filter (fun p => p ∈ S) = S := by
    intro S hS
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  rw [hfilt_sub bases (filter_subset _ _),
      hfilt_sub leaves (filter_subset _ _),
      hfilt_sub marks (filter_subset _ _)] at hsum
  change bases.card + roots.card ≤ 2 * leaves.card + marks.card
  omega

/-- Specialization of generalized_chain_base_count to a canonical descendant fibre. -/
theorem fibre_chain_base_count {a e F : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257)
    (bal : (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p))
    (he : 0 < e) (hseed : (2 ^ a + 1).factorization 257 = 1) :
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
    (T.filter fun p => ¬ ∃ q ∈ T, ∃ v ≥ 1, p + 1 = 2 ^ v * q).card +
      (T.filter fun q => ∀ p ∈ T, ¬ q ∣ p + 1).card ≤
    2 * (T.filter fun p => ∀ q ∈ T, ¬ q ∣ p + 1).card + (e - 1) := by
  set T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
    Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
  have sub : T ⊆ P := filter_subset _ _
  have hbase := generalized_chain_base_count (T := T)
    (fun p hp => ⟨(hP p (sub hp)).1, (hP p (sub hp)).2.1⟩)
    (fun q hq h2 h257 p hp hd => by
      have qP := (supply_local hP bal).1 q hq h2 h257 p (sub hp) hd
      obtain ⟨pm, r, hr, hrF, path⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨qP, r, hr, hrF, path.tail ⟨pm, qP, hd⟩⟩)
    (fun q hq p hp r hr => (supply_local hP bal).2.1 q (sub hq) p (sub hp) r (sub hr))
    (fun q hq h2 h257 p hp => (supply_local hP bal).2.2 q hq h2 h257 p (sub hp))
  have hmarks := mark_count_local hP bal he hseed sub
  omega

/-- Exact window on the starting prime p_0 of a single generalized chain from
A * p_0 = B * (p_0 + 1) + Δ_0 with B < A and 1 <= Δ_0 < A. -/
theorem single_chain_leaf_window {A B p₀ Δ₀ : ℕ}
    (hBA : B < A)
    (hΔeq : A * p₀ = B * (p₀ + 1) + Δ₀)
    (hΔlo : 1 ≤ Δ₀)
    (hΔhi : Δ₀ < A) :
    B < (A - B) * p₀ ∧ (A - B) * p₀ ≤ A + B - 1 ∧
      B / (A - B) < p₀ ∧ p₀ ≤ (A + B - 1) / (A - B) := by
  have hdiff : (A - B) * p₀ = B + Δ₀ := by
    have h1 : (A - B) * p₀ + B * p₀ = A * p₀ := by
      rw [← add_mul, Nat.sub_add_cancel hBA.le]
    have h2 : B * (p₀ + 1) = B * p₀ + B := by ring
    omega
  have hlo : B < (A - B) * p₀ := by omega
  have hup : (A - B) * p₀ ≤ A + B - 1 := by omega
  have hlo_div : B / (A - B) < p₀ := by
    by_contra! hle
    have hdm := Nat.div_add_mod B (A - B)
    have h1 : (A - B) * p₀ ≤ (A - B) * (B / (A - B)) := Nat.mul_le_mul_left (A - B) hle
    omega
  have hup_div : p₀ ≤ (A + B - 1) / (A - B) := by
    by_contra! hgt
    have hdm := Nat.div_add_mod (A + B - 1) (A - B)
    have hml := Nat.mod_lt (A + B - 1) (show 0 < A - B by omega)
    have hge : (A - B) * ((A + B - 1) / (A - B) + 1) ≤ (A - B) * p₀ :=
      Nat.mul_le_mul_left (A - B) hgt
    rw [mul_add, mul_one] at hge
    omega
  exact ⟨hlo, hup, hlo_div, hup_div⟩

/- ### Part 3: Main reduction assembly -/

private theorem bound_of_prime_and_divisors {L m : ℕ} (hL : 1 ≤ L) (hm : 0 < m)
    (hpr : ∀ p, p.Prime → p ∣ m → p ≤ L) :
    m ≤ L ^ m.divisors.card := by
  have hsum : (∑ p ∈ m.primeFactors, m.factorization p) ≤ m.divisors.card := by
    rw [Nat.card_divisors hm.ne']
    have haux : ∀ s : Finset ℕ,
        (∑ p ∈ s, m.factorization p) + 1 ≤ ∏ p ∈ s, (m.factorization p + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih =>
        rw [Finset.sum_insert hp, Finset.prod_insert hp]
        nlinarith [Nat.zero_le (m.factorization p * ∑ q ∈ s, m.factorization q)]
    have := haux m.primeFactors
    omega
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm.ne').symm
    _ ≤ ∏ p ∈ m.primeFactors, L ^ m.factorization p :=
      Finset.prod_le_prod' fun p hp =>
        Nat.pow_le_pow_left (hpr p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1) _
    _ = L ^ (∑ p ∈ m.primeFactors, m.factorization p) := Finset.prod_pow_eq_pow_sum ..
    _ ≤ L ^ m.divisors.card := Nat.pow_le_pow_right hL hsum

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3.H2 := by
  intro hWide hDiv hOdd E
  obtain ⟨D, hD⟩ := hDiv E
  obtain ⟨W, hW⟩ := hOdd E
  obtain ⟨L, hL⟩ := hWide E (W + 2 * (E + 2))
  refine ⟨8 * (L + 1) ^ D, ?_⟩
  intro n hn hs ha heven hE
  let a := padicValNat 2 n
  let m := a / 8
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).erase 257
  have ha16 : a % 16 = 8 := ha
  have hsplit : a = 8 * m := by dsimp only [m]; omega
  have hm_odd : Odd m := ⟨a / 16, by dsimp only [m]; omega⟩
  have hm_pos : 0 < m := by obtain ⟨k, hk⟩ := hm_odd; omega
  have hz : Nat.Prime 257 := by norm_num
  have hPeq : P = (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ)) := by
    ext r
    simp only [P, Finset.mem_erase, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  have hP_ord : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257 := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    exact ⟨(Nat.mem_primeFactors.mp h2.2).1, h2.1, h1.1⟩
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP_raw, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) (by norm_num) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  rw [← hPeq] at hP_raw balance
  change (2 ^ a + 1) * (1 + 257 ^ e) * (∏ p ∈ P, (p + 1)) =
    2 ^ (a + 1) * 257 ^ e * (∏ p ∈ P, p) at balance
  obtain ⟨_, root, unique, _⟩ := facts hP_raw (prime_dvd_prime_pow (e := e) hz) balance
  have hnot := exclude_seed_multiple (P := P) ha
    (fun p hp h2 h257 => root p hp h2 (by simpa only [Finset.mem_singleton] using h257))
    (unique 3 Nat.prime_three (by decide) (by decide))
  have hseed : (2 ^ a + 1).factorization 257 = 1 := seed_valuation ha hnot
  have he : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have hprime_le : ∀ l : ℕ, l.Prime → l ∣ m → l ≤ L + 1 := by
    intro l hl hlm
    have hl_odd : Odd l := by
      obtain ⟨u, hu⟩ := hlm
      exact (Nat.odd_mul.mp (hu ▸ hm_odd : Odd (l * u))).1
    have hodd_card := hW n l hn hs ha heven hE hl hlm
    let F := (2 ^ (8 * l) + 1) / 257
    let T := P.filter fun p => ∃ r ∈ P, r ∣ F ∧
      Relation.ReflTransGen (fun x y => x ∈ P ∧ y ∈ P ∧ y ∣ x + 1) r p
    let oddSeven := fun q : ℕ => q % 24 = 7 ∧ ¬ 257 ∣ q + 1 ∧ Odd ((q + 1).factorization 2)
    let G := T.filter fun q => oddSeven q ∧ ∃ p ∈ T, q ∣ p + 1 ∧
      (¬ p ∣ F ∨ ∃ z ∈ T, z ≠ q ∧ oddSeven z ∧ z ∣ p + 1)
    have hwin := window_positions_odd hP_ord balance he hseed hl_odd (U := T) Subset.rfl
    have hinter : (T ∩ G).card ≤ G.card := card_le_card inter_subset_right
    change G.card ≤ W at hodd_card
    change (T.filter fun q => 4 ∣ q + 1).card ≤ (T ∩ G).card + 2 * (e + 2) at hwin
    have hwide_le : (T.filter fun q => 4 ∣ q + 1).card ≤ W + 2 * (E + 2) := by
      have : e ≤ E := hE
      omega
    exact (hL n l hn hs ha heven hE hl hlm hwide_le).trans (Nat.le_succ L)
  have hdiv_le : m.divisors.card ≤ D := hD n hn hs ha heven hE
  have hm_le := bound_of_prime_and_divisors (L := L + 1) (Nat.succ_pos L) hm_pos hprime_le
  have hpow_le : (L + 1) ^ m.divisors.card ≤ (L + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos L) hdiv_le
  change a ≤ 8 * (L + 1) ^ D
  rw [hsplit]
  exact Nat.mul_le_mul_left 8 (hm_le.trans hpow_le)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3
