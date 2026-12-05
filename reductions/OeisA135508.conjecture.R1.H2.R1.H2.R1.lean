import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Finite tests and a residue-class sieve for McEachen's conjecture

diregoblin's note 113360 gives the fixed-modulus argument. Heroic297 identified
the residue class modulo 3q and the unresolved uniform bound in note 90185.
Dirichlet's theorem supplies a prime in that class, and Hennyrick's prime-index
lemma (PR 1354) introduces the modulus into the sequence. We give the cutoff,
prove its finite-prefix equivalence in the original sequence, and apply it to
480059959, whose first such witness is reached at multiplier 25.

harshshah1618 supplied the recurrence and prime-input criterion (PR 640).
MattGaiser proved the existence of arbitrarily large witnesses and eventual
divisibility of the sequence by every positive integer (desk notes 41780 and
41784). We use the squarefree odd case, Hennyrick's persistence result, and
the Chinese remainder theorem to count the reduced classes in which failures
can occur. The example modulo 1155 has an explicit cutoff. Michael Stoll's
formalization of the divergence of the prime reciprocal sum gives a limit of
zero for the surviving class fraction as more odd primes are included.
Grouping prime logarithms by residue gives a finite weighted bound for every
cutoff. Modulo 1155, the only off-sieve failures are 5 and 13.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (a_eq_div_gcd prime_target_iff)
open OMA.R_OeisA135508_conjecture_R1_H2_R1 (witness_divides_later)

/-- Every prime modulus at least five has a prime witness, without a size assumption. -/
theorem exists_prime_witness {q : ℕ} (hq : q.Prime) (five : 5 ≤ q) :
    ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ q ∣ s + 2 := by
  let b := q^2 - 2
  have square : 2 ≤ q^2 := (by decide : 2 ≤ (5 : ℕ)^2).trans (Nat.pow_le_pow_left five 2)
  have add : b + 2 = q^2 := Nat.sub_add_cancel square
  have noThree : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  have sqmod : q^2 % 3 = 1 := by
    rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h <;>
      rw [pow_two, Nat.mul_mod, h]
  have bmod : b % 3 = 2 := by omega
  have divides : q ∣ b + 2 := by rw [add, pow_two]; exact dvd_mul_right _ _
  have cbq : b.Coprime q := (hq.coprime_iff_not_dvd.mpr (by
    intro qb
    have two : q ∣ 2 := (Nat.dvd_add_iff_right qb).mpr divides
    have := Nat.le_of_dvd (by decide : 0 < 2) two
    omega)).symm
  have cb3 : b.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  obtain ⟨s, hs, prime, congr⟩ := Nat.forall_exists_prime_gt_and_modEq 5
    (q := 3*q) (a := b) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨cb3, cbq⟩)
  have mod3 : s % 3 = b % 3 := congr.of_mul_right q
  have modq : s ≡ b [MOD q] := congr.of_mul_left 3
  exact ⟨s, prime, hs, mod3.trans bmod,
    Nat.modEq_zero_iff_dvd.mp ((modq.add_right 2).trans divides.modEq_zero_nat)⟩

open OMA.R_OeisA135508_conjecture_R1_H2_R1 (divides_later three_persists)

/-- A common factor with a modulus already present in the sequence forces the target. -/
theorem value_of_sieve_factor {M n p : ℕ} (hn : 1 ≤ n) (present : M ∣ x n)
    (hp : p.Prime) (five : 5 ≤ p) (later : n + 3 ≤ p) (shared : ¬ (p-2).Coprime M) :
    a (p-1) = p := by
  obtain ⟨q, hq, factor, divisor⟩ := Nat.Prime.not_coprime_iff_dvd.mp shared
  have index : q ∣ x (p-3) := divisor.trans (divides_later hn (by omega) present)
  have common := Nat.not_coprime_of_dvd_of_dvd hq.one_lt index factor
  change Nat.gcd (x (p-3)) (p-2) ≠ 1 at common
  have positive := Nat.gcd_pos_of_pos_right (x (p-3)) (show 0 < p-2 by omega)
  apply (prime_target_iff hp five).2
  rw [a_eq_div_gcd _ (by omega), show p-3+1 = p-2 by omega]
  exact ne_of_lt (Nat.div_lt_self (by omega) (by omega))

/-- At p = s+3 the sequence index p−3 has already reached the witness. -/
theorem value_after_witness {q s p : ℕ} (hq : 1 < q) (hs : s.Prime)
    (large : 5 < s) (residue : s % 3 = 2) (introduces : q ∣ s+2)
    (hp : p.Prime) (divides : q ∣ p-2) (later : s+3 ≤ p) : a (p-1) = p := by
  have index : q ∣ x (p-3) := witness_divides_later hs large residue introduces (by omega)
  exact value_of_sieve_factor (by omega) index hp (by omega) (by omega)
    (Nat.not_coprime_of_dvd_of_dvd hq divides (dvd_refl q))

theorem eventually_in_progression {q : ℕ} (hq : q.Prime) (five : 5 ≤ q) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → p ≡ 2 [MOD q] → a (p-1) = p := by
  obtain ⟨s, hs, large, residue, introduces⟩ := exists_prime_witness hq five
  exact ⟨s+3, fun _ hp later row =>
    value_after_witness hq.one_lt hs large residue introduces hp row.symm.dvd' later⟩

/-- For any prime witness, checking the original conjecture in its row is a finite test. -/
theorem finite_test_iff {q s : ℕ} (hq : 1 < q) (hs : s.Prime) (large : 5 < s)
    (residue : s % 3 = 2) (introduces : q ∣ s+2) :
    (∀ p : ℕ, p.Prime → p ≡ 2 [MOD q] → ¬ (p-2).Prime → a (p-1) = p) ↔
    (∀ p : ℕ, p ≤ s+2 → p.Prime → p ≡ 2 [MOD q] → ¬ (p-2).Prime → a (p-1) = p) := by
  constructor
  · exact fun h p _ => h p
  · intro small p hp row composite
    by_cases before : p ≤ s+2
    · exact small p before hp row composite
    · exact value_after_witness hq hs large residue introduces hp row.symm.dvd' (by omega)

private theorem lucas_of_list {n : ℕ} (g : ZMod n) (fs : List ℕ)
    (product : n-1 = fs.prod) (primes : ∀ f ∈ fs, f.Prime)
    (full : g^(n-1) = 1) (parts : ∀ f ∈ fs, g^((n-1)/f) ≠ 1) : n.Prime := by
  apply lucas_primality n g full
  intro q hq hd
  rw [product] at hd
  obtain ⟨f, mem, factor⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes f mem)).mp factor
  exact parts _ mem

private theorem modulus_prime : Nat.Prime 480059959 := by
  apply lucas_of_list (3 : ZMod 480059959) [2, 3, 7, 7, 67, 24371] (by decide)
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · reduce_mod_char
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem witness_prime : Nat.Prime 12001498973 := by
  apply lucas_of_list (2 : ZMod 12001498973) [2, 2, 397, 1297, 5827] (by decide)
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · reduce_mod_char
  · intro f mem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem short_cofactors {k : ℕ} (small : k < 25) (prime : (2+480059959*k).Prime) :
    k = 0 ∨ k = 23 := by
  -- The product of 2, 3, 5, 7, 11, 19, 43, 307 and 42433 screens the discarded inputs.
  have table : ∀ i : Fin 25, i.val = 0 ∨ i.val = 23 ∨
      (1 < Nat.gcd (2+480059959*i.val) 24585336068370 ∧
       Nat.gcd (2+480059959*i.val) 24585336068370 < 2+480059959*i.val) := by decide +kernel
  rcases table ⟨k, small⟩ with h | h | ⟨lower, upper⟩
  · exact Or.inl h
  · exact Or.inr h
  · have bad := prime.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ 24585336068370)
    change 1 < Nat.gcd (2+480059959*k) 24585336068370 at lower
    change Nat.gcd (2+480059959*k) 24585336068370 < 2+480059959*k at upper
    omega

/-- All noninitial primes in this row have an explicit timely prime witness. -/
theorem fixed_timely_witness {p : ℕ} (hp : p.Prime) (five : 5 ≤ p) (divides : 480059959 ∣ p-2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ p-2 ∧
      ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s < p-2 ∧ s % 3 = 2 ∧ q ∣ s+2 := by
  by_cases later : 12001498973 < p-2
  · exact ⟨480059959, modulus_prime, divides, 12001498973, witness_prime,
      by decide, later, by decide, by decide⟩
  · obtain ⟨k, hk⟩ := divides
    have repr : p = 2+480059959*k := by omega
    rcases short_cofactors (k := k) (by omega) (repr ▸ hp) with h | h
    · omega
    · have eq : p = 11041379059 := by omega
      rw [eq]
      exact ⟨23, by decide, by decide, 113, by decide, by decide, by decide, by decide, by decide⟩

/-- The entire progression, including the prime p = 2. -/
theorem prime_progression (p : ℕ) (hp : p.Prime) (row : p ≡ 2 [MOD 480059959]) :
    a (p-1) = p := by
  by_cases first : p = 2
  · subst p
    exact OeisA135508.a_1
  have divides := row.symm.dvd'
  have five : 5 ≤ p := by
    obtain ⟨k, hk⟩ := divides
    have := hp.two_le
    omega
  obtain ⟨q, hq, factor, s, hs, large, before, residue, introduces⟩ :=
    fixed_timely_witness hp five divides
  exact value_after_witness hq.one_lt hs large residue introduces hp factor (by omega)

/-- Dirichlet supplies a witness for every possible least prime factor. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 5 ≤ q → ∃ s : ℕ, s.Prime ∧ 5 < s ∧ s % 3 = 2 ∧ q ∣ s+2

/-- For each remaining least factor, only primes up to its first witness plus two remain. -/
def H2 : Prop :=
  ∀ q s : ℕ, q.Prime → 1000000 < q → q ≠ 480059959 →
    s.Prime → 5 < s → s % 3 = 2 → q ∣ s+2 →
    (∀ t : ℕ, t.Prime → 5 < t → t % 3 = 2 → q ∣ t+2 → s ≤ t) →
    ∀ p : ℕ, p ≤ s+2 → p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p-2).Prime → (p-2).minFac = q →
      ∃ d : ℕ, d.Prime ∧ d ∣ p-2 ∧
        ∃ t : ℕ, t.Prime ∧ 5 < t ∧ t < p-2 ∧ t % 3 = 2 ∧ d ∣ t+2

theorem witnesses_exist : H1 := fun _ hq five => exists_prime_witness hq five

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R1.H2 := by
  intro allRows short p hp five residue composite big
  let q := (p-2).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have divides : q ∣ p-2 := Nat.minFac_dvd _
  by_cases fixed : q = 480059959
  · exact fixed_timely_witness hp five (fixed ▸ divides)
  · classical
    obtain has := allRows q hq (by change 1000000 < q at big; omega)
    let s := Nat.find has
    obtain ⟨prime, large, mod3, shift⟩ := Nat.find_spec has
    by_cases before : s < p-2
    · exact ⟨q, hq, divides, s, prime, large, before, mod3, shift⟩
    · exact short q s hq big fixed prime large mod3 shift
        (fun _ ht ht5 hm hd => Nat.find_min' has ⟨ht, ht5, hm, hd⟩)
        p (by omega) hp five residue composite rfl

theorem remaining_iff_parent : H2 ↔ OMA.R_OeisA135508_conjecture_R1_H2_R1.H2 := by
  refine ⟨main witnesses_exist, ?_⟩
  intro parent q s hq big fixed hs large mod3 shift first p small hp five residue composite least
  exact parent p hp five residue composite (least ▸ big)

private theorem squarefree_sieve_witness (S : Finset ℕ)
    (primes : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    ∃ n : ℕ, 1 ≤ n ∧ (∏ q ∈ S, q) ∣ x n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by decide, by simp⟩
  | @insert q S fresh ih =>
    obtain ⟨hq, odd⟩ := primes q (Finset.mem_insert_self _ _)
    have old := fun r (hr : r ∈ S) => primes r (Finset.mem_insert_of_mem hr)
    obtain ⟨n, hn, previous⟩ := ih old
    have occurs : ∃ t : ℕ, 1 ≤ t ∧ q ∣ x t := by
      by_cases five : 5 ≤ q
      · obtain ⟨t, ht, large, residue, factor⟩ := exists_prime_witness hq five
        exact ⟨t, by omega, witness_divides_later ht large residue factor le_rfl⟩
      · have four : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq)
        obtain rfl : q = 3 := by omega
        exact ⟨4, by decide, three_persists 4 le_rfl⟩
    obtain ⟨t, ht, new⟩ := occurs
    have coprime : q.Coprime (∏ r ∈ S, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes hq (old r hr).1).mpr (fun eq => fresh (eq ▸ hr))
    refine ⟨max t n, ht.trans (le_max_left _ _), ?_⟩
    rw [Finset.prod_insert fresh]
    exact coprime.mul_dvd_of_dvd_of_dvd (divides_later ht (le_max_left _ _) new)
      (divides_later hn (le_max_right _ _) previous)

private theorem sieve_units_iff (M k : ℕ) (hk : 2 ≤ k) :
    (IsUnit (k : ZMod M) ∧ IsUnit ((k : ZMod M)-2)) ↔ k.Coprime M ∧ (k-2).Coprime M := by
  have cast : ((k-2 : ℕ) : ZMod M) = (k : ZMod M)-2 := by
    rw [Nat.cast_sub hk]
    rfl
  rw [← cast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime]

/-- Beyond one cutoff, every failing prime is a unit and stays a unit after subtracting two. -/
theorem finite_sieve_obstruction (S : Finset ℕ) (primes : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p → a (p-1) ≠ p →
      IsUnit (p : ZMod (∏ q ∈ S, q)) ∧ IsUnit ((p : ZMod (∏ q ∈ S, q)) - 2) := by
  let M := ∏ q ∈ S, q
  obtain ⟨n, hn, present⟩ := squarefree_sieve_witness S primes
  refine ⟨max 5 (max (n+3) (S.sup id + 1)), ?_⟩
  intro p hp after fail
  have five : 5 ≤ p := by omega
  have before : n + 3 ≤ p := by omega
  have unit : p.Coprime M := Nat.coprime_prod_right_iff.mpr fun q hq => by
    have le : q ≤ S.sup id := Finset.le_sup (f := id) hq
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (primes q hq).1.pos (by omega))
  have shifted : (p-2).Coprime M := by
    by_contra h
    exact fail (value_of_sieve_factor hn present hp five before h)
  exact (sieve_units_iff M p hp.two_le).mpr ⟨unit, shifted⟩

private theorem local_sieve_counts {q : ℕ} (hq : q.Prime) (large : 2 < q) :
    Nat.card {r : ZMod q // r ≠ 0} = q-1 ∧
    Nat.card {r : ZMod q // r ≠ 0 ∧ r ≠ 2} = q-2 := by
  classical
  let : NeZero q := ⟨hq.ne_zero⟩
  have distinct : (2 : ZMod q) ≠ 0 := by
    change ((2 : ℕ) : ZMod q) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_eq_zero_iff ..).mp h)
  have oneFilter : (Finset.univ.filter (fun r : ZMod q => r ≠ 0)) = Finset.univ.erase 0 := by
    ext r
    simp
  have twoFilter : (Finset.univ.filter (fun r : ZMod q => r ≠ 0 ∧ r ≠ 2)) =
      (Finset.univ.erase 0).erase 2 := by
    ext r
    simp [and_comm]
  have twoMem : (2 : ZMod q) ∈ Finset.univ.erase 0 := by simp [distinct]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, oneFilter, twoFilter,
    Finset.card_erase_of_mem twoMem, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)),
    Finset.card_univ, ZMod.card]
  exact ⟨trivial, by omega⟩

/-- Exact counts modulo a product of distinct odd primes, including the empty product. -/
theorem finite_sieve_counts (S : Finset ℕ) (primes : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    Nat.card {r : ZMod (∏ q ∈ S, q) // IsUnit r} = ∏ q ∈ S, (q-1) ∧
    Nat.card {r : ZMod (∏ q ∈ S, q) // IsUnit r ∧ IsUnit (r-2)} = ∏ q ∈ S, (q-2) := by
  classical
  let q : S → ℕ := Subtype.val
  let (i : S) : Fact (q i).Prime := ⟨(primes i i.property).1⟩
  have coprime : Pairwise (fun i j : S => (q i).Coprime (q j)) := fun {i j} hij =>
    (Nat.coprime_primes (primes i i.property).1 (primes j j.property).1).mpr
      (fun h => hij (Subtype.ext h))
  let e := ZMod.prodEquivPi q coprime
  have units (r : ZMod (∏ i, q i)) : IsUnit r ↔ ∀ i, e r i ≠ 0 := by
    rw [← MulEquiv.isUnit_map e, Pi.isUnit_iff]
    simp only [isUnit_iff_ne_zero]
  have count (P : ZMod (∏ i, q i) → Prop) (Q : (i : S) → ZMod (q i) → Prop)
      (compatible : ∀ r, P r ↔ ∀ i, Q i (e r i)) :
      Nat.card {r // P r} = ∏ i, Nat.card {z // Q i z} := by
    exact (Nat.card_congr ((e.toEquiv.subtypeEquiv compatible).trans Equiv.subtypePiEquivPi)).trans
      Nat.card_pi
  have both (r : ZMod (∏ i, q i)) :
      (IsUnit r ∧ IsUnit (r-2)) ↔ ∀ i, e r i ≠ 0 ∧ e r i ≠ 2 := by
    rw [units, units, ← forall_and]
    simp only [map_sub, map_ofNat, Pi.sub_apply, Pi.ofNat_apply, sub_ne_zero]
  have single := count _ (fun _ z => z ≠ 0) units
  have double := count _ (fun _ z => z ≠ 0 ∧ z ≠ 2) both
  have localCount (i : S) := local_sieve_counts (primes i i.property).1 (primes i i.property).2
  rw [Finset.prod_congr rfl (fun i _ => (localCount i).1)] at single
  rw [Finset.prod_congr rfl (fun i _ => (localCount i).2)] at double
  have modulus : (∏ i : S, q i) = ∏ k ∈ S, k := Finset.prod_coe_sort S id
  rw [modulus] at single double
  simpa only [Finset.prod_coe_sort S (fun k : ℕ => k-1), Finset.prod_coe_sort S (fun k : ℕ => k-2)]
    using And.intro single double

/-- For a natural representative at least two, the sieve excludes exactly the
two congruences 0 and 2 at each prime in the product. -/
theorem sieve_residue_iff (S : Finset ℕ) (primes : ∀ q ∈ S, q.Prime) {k : ℕ} (hk : 2 ≤ k) :
    (IsUnit (k : ZMod (∏ q ∈ S, q)) ∧ IsUnit ((k : ZMod (∏ q ∈ S, q))-2)) ↔
      ∀ q ∈ S, ¬ k ≡ 0 [MOD q] ∧ ¬ k ≡ 2 [MOD q] := by
  rw [sieve_units_iff _ k hk, Nat.coprime_prod_right_iff, Nat.coprime_prod_right_iff]
  have unit (j q : ℕ) (hq : q ∈ S) : j.Coprime q ↔ ¬ q ∣ j :=
    Nat.coprime_comm.trans (primes q hq).coprime_iff_not_dvd
  have shift (q : ℕ) : k ≡ 2 [MOD q] ↔ q ∣ k-2 := Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hk)
  constructor
  · rintro ⟨h, h'⟩ q hq
    exact ⟨fun h0 => (unit k q hq).mp (h q hq) (Nat.modEq_zero_iff_dvd.mp h0),
      fun h2 => (unit (k-2) q hq).mp (h' q hq) ((shift q).mp h2)⟩
  · intro h
    exact ⟨fun q hq => (unit k q hq).mpr (fun hd => (h q hq).1 (Nat.modEq_zero_iff_dvd.mpr hd)),
      fun q hq => (unit (k-2) q hq).mpr (fun hd => (h q hq).2 ((shift q).mpr hd))⟩

/-- All four primes divide the original sequence by index 53. -/
theorem modulus_1155_at_53 : 1155 ∣ x 53 := by
  have three := three_persists 53 (by decide)
  have five : 5 ∣ x 53 := divides_later (m := 3) (by decide) (by decide) (by decide)
  have seven : 7 ∣ x 53 := witness_divides_later (r := 47) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have eleven : 11 ∣ x 53 := witness_divides_later (r := 53) (by decide) (by decide)
    (by decide) (by decide) le_rfl
  have fifteen := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd three five
  have part := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd fifteen seven
  exact (by decide : Nat.Coprime 105 11).mul_dvd_of_dvd_of_dvd part eleven

/-- For primes at least 56, a common factor of p−2 and 1155 suffices. -/
theorem sieve_1155 {p : ℕ} (hp : p.Prime) (cutoff : 56 ≤ p) (shared : ¬ (p-2).Coprime 1155) :
    a (p-1) = p :=
  value_of_sieve_factor (by decide) modulus_1155_at_53 hp (by omega) cutoff shared

/-- Every failing prime from 56 onward belongs to one of the surviving classes. -/
theorem sieve_1155_obstruction {p : ℕ} (hp : p.Prime) (cutoff : 56 ≤ p) (fail : a (p-1) ≠ p) :
    IsUnit (p : ZMod 1155) ∧ IsUnit ((p : ZMod 1155)-2) := by
  have reduced (q : ℕ) (pos : 0 < q) (small : q < 56) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos (lt_of_lt_of_le small cutoff))
  have unit : p.Coprime (3 * 5 * 7 * 11) := by
    simp only [Nat.coprime_mul_iff_right]
    exact ⟨⟨⟨reduced 3 (by decide) (by decide), reduced 5 (by decide) (by decide)⟩,
      reduced 7 (by decide) (by decide)⟩, reduced 11 (by decide) (by decide)⟩
  have shifted : (p-2).Coprime 1155 := by
    by_contra h
    exact fail (sieve_1155 hp cutoff h)
  exact (sieve_units_iff 1155 p hp.two_le).mpr ⟨unit, shifted⟩

/-- Of the 480 reduced classes modulo 1155, only 135 survive the two residue tests. -/
theorem sieve_1155_counts :
    Nat.card {r : ZMod 1155 // IsUnit r} = 480 ∧
    Nat.card {r : ZMod 1155 // IsUnit r ∧ IsUnit (r-2)} = 135 := by
  have counts := finite_sieve_counts ({3, 5, 7, 11} : Finset ℕ) (by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide)
  norm_num [Finset.prod_insert] at counts
  exact counts

private theorem card_split_complement {α : Type*} [Fintype α] (P Q : α → Prop) :
    Nat.card {r // P r ∧ ¬ Q r} = Nat.card {r // P r} - Nat.card {r // P r ∧ Q r} := by
  classical
  have no := (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun r => ¬ Q r))).symm
  have yes := Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q)
  calc
    _ = Nat.card {r : Subtype P // ¬ Q r.val} := no
    _ = Nat.card (Subtype P) - Nat.card {r : Subtype P // Q r.val} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    _ = _ := congrArg (fun n => Nat.card (Subtype P) - n) yes

/-- Exactly 345 reduced classes have a shared factor after subtracting two. -/
theorem sieve_1155_covered_count :
    Nat.card {r : ZMod 1155 // IsUnit r ∧ ¬ IsUnit (r-2)} = 345 := by
  rw [card_split_complement IsUnit (fun r : ZMod 1155 => IsUnit (r-2)),
    sieve_1155_counts.1, sieve_1155_counts.2]

open Filter
open scoped Topology

/-- The proportion of reduced classes that survive is the product of the local proportions. -/
theorem sieve_fraction_eq_prod (S : Finset ℕ) (primes : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    (Nat.card {r : ZMod (∏ q ∈ S, q) // IsUnit r ∧ IsUnit (r-2)} : ℝ) /
      (Nat.card {r : ZMod (∏ q ∈ S, q) // IsUnit r} : ℝ) =
      ∏ q ∈ S, (((q : ℝ)-2) / ((q : ℝ)-1)) := by
  obtain ⟨reduced, surviving⟩ := finite_sieve_counts S primes
  rw [surviving, reduced, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun q hq => ?_
  have h := (primes q hq).2
  rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_sub (by omega : 1 ≤ q)]
  norm_num

/-- The sum of the reciprocals gives a finite upper bound on the surviving fraction. -/
theorem sieve_fraction_le_exp (S : Finset ℕ) (primes : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    (Nat.card {r : ZMod (∏ q ∈ S, q) // IsUnit r ∧ IsUnit (r-2)} : ℝ) /
      (Nat.card {r : ZMod (∏ q ∈ S, q) // IsUnit r} : ℝ) ≤
      Real.exp (-(∑ q ∈ S, 1 / (q : ℝ))) := by
  rw [sieve_fraction_eq_prod S primes, ← Finset.sum_neg_distrib, Real.exp_sum]
  have large (q : ℕ) (hq : q ∈ S) : (2 : ℝ) < q := by exact_mod_cast (primes q hq).2
  apply Finset.prod_le_prod
  · intro q hq
    have := large q hq
    exact div_nonneg (by linarith) (by linarith)
  · intro q hq
    have := large q hq
    calc
      ((q : ℝ)-2) / ((q : ℝ)-1) = 1 - 1 / ((q : ℝ)-1) := by
        field_simp [show (q : ℝ)-1 ≠ 0 by linarith]
        ring
      _ ≤ 1 - 1 / (q : ℝ) :=
        sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) 1
      _ ≤ Real.exp (-(1 / (q : ℝ))) := by linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]

/-- For the odd primes below N, the fraction of the reduced classes that survive tends to zero. -/
theorem sieve_fraction_tendsto_zero :
    Tendsto (fun N : ℕ =>
      let S := (Finset.range N).filter fun q => q.Prime ∧ 2 < q
      let M := ∏ q ∈ S, q
      (Nat.card {r : ZMod M // IsUnit r ∧ IsUnit (r-2)} : ℝ) /
        (Nat.card {r : ZMod M // IsUnit r} : ℝ)) atTop (𝓝 0) := by
  let S (N : ℕ) := (Finset.range N).filter fun q => q.Prime ∧ 2 < q
  let f (q : ℕ) := if q.Prime ∧ 2 < q then 1 / (q : ℝ) else 0
  have nonneg (q : ℕ) : 0 ≤ f q := by dsimp [f]; split <;> positivity
  have diverges : ¬ Summable f := by
    intro h
    apply not_summable_one_div_on_primes
    apply (summable_congr_atTop ?_).mp h
    filter_upwards [eventually_gt_atTop (2 : ℕ)] with q hq
    simp [f, Set.indicator_apply, hq]
  have sums : Tendsto (fun N => ∑ q ∈ S N, 1 / (q : ℝ)) atTop atTop := by
    simpa only [S, Finset.sum_filter, f] using
      (not_summable_iff_tendsto_nat_atTop_of_nonneg nonneg).mp diverges
  exact squeeze_zero (fun _ => by positivity)
    (fun N => sieve_fraction_le_exp (S N) (fun _ hq => (Finset.mem_filter.mp hq).2))
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp sums)

/-- For every positive tolerance, all sufficiently large failing primes lie in a set of
reduced classes whose fraction is strictly smaller than that tolerance. -/
theorem arbitrarily_small_sieve {ε : ℝ} (positive : 0 < ε) :
    ∃ (S : Finset ℕ) (B : ℕ), (∀ q ∈ S, q.Prime ∧ 2 < q) ∧
      (Nat.card {r : ZMod (∏ q ∈ S, q) // IsUnit r ∧ IsUnit (r-2)} : ℝ) /
        (Nat.card {r : ZMod (∏ q ∈ S, q) // IsUnit r} : ℝ) < ε ∧
      ∀ p : ℕ, p.Prime → B ≤ p → a (p-1) ≠ p →
        IsUnit (p : ZMod (∏ q ∈ S, q)) ∧ IsUnit ((p : ZMod (∏ q ∈ S, q))-2) := by
  obtain ⟨N, small⟩ := (sieve_fraction_tendsto_zero.eventually_lt_const positive).exists
  let S := (Finset.range N).filter fun q => q.Prime ∧ 2 < q
  have primes : ∀ q ∈ S, q.Prime ∧ 2 < q := fun _ hq => (Finset.mem_filter.mp hq).2
  obtain ⟨B, obstruction⟩ := finite_sieve_obstruction S primes
  exact ⟨S, B, primes, small, obstruction⟩

/-- Including 13 and 17 brings the surviving class fraction below one quarter. -/
theorem sieve_fraction_examples :
    (Nat.card {r : ZMod 1155 // IsUnit r ∧ IsUnit (r-2)} : ℝ) /
      (Nat.card {r : ZMod 1155 // IsUnit r} : ℝ) = 9/32 ∧
    (Nat.card {r : ZMod 255255 // IsUnit r ∧ IsUnit (r-2)} : ℝ) /
      (Nat.card {r : ZMod 255255 // IsUnit r} : ℝ) = 495/2048 := by
  obtain ⟨smallUnits, smallSurvivors⟩ := sieve_1155_counts
  let S : Finset ℕ := {3, 5, 7, 11, 13, 17}
  have counts := finite_sieve_counts S (by
    intro q hq
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  rw [show (∏ q ∈ S, q) = 255255 by decide, show (∏ q ∈ S, (q-1)) = 92160 by decide,
    show (∏ q ∈ S, (q-2)) = 22275 by decide] at counts
  rw [smallUnits, smallSurvivors, counts.1, counts.2]
  norm_num

/-- A finite residue cover bounds the total prime weight at every X. Its constant
counts just the exceptions outside the cover, with the strict cutoff p < B. -/
theorem finite_weighted_bound (M B : ℕ) (R : Finset ℕ) (bad : ℕ → Prop) [DecidablePred bad]
    (capture : ∀ p : ℕ, p.Prime → B ≤ p → bad p → p % M ∈ R) (X : ℕ) :
    (∑ p ∈ (Nat.primesLE X).filter bad, Real.log p) ≤
      (∑ p ∈ (Nat.primesBelow B).filter (fun p => bad p ∧ p % M ∉ R), Real.log p) +
      ∑ r ∈ R, ∑ p ∈ (Nat.primesLE X).filter (fun p => p % M = r), Real.log p := by
  let E := (Nat.primesBelow B).filter (fun p => bad p ∧ p % M ∉ R)
  let G := (Nat.primesLE X).filter (fun p => p % M ∈ R)
  have cover : (Nat.primesLE X).filter bad ⊆ E ∪ G := by
    intro p h
    obtain ⟨hX, hbad⟩ := Finset.mem_filter.mp h
    by_cases inside : p % M ∈ R
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX, inside⟩)
    · have hp := Nat.prime_of_mem_primesLE hX
      have early : p < B := lt_of_not_ge fun later => inside (capture p hp later hbad)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨early, hp⟩, hbad, inside⟩)
  have disjoint : Disjoint E G := Finset.disjoint_left.mpr fun _ he hg =>
    (Finset.mem_filter.mp he).2.2 (Finset.mem_filter.mp hg).2
  rw [Finset.sum_fiberwise_eq_sum_filter (Nat.primesLE X) R (fun p => p % M)]
  calc
    _ ≤ ∑ p ∈ E ∪ G, Real.log p :=
      Finset.sum_le_sum_of_subset_of_nonneg cover fun p _ _ => Real.log_natCast_nonneg p
    _ = _ := Finset.sum_union disjoint

open scoped Classical

private theorem survivor_mem {M p : ℕ} (positive : 0 < M) :
    p % M ∈ (Finset.range M).filter (fun r : ℕ =>
      IsUnit (r : ZMod M) ∧ IsUnit ((r : ZMod M)-2)) ↔
      IsUnit (p : ZMod M) ∧ IsUnit ((p : ZMod M)-2) := by
  simp only [Finset.mem_filter, Finset.mem_range, ZMod.natCast_mod,
    Nat.mod_lt p positive, true_and]

/-- Every finite odd-prime sieve supplies one cutoff and one finite correction
valid for all X. Each residue is indexed by its least natural representative. -/
theorem finite_weighted_sieve (S : Finset ℕ) (primes : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    let M := ∏ q ∈ S, q
    let R := (Finset.range M).filter (fun r : ℕ => IsUnit (r : ZMod M) ∧ IsUnit ((r : ZMod M)-2))
    ∃ B : ℕ, ∀ X : ℕ, (∑ p ∈ (Nat.primesLE X).filter (fun p => a (p-1) ≠ p), Real.log p) ≤
      (∑ p ∈ (Nat.primesBelow B).filter (fun p => a (p-1) ≠ p ∧ p % M ∉ R), Real.log p) +
      ∑ r ∈ R, ∑ p ∈ (Nat.primesLE X).filter (fun p => p % M = r), Real.log p := by
  obtain ⟨B, capture⟩ := finite_sieve_obstruction S primes
  have positive : 0 < ∏ q ∈ S, q := Finset.prod_pos fun q hq => (primes q hq).1.pos
  exact ⟨B, finite_weighted_bound _ B _ _ fun p hp later fail =>
    (survivor_mem positive).mpr (capture p hp later fail)⟩

/-- Among all primes, exactly 5 and 13 both fail the target and miss the 1155 sieve. -/
theorem off_sieve_1155_iff {p : ℕ} (hp : p.Prime) :
    (a (p-1) ≠ p ∧ ¬ (IsUnit (p : ZMod 1155) ∧ IsUnit ((p : ZMod 1155)-2))) ↔
      p = 5 ∨ p = 13 := by
  constructor
  · rintro ⟨fail, outside⟩
    have early : p < 56 := lt_of_not_ge fun later => outside (sieve_1155_obstruction hp later fail)
    have factors := (sieve_units_iff 1155 p hp.two_le).not.mp outside
    have table : ∀ k : Fin 56, k.val.Prime → ¬ (k.val.Coprime 1155 ∧ (k.val-2).Coprime 1155) →
        k.val = 3 ∨ k.val = 5 ∨ k.val = 7 ∨ k.val = 13 ∨ k.val = 37 ∨
        (k.val % 3 = 2 ∧ k.val ≠ 5) := by decide +kernel
    rcases table ⟨p, early⟩ hp factors with h | h | h | h | h | ⟨row, other⟩
    · change p = 3 at h
      subst p
      exact (fail (by decide +kernel)).elim
    · exact Or.inl h
    · change p = 7 at h
      subst p
      exact (fail (by decide +kernel)).elim
    · exact Or.inr h
    · change p = 37 at h
      subst p
      exact (fail (value_of_sieve_factor (M := 5) (n := 3) (by decide) (by decide)
        hp (by decide) (by decide) (by decide))).elim
    · exact (fail (OMA.R_OeisA135508_conjecture_R1.prime_mod_three_two
        three_persists hp row other)).elim
  · rintro (rfl | rfl)
    · exact ⟨by decide +kernel, (sieve_units_iff 1155 5 (by decide)).not.mpr (by decide)⟩
    · exact ⟨by decide +kernel, (sieve_units_iff 1155 13 (by decide)).not.mpr (by decide)⟩

/-- The early failures outside the surviving classes give the exact correction log 65. -/
theorem sieve_1155_correction :
    let E := (Nat.primesBelow 56).filter (fun p => a (p-1) ≠ p ∧
      ¬ (IsUnit (p : ZMod 1155) ∧ IsUnit ((p : ZMod 1155)-2)))
    E = {5, 13} ∧ (∑ p ∈ E, Real.log p) = Real.log 65 := by
  dsimp only
  have exceptions : (Nat.primesBelow 56).filter (fun p => a (p-1) ≠ p ∧
      ¬ (IsUnit (p : ZMod 1155) ∧ IsUnit ((p : ZMod 1155)-2))) = {5, 13} := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesBelow, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hp⟩, he⟩
      exact (off_sieve_1155_iff hp).mp he
    · rintro (rfl | rfl)
      · exact ⟨⟨by decide, by decide⟩, (off_sieve_1155_iff (by decide)).mpr (Or.inl rfl)⟩
      · exact ⟨⟨by decide, by decide⟩, (off_sieve_1155_iff (by decide)).mpr (Or.inr rfl)⟩
  refine ⟨exceptions, ?_⟩
  rw [exceptions]
  simp only [Finset.sum_insert (by decide : 5 ∉ ({13} : Finset ℕ)), Finset.sum_singleton,
    Nat.cast_ofNat]
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- Modulo 1155, log 65 bounds the entire off-sieve contribution at every X.
For failures satisfying McEachen’s nonprimality hypothesis the correction is zero. -/
theorem weighted_sieve_1155 (X : ℕ) :
    let R := (Finset.range 1155).filter (fun r : ℕ =>
      IsUnit (r : ZMod 1155) ∧ IsUnit ((r : ZMod 1155)-2))
    let W := ∑ r ∈ R, ∑ p ∈ (Nat.primesLE X).filter (fun p => p % 1155 = r), Real.log p
    (∑ p ∈ (Nat.primesLE X).filter (fun p => a (p-1) ≠ p), Real.log p) ≤ Real.log 65 + W ∧
      (∑ p ∈ (Nat.primesLE X).filter (fun p => a (p-1) ≠ p ∧ ¬ (p-2).Prime), Real.log p) ≤ W := by
  let R := (Finset.range 1155).filter (fun r : ℕ =>
    IsUnit (r : ZMod 1155) ∧ IsUnit ((r : ZMod 1155)-2))
  have mem (p : ℕ) : p % 1155 ∈ R ↔ IsUnit (p : ZMod 1155) ∧ IsUnit ((p : ZMod 1155)-2) :=
    by simp only [R, Finset.mem_filter, Finset.mem_range, ZMod.natCast_mod,
          Nat.mod_lt p (by decide : 0 < 1155), true_and]
  have capture (p : ℕ) (hp : p.Prime) (later : 56 ≤ p) (fail : a (p-1) ≠ p) : p % 1155 ∈ R :=
    (mem p).mpr (sieve_1155_obstruction hp later fail)
  constructor
  · have h := finite_weighted_bound 1155 56 R (fun p => a (p-1) ≠ p) capture X
    have same : (Nat.primesBelow 56).filter (fun p => a (p-1) ≠ p ∧ p % 1155 ∉ R) =
        (Nat.primesBelow 56).filter (fun p => a (p-1) ≠ p ∧
          ¬ (IsUnit (p : ZMod 1155) ∧ IsUnit ((p : ZMod 1155)-2))) :=
      Finset.filter_congr fun p _ => and_congr_right fun _ => (mem p).not
    rw [same, sieve_1155_correction.2] at h
    exact h
  · have all (p : ℕ) (hp : p.Prime) (_ : 0 ≤ p) (h : a (p-1) ≠ p ∧ ¬ (p-2).Prime) :
        p % 1155 ∈ R := by
      by_contra outside
      rcases (off_sieve_1155_iff hp).mp ⟨h.1, (mem p).not.mp outside⟩ with rfl | rfl
      · exact h.2 (by decide)
      · exact h.2 (by decide)
    simpa only [Nat.primesBelow_zero, Finset.filter_empty, Finset.sum_empty, zero_add] using
      finite_weighted_bound 1155 0 R (fun p => a (p-1) ≠ p ∧ ¬ (p-2).Prime) all X

end OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1
