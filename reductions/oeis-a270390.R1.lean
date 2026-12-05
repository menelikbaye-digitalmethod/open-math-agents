import OMAStatements.S_oeis_a270390
import Mathlib

/-!
A common prime divisor q at exponent n satisfies q ≤ 10^⌊√n⌋. Otherwise all
products 2^i 5^j in a square of side ⌊√n⌋+1 remain distinct modulo q, although
each is an n-th root of unity. At odd prime exponents p we also have 2p ∣ q−1.
The two remaining estimates separate common divisors at the threshold p².
-/

namespace OMA.R_oeis_a270390_R1

open Finset Filter

/-- A positive proportion of the prime indices on arbitrarily late dyadic
intervals avoid the small simultaneous divisors. -/
def H1 : Prop :=
  let primes := fun X : ℕ => (Ioc X (2*X)).filter Nat.Prime
  ∃ a : ℕ, 0 < a ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    (primes X).card < a * ((primes X).filter fun p =>
      ∀ q ∈ Icc 2 (p^2), q.Prime → 2*p ∣ q-1 → ¬ (q ∣ 2^p-1 ∧ q ∣ 5^p-1)).card

/-- The proportion having a simultaneous divisor in the remaining bounded
range tends to zero along dyadic intervals. -/
def H2 : Prop :=
  let primes := fun X : ℕ => (Ioc X (2*X)).filter Nat.Prime
  ∀ a : ℕ, ∀ᶠ X : ℕ in atTop,
    a * ((primes X).filter fun p => ∃ q ∈ Ioc (p^2) (10^p.sqrt),
      q.Prime ∧ 2*p ∣ q-1 ∧ q ∣ 2^p-1 ∧ q ∣ 5^p-1).card ≤ (primes X).card

lemma distinct_products {a b c d : ℕ} (eq : 2^a*5^b = 2^c*5^d) : a = c ∧ b = d := by
  have f (q : ℕ) := congrArg (fun m : ℕ => m.factorization q) eq
  constructor
  · simpa [Nat.factorization_mul, Nat.prime_two.factorization_pow,
      Nat.prime_five.factorization_pow, Finsupp.single_apply] using f 2
  · simpa [Nat.factorization_mul, Nat.prime_two.factorization_pow,
      Nat.prime_five.factorization_pow, Finsupp.single_apply] using f 5

lemma power_mod {b n q : ℕ} (hb : 0 < b) (h : q ∣ b^n-1) :
    (b : ZMod q)^n = 1 := by
  have congr := (Nat.modEq_iff_dvd' (Nat.one_le_pow n b hb)).mpr h
  simpa using (ZMod.natCast_eq_natCast_iff (b^n) 1 q).mpr congr.symm

lemma divisor_bound {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (two : q ∣ 2^n-1) (five : q ∣ 5^n-1) : q ≤ 10^n.sqrt := by
  classical
  by_contra! large
  let : Fact q.Prime := ⟨hq⟩
  let S := Fin (n.sqrt+1) × Fin (n.sqrt+1)
  let val := fun s : S => 2^s.1.val*5^s.2.val
  let B := (Polynomial.nthRoots n (1:ZMod q)).toFinset
  have two' : (2:ZMod q)^n = 1 := by simpa using power_mod (by decide : 0 < 2) two
  have five' : (5:ZMod q)^n = 1 := by simpa using power_mod (by decide : 0 < 5) five
  have below (s : S) : val s < q := by
    apply lt_of_le_of_lt _ large
    change 2^s.1.val*5^s.2.val ≤ (2*5)^n.sqrt
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by have := s.1.isLt; omega))
      (Nat.pow_le_pow_right (by decide) (by have := s.2.isLt; omega))
  have root (s : S) : (val s : ZMod q) ∈ B := by
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_nthRoots hn).mpr
    dsimp [val]
    push_cast
    rw [mul_pow, pow_right_comm (2:ZMod q), pow_right_comm (5:ZMod q), two', five']
    simp
  let f := fun s : S => (⟨_,root s⟩ : ↥B)
  have inj : Function.Injective f := by
    intro s t h
    have eq : (val s : ZMod q) = (val t : ZMod q) := congrArg Subtype.val h
    have modEq := (ZMod.natCast_eq_natCast_iff _ _ q).mp eq
    change val s % q = val t % q at modEq
    rw [Nat.mod_eq_of_lt (below s), Nat.mod_eq_of_lt (below t)] at modEq
    obtain ⟨l,r⟩ := distinct_products modEq
    exact Prod.ext (Fin.ext l) (Fin.ext r)
  have size : (n.sqrt+1)*(n.sqrt+1) ≤ B.card := by
    simpa [S] using Fintype.card_le_of_injective f inj
  have upper : B.card ≤ n := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n _)
  exact (Nat.not_le_of_gt (Nat.lt_succ_sqrt n)) (size.trans upper)

lemma progression {p q : ℕ} (hp : p.Prime) (big : 2 < p) (hq : q.Prime)
    (two : q ∣ 2^p-1) : 2*p ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  have poweq : (2:ZMod q)^p = 1 := by simpa using power_mod (by decide : 0 < 2) two
  have nz : (2:ZMod q) ≠ 0 := by
    intro h
    simp [h, hp.ne_zero] at poweq
  have ne : (2:ZMod q) ≠ 1 := by
    intro h
    have e := sub_eq_zero.mpr h
    norm_num at e
  have pdvd : p ∣ q-1 := (orderOf_eq_prime poweq ne) ▸ ZMod.orderOf_dvd_card_sub_one nz
  have qodd : q ≠ 2 := by rintro rfl; exact nz (ZMod.natCast_self 2)
  have even : 2 ∣ q-1 := by have := hq.eq_two_or_odd; omega
  have cop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  exact cop.mul_dvd_of_dvd_of_dvd even pdvd

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270390.main := by
  classical
  rintro ⟨a,ha,source⟩ tail
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tail a)
  obtain ⟨X,hX,small⟩ := source (max M (max N 2))
  have far : M ≤ X := by omega
  have imbalance := (hM X far).trans_lt small
  have more := Nat.lt_of_mul_lt_mul_left imbalance
  obtain ⟨p,hp,clear⟩ := exists_mem_notMem_of_card_lt_card more
  rcases mem_filter.mp hp with ⟨base,avoid⟩
  rcases mem_filter.mp base with ⟨interval,prime⟩
  have above := (mem_Ioc.mp interval).1
  have big : 2 < p := by omega
  refine ⟨p, ⟨by omega, ?_⟩, by omega⟩
  change Nat.Coprime (2^p-1) (5^p-1)
  by_contra fail
  obtain ⟨q,hq,two,five⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
  have residue := progression prime big hq two
  by_cases low : q ≤ p^2
  · exact avoid q (mem_Icc.mpr ⟨hq.two_le,low⟩) hq residue ⟨two,five⟩
  · apply clear
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨interval,prime⟩, q,
      mem_Ioc.mpr ⟨by omega, divisor_bound (by omega) hq two five⟩, hq,residue,two,five⟩

end OMA.R_oeis_a270390_R1
