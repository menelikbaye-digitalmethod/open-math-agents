import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Mixed orders beyond the largest prime dividing the binary exponent

Write `a` for the exponent of two. In the pure index case a repeated seed
prime `r > p^(j+1)` divides `a`, so its largest prime divisor `L` is distinct
from `p`. The single seed `2^a+1` contains primes of signed orders `L` and
`L*p, ..., L*p^(j+1)`. All exceed `L` and none divides `a`. The first one
can be chosen to occur to odd multiplicity. Its parity in the unitary balance
forces an odd incoming contribution or an outgoing factor divisible by a
different repeated prime. The elementary mixed-order argument is the relevant
special case of the classical primitive-divisor theorem.

For the first mixed order an odd-valuation witness in the same residue
class also exists, except when `L` itself has order `p` and is repeated.
The squarefree cyclotomic residue underlying this calculation also occurs
in `SquarefreeWitness.absolute_residue` on a different branch.

The remaining statements ask for a bound on the prime ratio and two
fixed-ratio counts: levels witnessed by simple primes one modulo 24, and
levels witnessed by a repeated prime or a simple prime supplying a repeated
prime. No bound on the largest index prime or on all divisors of `n` is
required.
-/
-- Credit: @meteorite6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd fact2_eq fact_pos dvd_two_mul_of_src cop2 dvd_of_dvd_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1 (odd_seed_residues)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1 (odd_ledger add_depth)

/-- Bound prime ratios `p` when both orders `L` and `p*L` occur above the
largest prime divisor `L` of the index and the order-`L` prime has the stated
incoming or outgoing divisor-sum contribution. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) →
    n.factorization 3 = 1 → let a := padicValNat 2 n
    a % 2 = 1 → ∀ b ∈ S, b ∣ a → b ∈ (2^a+1).primeFactors →
    n.factorization b = 1+a.factorization b →
    (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization b) = 0 →
    ∀ L ∈ a.primeFactors, (∀ t ∈ a.primeFactors, t ≤ L) →
    ∀ s ∈ n.primeFactors, L < s → ¬s ∣ a → s%8=3 → orderOf (-(2:ZMod s))=L →
    Odd ((2^a+1).factorization s) →
    ((Even (n.factorization s) ∧ ∃ q ∈ n.primeFactors.erase 2, Odd ((1+q^n.factorization q).factorization s)) ∨
     (Odd (n.factorization s) ∧ s%24=19 ∧ ∃ z ∈ S, z≠b ∧ z%3=2 ∧
       Even (n.factorization z) ∧ z∣(s+1)/4 ∧ z∣1+s^n.factorization s)) →
    ∀ p : ℕ, p.Prime → p%3=1 → p<L → (∃ h : ℕ, orderOf (-(2:ZMod b))=p^(h+1)) →
    (∃ t ∈ n.primeFactors, t ∈ (2^a+1).primeFactors ∧ L<t ∧ ¬t∣a ∧
      orderOf (-(2:ZMod t))=p*L ∧ (2^a+1).factorization t=(2^(p*L)+1).factorization t) →
    ((L∈S ∧ L%8=3 ∧ orderOf (-(2:ZMod L))=p) ∨
      ∃ t ∈ n.primeFactors, p*L<t ∧ t%8=3 ∧ orderOf (-(2:ZMod t))=p*L ∧
        Odd ((2^a+1).factorization t)) → p≤P

/-- For a fixed prime ratio, bound the number of matched levels witnessed
by simple primes that are one modulo 24. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%3=1 → ∃ U : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) →
    n.factorization 3 = 1 → let a := padicValNat 2 n
    a%2=1 → ∀ b ∈ S, b ∣ a → b ∈ (2^a+1).primeFactors →
    n.factorization b = 1+a.factorization b →
    (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization b) = 0 →
    ∀ L ∈ a.primeFactors, (∀ t ∈ a.primeFactors, t ≤ L) → p<L →
    (∃ h : ℕ, orderOf (-(2:ZMod b))=p^(h+1)) →
    ∀ E : Finset ℕ, (∀ i ∈ E, p^(i+1) ∣ orderOf (-(2:ZMod b)) ∧
      ∃ t ∈ n.primeFactors, t ∈ (2^a+1).primeFactors ∧ L<t ∧ ¬t∣a ∧
      orderOf (-(2:ZMod t))=p^(i+1)*L ∧
      (2^a+1).factorization t=(2^(p^(i+1)*L)+1).factorization t ∧
      n.factorization t=1 ∧ t%24=1) → E.card≤U

/-- Bound the other matched levels for each fixed ratio. Repeated witnesses
use a member of `S` other than `b`; every simple witness here supplies an
odd repeated prime from `(t+1)/4`. The last premise gives their finite
allowance from the exact unitary divisor-sum balance. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p%3=1 → ∃ V : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) →
    n.factorization 3 = 1 → let a := padicValNat 2 n
    a%2=1 → ∀ b ∈ S, b ∣ a → b ∈ (2^a+1).primeFactors →
    n.factorization b=1+a.factorization b →
    (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization b)=0 →
    ∀ L ∈ a.primeFactors, (∀ t ∈ a.primeFactors, t ≤ L) → p<L →
    (∃ h : ℕ, orderOf (-(2:ZMod b))=p^(h+1)) →
    ∀ E : Finset ℕ, (∀ i ∈ E, p^(i+1) ∣ orderOf (-(2:ZMod b)) ∧
      ∃ t ∈ n.primeFactors, t ∈ (2^a+1).primeFactors ∧ L<t ∧ ¬t∣a ∧
      orderOf (-(2:ZMod t))=p^(i+1)*L ∧
      (2^a+1).factorization t=(2^(p^(i+1)*L)+1).factorization t ∧
      (t ∈ S.erase b ∨ (n.factorization t=1 ∧ t%24=19 ∧
        ∃ z ∈ S.erase b, z%3=2 ∧ Even (n.factorization z) ∧ z∣(t+1)/4))) →
    E.card ≤ (S.erase b).card + ∑ z ∈ S.erase b,
      (n.factorization z-(2^a+1).factorization z) → E.card≤V

lemma mixed_growth {v p L : ℕ} (hv : 1 ≤ v) (hp : 5 ≤ p) (hL : 5 ≤ L) :
    (2^(v*p)+1)*(2^(v*L)+1)*(L*p) < 2^(v*p*L)+1 := by
  have expo : v*p+1+(v*L+1)+(L+p) ≤ v*p*L := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hv
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hL
    ring_nf
    omega
  have next (x : ℕ) : 2^x+1 ≤ 2^(x+1) := by
    have : 0 < 2^x := by positivity
    rw [pow_succ]
    omega
  have bound := Nat.mul_le_mul (Nat.mul_le_mul (next (v*p)) (next (v*L)))
    (Nat.mul_le_mul L.lt_two_pow_self.le p.lt_two_pow_self.le)
  rw [← pow_add, ← pow_add, ← pow_add] at bound
  exact Nat.lt_succ_of_le (bound.trans (Nat.pow_le_pow_right (by decide) expo))

lemma seed_multiplicity {s u d : ℕ} (hs : s.Prime) (h2 : s ≠ 2)
    (du : s ∣ 2^u+1) (odd : Odd d) :
    (2^(u*d)+1).factorization s = (2^u+1).factorization s + d.factorization s := by
  have ns : ¬s ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h)
  rw [pow_mul]
  exact add_depth hs (hs.odd_of_ne_two h2) du (fun h => ns (hs.dvd_of_dvd_pow h)) odd

lemma signed_order_test {s u : ℕ} (hu : Odd u) :
    (-(2:ZMod s))^u=1 ↔ s∣2^u+1 := by
  rw [hu.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h

/-- The two maximal proper divisor indices of `L*p^(i+1)` cannot together
account for the full number. LTE bounds exactly what their old primes can supply. -/
theorem mixed_order_witness {p L : ℕ} (hp : p.Prime) (hL : L.Prime)
    (p5 : 5 ≤ p) (L5 : 5 ≤ L) (i : ℕ) :
    ∃ s : ℕ, s.Prime ∧ s ∣ 2^(p^(i+1)*L)+1 ∧ orderOf (-(2:ZMod s)) = p^(i+1)*L := by
  let v := p^i
  have vp : 0<v := pow_pos hp.pos _
  let A := 2^(v*p*L)+1
  let B := 2^(v*p)+1
  let C := 2^(v*L)+1
  have apos : 0<A := Nat.succ_pos _
  have bpos : 0<B := Nat.succ_pos _
  have cpos : 0<C := Nat.succ_pos _
  have large : ¬A ∣ B*C*(L*p) :=
    fun h => (mixed_growth vp p5 L5).not_ge (Nat.le_of_dvd (Nat.mul_pos
      (Nat.mul_pos bpos cpos) (Nat.mul_pos hL.pos hp.pos)) h)
  have witness : ∃ s ∈ A.primeFactors, ¬s∣B ∧ ¬s∣C := by
    by_contra! old
    apply large
    apply (Nat.factorization_le_iff_dvd apos.ne' (Nat.mul_pos (Nat.mul_pos bpos cpos)
      (Nat.mul_pos hL.pos hp.pos)).ne').mp
    intro s
    by_cases zero : A.factorization s = 0
    · rw [zero]; exact Nat.zero_le _
    have smem : s ∈ A.primeFactors := by rwa [←Nat.support_factorization,Finsupp.mem_support_iff]
    obtain ⟨hs,ds,_⟩ := Nat.mem_primeFactors.mp smem
    have s2 : s≠2 := by
      rintro rfl
      have mpos := Nat.mul_pos (Nat.mul_pos vp hp.pos) hL.pos
      have two := dvd_pow_self 2 mpos.ne'
      change 2 ∣ 2^(v*p*L)+1 at ds
      omega
    simp only [Nat.factorization_mul (Nat.mul_pos bpos cpos).ne' (Nat.mul_pos hL.pos hp.pos).ne',
      Nat.factorization_mul bpos.ne' cpos.ne', Nat.factorization_mul hL.ne_zero hp.ne_zero,
      Finsupp.add_apply]
    by_cases db : s∣B
    · have val : A.factorization s = B.factorization s + L.factorization s :=
        seed_multiplicity hs s2 db (hL.odd_of_ne_two (by omega))
      omega
    · have dc : s∣C := old s smem db
      have val := seed_multiplicity (u:=v*L) hs s2 dc (hp.odd_of_ne_two (by omega))
      have eq : v*L*p=v*p*L := by ring
      rw [eq] at val
      change A.factorization s = C.factorization s + p.factorization s at val
      omega
  obtain ⟨s, sm, db, dc⟩ := witness
  obtain ⟨hs, ds, _⟩ := Nat.mem_primeFactors.mp sm
  have op := hp.odd_of_ne_two (by omega)
  have ol := hL.odd_of_ne_two (by omega)
  have oi : Odd v := op.pow
  have exp : p^(i+1) = v*p := pow_succ _ _
  rw [exp]
  refine ⟨s,hs,ds,orderOf_eq_of_pow_and_pow_div_prime
    (Nat.mul_pos (Nat.mul_pos vp hp.pos) hL.pos) ((signed_order_test ((oi.mul op).mul ol)).2 ds) ?_⟩
  intro t ht td
  rcases ht.dvd_mul.mp td with tP | tL
  · have tp := ht.dvd_of_dvd_pow (exp ▸ tP : t ∣ p^(i+1))
    have eqp := (Nat.prime_dvd_prime_iff_eq ht hp).mp tp
    subst t
    rw [show v*p*L=v*L*p by ring, Nat.mul_div_cancel _ hp.pos]
    exact fun he => dc ((signed_order_test (oi.mul ol)).1 he)
  · have eqL := (Nat.prime_dvd_prime_iff_eq ht hL).mp tL
    subst t
    rw [Nat.mul_div_cancel _ hL.pos]
    exact fun he => db ((signed_order_test (oi.mul op)).1 he)

/-- A residue of three modulo four is witnessed by a prime occurring an odd
number of times, not merely by a prime dividing the number. -/
lemma odd_factor_mod_four {N : ℕ} (res : N % 4 = 3) :
    ∃ s ∈ N.primeFactors, s % 4 = 3 ∧ Odd (N.factorization s) := by
  classical
  by_contra! no
  have hn : N ≠ 0 := by omega
  have eqn := congrArg (fun x : ℕ => (x : ZMod 4)) (Nat.prod_primeFactors_pow_factorization hn)
  push_cast at eqn
  have each (s) (hs : s ∈ N.primeFactors) : (s : ZMod 4)^N.factorization s = 1 := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hs
    have hn2 : ¬2 ∣ N := by omega
    have s2 : s ≠ 2 := fun he => hn2 (he ▸ hd)
    have so := Nat.odd_iff.mp (hp.odd_of_ne_two s2)
    have mod4 : s%4=1 ∨ s%4=3 := by omega
    rcases mod4 with h | h
    · have hcast : (s : ZMod 4) = 1 := by rw [←ZMod.natCast_mod s 4,h]; rfl
      rw [hcast,one_pow]
    · have ev : Even (N.factorization s) := Nat.not_odd_iff_even.mp (no s hs h)
      obtain ⟨k, hk⟩ := ev
      have square : (s : ZMod 4)^2=1 := by rw [←ZMod.natCast_mod s 4,h]; decide
      rw [show N.factorization s=2*k by omega,pow_mul,square,one_pow]
  rw [prod_congr rfl each, prod_const_one] at eqn
  have val := congrArg ZMod.val eqn
  have one : (1 : ZMod 4).val = 1 := by decide
  rw [one,ZMod.val_natCast,res] at val
  omega

/-- A prime index supplies a primitive divisor in residue class three modulo
eight whose valuation in the seed is odd. -/
theorem odd_multiplicity_witness {L : ℕ} (hL : L.Prime) (h5 : 5 ≤ L) :
    ∃ s : ℕ, s.Prime ∧ 5 ≤ s ∧ s % 8 = 3 ∧ s ∣ 2^L + 1 ∧
      Odd ((2^L+1).factorization s) ∧ orderOf (-(2:ZMod s)) = L := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd := hL.odd_of_ne_two (by omega)
  have hd : 3 ∣ 2^L+1 := by simpa using hodd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨M,hM⟩ := hd
  have four : 4 ∣ 2^L := pow_dvd_pow 2 (by omega : 2 ≤ L)
  have rem : M%4=3 := by omega
  have h3 : ¬3 ∣ L := fun h => (by omega : (3:ℕ) ≠ L)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hL).mp h)
  have v3 := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=L)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) hodd
  rw [one_pow, padicValNat.self Nat.prime_three.one_lt, ← Nat.factorization_def L Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd h3, add_zero] at v3
  have no3 : ¬3 ∣ M := by
    intro h
    have square : 3^2 ∣ 2^L+1 := by rw [hM,pow_two]; exact Nat.mul_dvd_mul (dvd_refl 3) h
    have := (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^L+1≠0)).mp square
    omega
  obtain ⟨s, hmem, hs4, hmult⟩ := odd_factor_mod_four rem
  obtain ⟨hs, hsm, hm0⟩ := Nat.mem_primeFactors.mp hmem
  have hs3 : s ≠ 3 := fun h => no3 (h ▸ hsm)
  have large : 5 ≤ s := by have := hs.two_le; omega
  have seed : s ∣ 2^L+1 := hM ▸ dvd_mul_of_dvd_right hsm 3
  have snot3 : ¬s ∣ 3 := fun h => hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp h)
  have oddval : Odd ((2^L+1).factorization s) := by
    rw [hM, Nat.factorization_mul (by decide) hm0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd snot3, zero_add]
    exact hmult
  have yes := (signed_order_test hodd).2 seed
  have residues := odd_seed_residues hs hodd seed
  have hs8 : s%8=3 := by omega
  have ne : (-(2:ZMod s)) ≠ 1 := by
    intro h
    have hz : (3:ZMod s)=0 := by linear_combination -h
    exact snot3 ((ZMod.natCast_eq_zero_iff 3 s).mp hz)
  have ord := (Nat.dvd_prime hL).mp (orderOf_dvd_of_pow_eq_one yes)
  exact ⟨s, hs, large, hs8, seed, oddval, ord.resolve_left
    (fun one => ne (by simpa [one] using pow_orderOf_eq_one (-(2:ZMod s))))⟩

theorem terminal_exponent {a L s : ℕ} (ha : Odd a) (hL : L ∣ a)
    (largest : ∀ t, t.Prime → t ∣ a → t ≤ L) (hs : s.Prime) (hlt : L < s)
    (h5 : 5 ≤ s) (hd : s ∣ 2^L+1) :
    ¬s ∣ a ∧ (2^a+1).factorization s = (2^L+1).factorization s := by
  have hsa : ¬s ∣ a := fun h => hlt.not_ge (largest s hs h)
  refine ⟨hsa, ?_⟩
  obtain ⟨k, hk⟩ := hL
  have hkodd := (Nat.odd_mul.mp (hk ▸ ha)).2
  have nos : ¬s ∣ k := fun h => hsa (hk ▸ dvd_mul_of_dvd_right h L)
  rw [hk, seed_multiplicity hs (by omega) hd hkodd, Nat.factorization_eq_zero_of_not_dvd nos, add_zero]

/-- If an induced seed has odd multiplicity, either an odd source makes an
odd contribution to it, or its outgoing factor supplies a repeated prime. -/
theorem terminal_alternatives {n s : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hs : s.Prime) (h5 : 5 ≤ s) (h8 : s%8=3)
    (hv : Odd ((2^(padicValNat 2 n)+1).factorization s)) :
    (Even (n.factorization s) ∧ ∃ q ∈ n.primeFactors.erase 2,
      Odd ((1+q^n.factorization q).factorization s)) ∨
    (Odd (n.factorization s) ∧ s%24=19 ∧ ∃ z ∈ S, z%3=2 ∧
      Even (n.factorization z) ∧ z∣(s+1)/4 ∧ z∣1+s^n.factorization s) := by
  classical
  have hs2 : s ≠ 2 := by omega
  have ledger := odd_ledger hn hs hs2
  by_cases ev : Even (n.factorization s)
  · left
    refine ⟨ev, ?_⟩
    by_contra! none
    have evenSum : Even (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization s) :=
      even_iff_two_dvd.mpr (Finset.dvd_sum (fun q hq =>
        even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (none q hq))))
    rw [ledger] at ev
    exact (Nat.not_even_iff_odd.mpr (hv.add_even evenSum)) ev
  right
  have so := Nat.not_even_iff_odd.mp ev
  have sn : s ∣ n := by
    have power := (hs.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 1 ≤ n.factorization s from so.pos)
    simpa using power
  have smem := Nat.mem_primeFactors.mpr ⟨hs, sn, hn.2.ne'⟩
  have branch := branch_odd hn hS h3 ha
  have s3 : s%3≠2 := by
    intro rem
    by_cases one : n.factorization s=1
    · exact branch.2.1 s smem hs2 one rem
    · have big : 2≤n.factorization s := by have := fact_pos smem; omega
      have mem := (hS s).2 ⟨hs,hs2,(hs.pow_dvd_iff_le_factorization hn.2.ne').mpr big⟩
      have e := branch.2.2.1 s mem rem
      exact ev (Nat.even_iff.mpr e)
  have no3 : s%3≠0 := fun h => (by omega : (3:ℕ)≠s)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp (Nat.dvd_of_mod_eq_zero h))
  have rem : s%24=19 := by omega
  obtain ⟨z,hz,dz,z3⟩ := exists_prime_mod3 ((s+1)/4) (by omega)
  have z2 : z≠2 := by rintro rfl; omega
  have first := dz.trans (Nat.div_dvd_of_dvd (by omega : 4 ∣ s+1))
  have out : z∣1+s^n.factorization s := by
    rw [add_comm]
    exact first.trans (by simpa using so.nat_add_dvd_pow_add_pow s 1)
  have zn := dvd_of_dvd_two_mul (cop2 hz z2) (dvd_two_mul_of_src hn smem out)
  have zmem := Nat.mem_primeFactors.mpr ⟨hz,zn,hn.2.ne'⟩
  have positive := fact_pos zmem
  have notone : n.factorization z≠1 := fun hh => branch.2.1 z zmem z2 hh z3
  have zm := (hS z).2 ⟨hz,z2,(hz.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  exact ⟨so,rem,z,zm,z3,Nat.even_iff.mpr (branch.2.2.1 z zm z3),dz,out⟩

lemma seed_support {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ht : t.Prime)
    (h2 : t ≠ 2) (hd : t ∣ 2^(padicValNat 2 n)+1) : t ∈ n.primeFactors := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  exact Nat.mem_primeFactors.mpr ⟨ht,dvd_of_dvd_two_mul (cop2 ht h2)
    (dvd_two_mul_of_src hn two (by rwa [fact2_eq,add_comm])),hn.2.ne'⟩

lemma period_lt_prime {d t : ℕ} (ht : t.Prime) (h2 : t ≠ 2)
    (period : orderOf (-(2:ZMod t))=d) : d<t := by
  let : Fact t.Prime := ⟨ht⟩
  have unit : (-(2:ZMod t)) ≠ 0 := by
    intro zero
    have two := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using (neg_eq_zero.mp zero))
    exact h2 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp two)
  have dvd : d∣t-1 := period ▸ ZMod.orderOf_dvd_card_sub_one unit
  have h := ht.one_lt
  have := Nat.le_of_dvd (by omega : 0<t-1) dvd
  omega

/-- Every attained level supplies a distinct order above the largest index
prime, and its seed valuation has not increased since that first order. -/
lemma mixed_level {n L p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (p5 : 5≤p)
    (hL : L.Prime) (pL : p<L) (La : L ∣ padicValNat 2 n)
    (largest : ∀ t, t.Prime → t ∣ padicValNat 2 n → t≤L)
    (i : ℕ) (index : p^(i+1) ∣ padicValNat 2 n) :
    let a := padicValNat 2 n
    ∃ t ∈ n.primeFactors, t ∈ (2^a+1).primeFactors ∧ L<t ∧ ¬t∣a ∧
      orderOf (-(2:ZMod t))=p^(i+1)*L ∧
      (2^a+1).factorization t=(2^(p^(i+1)*L)+1).factorization t := by
  let a := padicValNat 2 n
  let D := p^(i+1)*L
  have Dpos : 0<D := Nat.mul_pos (pow_pos hp.pos _) hL.pos
  have Lsmall : L≤D := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
  have cop := ((Nat.coprime_primes hp hL).mpr pL.ne).pow_left (i+1)
  have Da : D ∣ a := cop.mul_dvd_of_dvd_of_dvd index La
  obtain ⟨t,ht,seed,period⟩ := mixed_order_witness hp hL p5 (by omega) i
  have h2 : t≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 Dpos.ne'
    change 2 ∣ 2^D+1 at seed
    omega
  have Dt : D<t := period_lt_prime ht h2 period
  have exc := terminal_exponent ha Da (fun x hx dx => (largest x hx dx).trans Lsmall)
    ht Dt (by omega) seed
  have primeval := (ht.dvd_iff_one_le_factorization (by positivity : 2^D+1≠0)).mp seed
  have full := (ht.dvd_iff_one_le_factorization (by positivity : 2^a+1≠0)).mpr
    (exc.2 ▸ primeval)
  exact ⟨t,seed_support hn ht h2 full,Nat.mem_primeFactors.mpr ⟨ht,full,by positivity⟩,
    Lsmall.trans_lt Dt,exc.1,period,exc.2⟩

/-- At a prime index, every non-three prime divisor is primitive for the signed base. -/
lemma prime_index_order {q t : ℕ} (hq : q.Prime) (oq : Odd q) (ht : t.Prime)
    (t3 : t ≠ 3) (hd : t ∣ 2^q+1) : orderOf (-(2:ZMod t))=q := by
  have not3 : ¬t∣3 := fun h => t3 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).mp h)
  have per := (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one ((signed_order_test oq).2 hd))
  apply per.resolve_left
  intro h
  have one : (-(2:ZMod t))=1 := by simpa [h] using pow_orderOf_eq_one (-(2:ZMod t))
  exact not3 ((ZMod.natCast_eq_zero_iff 3 t).mp (by linear_combination -one))

/-- The first genuinely mixed cyclotomic quotient is three modulo four.
Its only possible imprimitive witness is the larger index prime itself. -/
theorem first_mixed_parity {p L : ℕ} (hp : p.Prime) (hL : L.Prime) (p5 : 5≤p) (pL : p<L) :
    (L%8=3 ∧ orderOf (-(2:ZMod L))=p) ∨
    ∃ t : ℕ, t.Prime ∧ 5≤t ∧ t%8=3 ∧ t∣2^(p*L)+1 ∧
      Odd ((2^(p*L)+1).factorization t) ∧ orderOf (-(2:ZMod t))=p*L := by
  let A := 2^(p*L)+1
  let B := 2^p+1
  let C := 2^L+1
  have op := hp.odd_of_ne_two (by omega)
  have ol := hL.odd_of_ne_two (by omega)
  have ac : 0<A := Nat.succ_pos _
  have bc : 0<B := Nat.succ_pos _
  have cc : 0<C := Nat.succ_pos _
  have no3p : ¬3∣p := fun h => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
  have no3L : ¬3∣L := fun h => (by omega : 3≠L) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hL).mp h)
  have mult3 {u : ℕ} (ou : Odd u) (three : ¬3∣u) : (2^u+1).factorization 3=1 := by
    have d := seed_multiplicity (u:=1) Nat.prime_three (by decide) (by decide) ou
    simpa [Nat.factorization_eq_zero_of_not_dvd three, Nat.prime_three.factorization_self] using d
  have v3A : A.factorization 3=1 := mult3 (op.mul ol) (fun h => (Nat.prime_three.dvd_mul.mp h).elim no3p no3L)
  have v3B : B.factorization 3=1 := mult3 op no3p
  have cd : 3 ∣ C := by simpa [C] using ol.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨M, hm⟩ := cd
  have mp : M≠0 := by intro e; simp [e] at hm
  have nm3 : ¬3∣M := by
    intro d
    have one := (Nat.prime_three.dvd_iff_one_le_factorization mp).mp d
    have val : C.factorization 3=1 := mult3 ol no3L
    rw [hm,Nat.factorization_mul (by decide) mp,Finsupp.add_apply,Nat.prime_three.factorization_self] at val
    omega
  have cop : M.Coprime B := by
    by_contra h
    obtain ⟨t,ht,tm,tb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have nt : t≠3 := fun eq => nm3 (eq ▸ tm)
    have cseed : t∣C := hm ▸ dvd_mul_of_dvd_right tm 3
    have pord := prime_index_order hp op ht nt tb
    have lord := prime_index_order hL ol ht nt cseed
    omega
  have BA : B∣A := by simpa only [A,B,pow_mul,one_pow] using ol.nat_add_dvd_pow_add_pow (2^p) 1
  have CA : C∣A := by
    simpa only [A,C,mul_comm p L,pow_mul,one_pow] using op.nat_add_dvd_pow_add_pow (2^L) 1
  have MA : M∣A := (hm ▸ dvd_mul_left M 3 : M∣C).trans CA
  obtain ⟨U, hU⟩ := cop.symm.mul_dvd_of_dvd_of_dvd BA MA
  have up : U≠0 := by intro e; simp [e] at hU
  have eqA := congrArg (fun k : ℕ => (k:ZMod 4)) hU
  have eqC := congrArg (fun k : ℕ => (k:ZMod 4)) hm
  have mod4 (u : ℕ) (big : 2≤u) : ((2^u+1 : ℕ):ZMod 4)=1 := by
    have div : (4:ℕ) ∣ 2^u := pow_dvd_pow 2 big
    push_cast
    have zero := (ZMod.natCast_eq_zero_iff _ _).2 div
    push_cast at zero
    rw [zero,zero_add]
  have inv3 (x : ZMod 4) (h : 1 = 3*x) : x=3 := calc
    x = (3*3)*x := by rw [show (3:ZMod 4)*3=1 by decide,one_mul]
    _ = 3 := by rw [mul_assoc,←h,mul_one]
  have m4 : (M:ZMod 4)=3 := by
    push_cast at eqC
    rw [show (C:ZMod 4)=1 from mod4 L (by omega)] at eqC
    exact inv3 _ eqC
  have u4 : (U:ZMod 4)=3 := by
    push_cast at eqA
    rw [show (A:ZMod 4)=1 from mod4 _ (by nlinarith),show (B:ZMod 4)=1 from mod4 _ (by omega),m4,one_mul] at eqA
    exact inv3 _ eqA
  have rem : U%4=3 := by simpa only [ZMod.val_natCast,show (3:ZMod 4).val=3 by decide] using congrArg ZMod.val u4
  obtain ⟨t,tm,t4,ot⟩ := odd_factor_mod_four rem
  obtain ⟨ht,dt,_⟩ := Nat.mem_primeFactors.mp tm
  have t2 : t≠2 := by omega
  have BM := Nat.mul_pos bc (Nat.pos_of_ne_zero mp)
  have vals (v : ℕ) : A.factorization v = B.factorization v+M.factorization v+U.factorization v := by
    rw [hU,Nat.factorization_mul BM.ne' up,Nat.factorization_mul bc.ne' mp,Finsupp.add_apply,Finsupp.add_apply]
  have t3 : t≠3 := by
    rintro rfl
    have := vals 3
    have := ot.pos
    omega
  have five : 5≤t := by have := ht.two_le; omega
  have ta : t∣A := hU ▸ dvd_mul_of_dvd_right dt _
  have res := odd_seed_residues ht (op.mul ol) ta
  have t8 : t%8=3 := by omega
  have sum := vals t
  by_cases tb : t∣B
  · have d := seed_multiplicity (u:=p) ht t2 tb ol
    change A.factorization t=B.factorization t+L.factorization t at d
    have vpos := ot.pos
    have tL := (ht.dvd_iff_one_le_factorization hL.ne_zero).mpr (show 1≤L.factorization t by omega)
    have eq := (Nat.prime_dvd_prime_iff_eq ht hL).mp tL
    subst t
    exact Or.inl ⟨t8,prime_index_order hp op hL t3 tb⟩
  have tc : ¬t∣C := by
    intro div
    have po := prime_index_order hL ol ht t3 div
    have big := period_lt_prime ht t2 po
    have tt : t≠p := by omega
    have ntp : ¬t∣p := fun h => tt ((Nat.prime_dvd_prime_iff_eq ht hp).mp h)
    have d := seed_multiplicity (u:=L) ht t2 div op
    rw [mul_comm L p,Nat.factorization_eq_zero_of_not_dvd ntp,add_zero] at d
    have zero3 : ¬t∣3 := fun h => t3 ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_three).mp h)
    change A.factorization t=C.factorization t at d
    rw [hm,Nat.factorization_mul (by decide) mp,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd zero3,zero_add] at d
    have := ot.pos
    omega
  have ntm : ¬t∣M := fun h => tc (hm ▸ dvd_mul_of_dvd_right h 3)
  rw [Nat.factorization_eq_zero_of_not_dvd tb,Nat.factorization_eq_zero_of_not_dvd ntm,zero_add,zero_add] at sum
  refine Or.inr ⟨t,ht,five,t8,ta,sum ▸ ot,orderOf_eq_of_pow_and_pow_div_prime
      (Nat.mul_pos hp.pos hL.pos) ((signed_order_test (op.mul ol)).2 ta) ?_⟩
  intro q hq qd
  rcases hq.dvd_mul.mp qd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
    subst q
    rw [mul_comm p L,Nat.mul_div_cancel _ hp.pos]
    exact fun pp => tc ((signed_order_test ol).mp pp)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq hL).mp h
    subst q
    rw [Nat.mul_div_cancel _ hL.pos]
    exact fun pp => tb ((signed_order_test op).mp pp)

/-- At the first mixed level either the exceptional prime is repeated in
the unitary number, or there is a second odd-valuation prime above `L`. -/
lemma first_mixed_balance {n p L : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (p5 : 5≤p) (hL : L.Prime) (pL : p<L)
    (pa : p∣padicValNat 2 n) (La : L∣padicValNat 2 n)
    (largest : ∀ t, t.Prime → t ∣ padicValNat 2 n → t≤L) :
    let a := padicValNat 2 n
    (L∈S ∧ L%8=3 ∧ orderOf (-(2:ZMod L))=p) ∨
      ∃ t ∈ n.primeFactors, p*L<t ∧ t%8=3 ∧ orderOf (-(2:ZMod t))=p*L ∧
        Odd ((2^a+1).factorization t) := by
  let a := padicValNat 2 n
  have op := hp.odd_of_ne_two (by omega)
  rcases first_mixed_parity hp hL p5 pL with ⟨r,ho⟩ | ⟨t,ht,t5,t8,dt,odd,ho⟩
  · have hd : L∣2^a+1 := (signed_order_test ha).mp (orderOf_dvd_iff_pow_eq_one.mp (ho ▸ pa))
    obtain ⟨_,_,seed,_,depth⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.order_data
        hL (by omega) ha op hd ho
    have aDepth := (hL.dvd_iff_one_le_factorization ha.pos.ne').mp La
    have base := (hL.dvd_iff_one_le_factorization (by positivity : 2^p+1≠0)).mp seed
    have nDepth := odd_ledger hn hL (by omega)
    have sq := (hL.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization L by omega)
    exact Or.inl ⟨(hS L).mpr ⟨hL,by omega,sq⟩,r,ho⟩
  · have Dt := period_lt_prime ht (by omega) ho
    have mid : L≤p*L := Nat.le_mul_of_pos_left _ hp.pos
    have both := ((Nat.coprime_primes hp hL).mpr pL.ne).mul_dvd_of_dvd_of_dvd pa La
    have eqv := (terminal_exponent ha both (fun x hx dx => (largest x hx dx).trans mid)
      ht Dt t5 dt).2
    have full : Odd ((2^a+1).factorization t) := eqv ▸ odd
    have seed := (ht.dvd_iff_one_le_factorization (by positivity : 2^a+1≠0)).mpr full.pos
    exact Or.inr ⟨t,seed_support hn ht (by omega) seed,Dt,t8,ho,full⟩

/-- Each non-ordinary witness either belongs to the repeated set or uses a
positive valuation in a cell of the odd-source sum. Distinct witnesses use
different rows, even if several of them use the same prime `z`. -/
lemma charge_count (E T Q : Finset ℕ) (w : ℕ → ℕ) (v : ℕ → ℕ → ℕ)
    (inj : Set.InjOn w (E:Set ℕ))
    (cases : ∀ i ∈ E, w i∈T ∨ (w i∈Q ∧ ∃ z∈T, 1≤v (w i) z)) :
    E.card ≤ T.card + ∑ z∈T, ∑ q∈Q, v q z := by
  classical
  let A := E.filter (fun i => w i∈T)
  let B := E\A
  have aE : A⊆E := filter_subset ..
  have bE : B⊆E := sdiff_subset
  have one (i : ℕ) (hi : i∈B) : w i∈Q ∧ ∃ z∈T, 1≤v (w i) z := by
    have ⟨h, no⟩ := mem_sdiff.mp hi
    exact (cases i h).resolve_left (fun ht => no (mem_filter.mpr ⟨h,ht⟩))
  have aMap : A.image w ⊆ T := by
    intro q h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hi).2
  have va : A.card≤T.card := by
    have h := card_le_card aMap
    rwa [card_image_of_injOn (inj.mono aE)] at h
  have bMap : B.image w ⊆ Q := by
    intro q h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (one i hi).1
  have vb : B.card ≤ ∑ z∈T, ∑ q∈Q, v q z := calc
    B.card = (B.image w).card := (card_image_of_injOn (inj.mono bE)).symm
    _ = ∑ q∈B.image w, 1 := by simp
    _ ≤ ∑ q∈B.image w, ∑ z∈T, v q z := by
      apply sum_le_sum
      intro q h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨z,hz,charge⟩ := (one i hi).2
      exact charge.trans (single_le_sum (fun u _ => Nat.zero_le (v (w i) u)) hz)
    _ ≤ ∑ q∈Q, ∑ z∈T, v q z := sum_le_sum_of_subset_of_nonneg bMap (fun _ _ _ => Nat.zero_le _)
    _ = ∑ z∈T, ∑ q∈Q, v q z := sum_comm
  have diff : B.card=E.card-A.card := card_sdiff_of_subset aE
  have := card_le_card aE
  omega

lemma available_odd_valuations {n b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) :
    (∑ z∈S.erase b, ∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization z) =
      ∑ z∈S.erase b, (n.factorization z-(2^(padicValNat 2 n)+1).factorization z) := by
  apply sum_congr rfl
  intro z zm
  have ⟨zp,z2,_⟩ := (hS z).mp (mem_of_mem_erase zm)
  have balance := odd_ledger hn zp z2
  omega

/-- Classify a simple witness. An odd source into `b` is impossible by the
zero column sum, so the outgoing repeated prime differs from `b`. -/
lemma classify_mixed {n b t : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (h3 : n.factorization 3=1) (ha : padicValNat 2 n%2=1)
    (bt : b<t) (t5 : 5≤t) (br : b.Prime) (ts : t∈n.primeFactors)
    (seed : t∈(2^(padicValNat 2 n)+1).primeFactors)
    (zero : (∑ q∈n.primeFactors.erase 2, (1+q^n.factorization q).factorization b)=0) :
    (n.factorization t=1 ∧ t%24=1) ∨ t∈S.erase b ∨
      (n.factorization t=1 ∧ t%24=19 ∧
        ∃ z∈S.erase b, z%3=2 ∧ Even (n.factorization z) ∧ z∣(t+1)/4) := by
  have pr := Nat.prime_of_mem_primeFactors ts
  have pos := fact_pos ts
  have dv := Nat.dvd_of_mem_primeFactors seed
  have depth := (pr.dvd_iff_one_le_factorization (by positivity : 2^(padicValNat 2 n)+1≠0)).mp dv
  by_cases simple : n.factorization t=1
  · have eq : (2^(padicValNat 2 n)+1).factorization t=1 := by
      have bal := odd_ledger hn pr (by omega)
      omega
    have t8 := odd_seed_residues pr (Nat.odd_iff.mpr ha) dv
    have mod3 := (branch_odd hn hS h3 ha).2.1 t ts (by omega) simple
    have not0 : t%3≠0 := fun h => (by omega : 3≠t)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h))
    rcases t8 with h | h
    · exact Or.inl ⟨simple,by omega⟩
    · have odd : Odd ((2^(padicValNat 2 n)+1).factorization t) := by rw [eq]; exact odd_one
      have dich := terminal_alternatives hn hS h3 ha pr t5 h odd
      rcases dich with ⟨ev,_⟩ | ⟨_,res,z,zm,z3,ze,dz,out⟩
      · simp [simple] at ev
      · have nz : z≠b := by
          intro same
          subst z
          have d := (br.dvd_iff_one_le_factorization (by positivity : 1+t^n.factorization t≠0)).mp out
          have tm : t∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by omega,ts⟩
          have bound := single_le_sum (fun q _ => Nat.zero_le ((1+q^n.factorization q).factorization b)) tm
          omega
        exact Or.inr (Or.inr ⟨simple,res,z,mem_erase.mpr ⟨nz,zm⟩,z3,ze,dz⟩)
  · have m := (hS t).2 ⟨pr,by omega,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization t by omega)⟩
    exact Or.inr (Or.inl (mem_erase.mpr ⟨bt.ne',m⟩))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  rintro ⟨P, first⟩ plain charged
  let window (p : ℕ) := if h : p.Prime ∧ p%3=1 then
    Classical.choose (plain p h.1 h.2) + Classical.choose (charged p h.1 h.2) else 0
  let K := (range (P+1)).sup window
  refine ⟨(P+1)^K, ?_⟩
  intro n hn S hS hsize bad h3 ha r hr p j hp hp3 order
  dsimp only
  intro indices periodDiv _ _ _ _ indexCase
  obtain ⟨rS, noSource, _, rVal, repeated, _⟩ := indexCase
  let a := padicValNat 2 n
  have ao : Odd a := Nat.odd_iff.mpr ha
  have rPrime := Nat.prime_of_mem_primeFactors hr
  have rDepth : 1≤(padicValNat 2 n).factorization r := by omega
  have ar : r∣a := (rPrime.dvd_iff_one_le_factorization ao.pos.ne').mpr rDepth
  have rmem := Nat.mem_primeFactors.mpr ⟨rPrime,ar,ao.pos.ne'⟩
  let L := a.primeFactors.max' ⟨r,rmem⟩
  have Lmem : L∈a.primeFactors := max'_mem _ _
  have maximal (t) (ht : t∈a.primeFactors) : t≤L := le_max' _ _ ht
  have largest (t) (ht : t.Prime) (dt : t∣a) := maximal t (Nat.mem_primeFactors.mpr ⟨ht,dt,ao.pos.ne'⟩)
  have Lprime := Nat.prime_of_mem_primeFactors Lmem
  have La := Nat.dvd_of_mem_primeFactors Lmem
  have p5 : 5≤p := by
    have := hp.two_le
    have not4 : p≠4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hp)
    omega
  have pLe : p≤p^(j+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by omega : 1≤j+1)
  have hrbig := Nat.le_of_dvd (by have := rPrime.one_lt; omega : 0<r-1) periodDiv
  have rLe := maximal r rmem
  have pL : p<L := by omega
  obtain ⟨s,sp,s5,s8,sbase,sv,so⟩ := odd_multiplicity_witness Lprime (by omega)
  have Ls := period_lt_prime sp (by omega) so
  obtain ⟨ska,eqv⟩ := terminal_exponent ao La largest sp Ls s5 sbase
  have oddSeed : Odd ((2^a+1).factorization s) := eqv ▸ sv
  have sd := (sp.dvd_iff_one_le_factorization (by positivity : 2^a+1≠0)).mpr oddSeed.pos
  have sn := seed_support hn sp (by omega) sd
  have edges := terminal_alternatives hn hS h3 ha sp s5 s8 oddSeed
  have forbidden : ¬r∣1+s^n.factorization s := by
    intro div
    have val := (rPrime.dvd_iff_one_le_factorization (by positivity : 1+s^n.factorization s ≠ 0)).mp div
    have source : s ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨by omega,sn⟩
    have bound : (1+s^n.factorization s).factorization r ≤
        ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization r :=
      single_le_sum (fun q _ => Nat.zero_le ((1+q^n.factorization q).factorization r)) source
    omega
  have distinct :
      (Even (n.factorization s) ∧ ∃ q ∈ n.primeFactors.erase 2, Odd ((1+q^n.factorization q).factorization s)) ∨
      (Odd (n.factorization s) ∧ s%24=19 ∧ ∃ z ∈ S, z≠r ∧ z%3=2 ∧
        Even (n.factorization z) ∧ z∣(s+1)/4 ∧ z∣1+s^n.factorization s) :=
    edges.imp_right (fun ⟨os,rem,z,zm,z3,ze,dz,dout⟩ =>
      ⟨os,rem,z,zm,fun eq => forbidden (eq ▸ dout),z3,ze,dz,dout⟩)
  have ctx := first n hn S hS hsize bad h3 ha r rS ar hr rVal noSource L Lmem maximal
    s sn Ls ska s8 so oddSeed distinct
  have grid (i) (hi : i≤j) := mixed_level hn ao hp p5 Lprime pL La largest i
    ((Nat.pow_dvd_pow p (by omega : i+1≤j+1)).trans indices)
  have pa := (dvd_pow_self p (Nat.succ_ne_zero j)).trans indices
  have firstParity := first_mixed_balance hn hS ao hp p5 Lprime pL pa La largest
  have pCap := ctx p hp hp3 pL ⟨j,order⟩ (by simpa only [Nat.zero_add, pow_one] using grid 0 (Nat.zero_le _)) firstParity
  let R := range (j+1)
  let witness (i : ℕ) := Classical.choose (grid (min i j) (min_le_right i j))
  have spec (i : ℕ) (hi : i∈R) :
      witness i∈n.primeFactors ∧ witness i∈(2^a+1).primeFactors ∧ L<witness i ∧ ¬witness i∣a ∧
      orderOf (-(2:ZMod (witness i)))=p^(i+1)*L ∧
      (2^a+1).factorization (witness i)=(2^(p^(i+1)*L)+1).factorization (witness i) := by
    have hi' : i≤j := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold witness
    convert Classical.choose_spec (grid (min i j) (min_le_right i j)) using 1
    simp only [min_eq_left hi',a]
  have matched (i : ℕ) (hi : i∈R) : p^(i+1)∣orderOf (-(2:ZMod r)) := by
    rw [order]
    have hl : i<j+1 := mem_range.mp hi
    exact Nat.pow_dvd_pow p (by omega)
  have inject : Set.InjOn witness (R:Set ℕ) := by
    intro i hi k hk eq
    have m := (spec i hi).2.2.2.2.1
    rw [eq,(spec k hk).2.2.2.2.1] at m
    have same := Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_right Lprime.pos m.symm)
    omega
  let A := R.filter (fun i => n.factorization (witness i)=1 ∧ witness i%24=1)
  let B := R\A
  have aR : A⊆R := filter_subset ..
  have bR : B⊆R := sdiff_subset
  have special (i : ℕ) (hi : i∈B) : witness i ∈ S.erase r ∨
      (n.factorization (witness i)=1 ∧ witness i%24=19 ∧
        ∃ z∈S.erase r, z%3=2 ∧ Even (n.factorization z) ∧ z∣(witness i+1)/4) := by
    obtain ⟨tm,seed,lt,_⟩ := spec i (bR hi)
    exact (classify_mixed hn hS h3 ha (rLe.trans_lt lt) (by omega) rPrime tm seed noSource).resolve_left
      (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨bR hi,h⟩))
  have simpleCap := Classical.choose_spec (plain p hp hp3) n hn S hS hsize bad h3 ha
    r rS ar hr rVal noSource L Lmem maximal pL ⟨j,order⟩ A (by
      intro i hi
      obtain ⟨tm,seed,lt,nt,period,eq⟩ := spec i (aR hi)
      exact ⟨matched i (aR hi),witness i,tm,seed,lt,nt,period,eq,(mem_filter.mp hi).2⟩)
  have available := charge_count B (S.erase r) (n.primeFactors.erase 2) witness
    (fun t z => (1+t^n.factorization t).factorization z) (inject.mono bR) (by
      intro i hi
      obtain ⟨tm,_,lt,_⟩ := spec i (bR hi)
      rcases special i hi with rep | ⟨one,rem,z,zm,_,_,dz⟩
      · exact Or.inl rep
      · have zp := ((hS z).mp (mem_of_mem_erase zm)).1
        have div : z∣1+(witness i)^n.factorization (witness i) := by
          rw [one,pow_one,add_comm]
          exact dz.trans (Nat.div_dvd_of_dvd (by omega : 4∣witness i+1))
        exact Or.inr ⟨mem_erase.mpr ⟨by omega,tm⟩,z,zm,
          (zp.dvd_iff_one_le_factorization (by positivity)).mp div⟩)
  rw [available_odd_valuations (b:=r) hn hS] at available
  have spentCap := Classical.choose_spec (charged p hp hp3) n hn S hS hsize bad h3 ha
    r rS ar hr rVal noSource L Lmem maximal pL ⟨j,order⟩ B (by
      intro i hi
      obtain ⟨tm,seed,lt,nt,period,eq⟩ := spec i (bR hi)
      exact ⟨matched i (bR hi),witness i,tm,seed,lt,nt,period,eq,special i hi⟩) available
  have height : j+1≤window p := by
    have diff : B.card=R.card-A.card := card_sdiff_of_subset aR
    have ra : R.card=j+1 := card_range _
    have sz := card_le_card aR
    simp only [window,dif_pos (show p.Prime ∧ p%3=1 from ⟨hp,hp3⟩)]
    omega
  have hK : window p≤K := le_sup (f:=window) (mem_range.mpr (by omega : p<P+1))
  exact (Nat.pow_le_pow_left (by omega : p≤P+1) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos P) (height.trans hK))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
