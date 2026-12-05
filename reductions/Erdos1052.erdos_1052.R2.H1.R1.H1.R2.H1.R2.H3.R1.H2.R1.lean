import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R1
import Mathlib

/-! Fermat collision decomposition, lifted-prime accounting and smaller odd suppliers.
The primitive-layer construction is from @kumagi in the adjacent ranked-layer reduction.
The sum and product formula is inherited from the root R2 reduction. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1.PrimitiveLayers

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

theorem odd_pow_add_one_int (z : ℤ) (k : ℕ) :
    (z + 1) ^ 2 ∣ z ^ (2 * k + 1) + 1 - (2 * (k : ℤ) + 1) * (z + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨z ^ 2 * c + ((2 * (k : ℤ) + 1) * (z - 1) - 1), ?_⟩
    push_cast
    linear_combination z ^ 2 * hc

theorem exists_quot_mod {z e : ℕ} (he : Odd e) :
    ∃ Q : ℕ, 1 + z ^ e = (z + 1) * Q ∧ Q % (z + 1) = e % (z + 1) := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨Q, hQ⟩ := Odd.nat_add_dvd_pow_add_pow z 1 (n := 2 * k + 1) ⟨k, rfl⟩
  rw [one_pow] at hQ
  refine ⟨Q, by linarith, ?_⟩
  obtain ⟨c, hc⟩ := odd_pow_add_one_int (z : ℤ) k
  have hQ' : ((z : ℤ)) ^ (2 * k + 1) + 1 = ((z : ℤ) + 1) * Q := by exact_mod_cast hQ
  have hz1 : ((z : ℤ) + 1) ≠ 0 := by positivity
  have h2 : (Q : ℤ) - (2 * (k : ℤ) + 1) = ((z : ℤ) + 1) * c := by
    apply mul_left_cancel₀ hz1
    linear_combination hc - hQ'
  have h3 : (Q : ℤ) ≡ ((2 * k + 1 : ℕ) : ℤ) [ZMOD ((z + 1 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-c, by push_cast; linarith⟩
  exact Int.natCast_modEq_iff.mp h3

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

private theorem layer_stride {r p k t : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (po : Odd p)
    (h : orderOf (-((2 : ZMod r) ^ (2^k))) = p^(t+1)) :
    2^(k+1) * p^(t+1) ∣ r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  let _ : Fact (2 < r) := ⟨lt_of_le_of_ne rp.two_le (Ne.symm r2)⟩
  have nonzero : (2 : ZMod r) ≠ 0 := by
    intro h₂
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact h₂)))
  have oddpow : Odd (p^(t+1)) := po.pow
  have power := pow_orderOf_eq_one (-((2 : ZMod r)^(2^k)))
  rw [h, oddpow.neg_pow] at power
  have no : ((2 : ZMod r)^(p^(t+1)))^(2^k) = -1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact neg_eq_iff_eq_neg.mp power
  have full : ((2 : ZMod r)^(p^(t+1)))^(2^(k+1)) = 1 := by
    rw [show (2:ℕ)^(k+1) = 2^k*2 by rfl, pow_mul, no, neg_one_sq]
  have ord₂ : orderOf ((2 : ZMod r)^(p^(t+1))) = 2^(k+1) :=
    orderOf_eq_prime_pow (by rw [no]; exact ZMod.neg_one_ne_one) full
  have div₂ : 2^(k+1) ∣ r-1 := ord₂ ▸ ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ nonzero)
  have divp : p^(t+1) ∣ r-1 := h ▸ ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr (pow_ne_zero _ nonzero))
  have co : Nat.Coprime 2 p := Nat.coprime_two_left.mpr po
  exact ((co.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd div₂ divp

set_option maxHeartbeats 550000 in
/-- Above the Fermat seed, each prime-power layer for a Fermat divisor has
an additional prime of exact order. If the Fermat divisor is 2 modulo 3,
one can require the additional prime to have the same residue. -/
theorem primitive_above_fermat {k p t : ℕ} (hk : 0 < k) (pp : p.Prime)
    (fermat : p ∣ Nat.fermatNumber k) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ p ∧ r ∣ 2 ^ (2 ^ k * p ^ (t + 1)) + 1 ∧
      orderOf (-((2 : ZMod r) ^ (2 ^ k))) = p ^ (t + 1) ∧ 2^(k+1) * p^(t+1) ∣ r-1 ∧ (p % 3 = 2 → r % 3 = 2) := by
  have pp2 : p ≠ 2 := by
    rintro rfl
    have even : 2 ∣ (2 : ℕ) ^ ((2 : ℕ) ^ k) := dvd_pow_self 2 (by positivity)
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_right even).mp fermat)
  have po := pp.odd_of_ne_two pp2
  let x : ℕ := 2 ^ (2 ^ k * p ^ t)
  have hpPow : 0 < p ^ t := pow_pos pp.pos _
  have h₂ : 2 ≤ (2 : ℕ) ^ k := Nat.le_pow hk
  have x4 : 4 ≤ x := by
    change (2:ℕ)^2 ≤ 2 ^ (2 ^ k * p ^ t)
    apply Nat.pow_le_pow_right (by decide)
    exact h₂.trans (Nat.le_mul_of_pos_right _ hpPow)
  have pDvd : p ∣ x+1 := by
    have base := ((po.pow (n := t))).nat_add_dvd_pow_add_pow (2 ^ (2 ^ k)) 1
    exact fermat.trans (by simpa only [Nat.fermatNumber, ← pow_mul, one_pow, x] using base)
  have pNot : ¬ p ∣ x := fun h => pp.not_dvd_one ((Nat.dvd_add_right h).mp pDvd)
  obtain ⟨Q, he, hcon⟩ := exists_quot_mod (z := x) po
  have hp3 : 3 ≤ p := by have := pp.two_le; omega
  have powP : p ≤ 2 ^ (p-1) := by have h : p-1 < 2^(p-1) := Nat.lt_two_pow_self; omega
  have pow₂ : 2 ≤ 2 ^ (p-1) := Nat.le_pow (by omega)
  have twoP : 2 * p ≤ x ^ (p-1) := calc
    2 * p ≤ (2 ^ (p-1)) * (2 ^ (p-1)) := Nat.mul_le_mul pow₂ powP
    _ = 4 ^ (p-1) := by rw [← mul_pow]; rfl
    _ ≤ x ^ (p-1) := Nat.pow_le_pow_left x4 _
  have xpower : x ^ p = x ^ (p-1) * x := by rw [← pow_succ, show p-1+1=p by omega]
  have qgt : p < Q := by
    by_contra! h
    have a := Nat.mul_le_mul_left (x + 1) h
    have b := Nat.mul_le_mul_right x twoP
    rw [← he, xpower] at a
    nlinarith
  let _ : Fact p.Prime := ⟨pp⟩
  have L := padicValNat.pow_add_pow (p := p) (x := x) (y := 1) po pDvd pNot po
  simp only [one_pow] at L
  rw [add_comm (x^p) 1, he, padicValNat.mul (by positivity) (by omega : Q ≠ 0)] at L
  have vQ : padicValNat p Q = 1 := by rw [padicValNat.self pp.one_lt] at L; omega
  have pdQ : p ∣ Q := by
    simpa only [pow_one] using (padicValNat_dvd_iff_le (p := p) (n := 1) (by omega : Q ≠ 0)).mpr (by omega)
  obtain ⟨m, hm⟩ := pdQ
  have m1 : m ≠ 1 := by intro h; simp [h] at hm; omega
  have residue : p % 3 = 2 → m % 3 = 2 := by
    intro pm
    have e2 : Even (2 ^ k * p ^ t) := (even_two.pow_of_ne_zero hk.ne').mul_right _
    obtain ⟨j,hj⟩ := e2
    have xm : x ≡ 1 [MOD 3] := by
      dsimp only [x]
      rw [hj, pow_add, ← pow_two, ← pow_mul, Nat.mul_comm j 2, pow_mul]
      simpa using (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow j
    have xp : x ^ p ≡ 1 [MOD 3] := by simpa using xm.pow p
    have hm₁ : ((x+1)*Q) % 3 = 2 := by
      rw [← he, Nat.add_mod, show x^p%3=1 from xp]
    have xm₁ : (x+1)%3=2 := by
      rw [Nat.add_mod, show x%3=1 from xm]
    rw [hm, Nat.mul_mod, xm₁, Nat.mul_mod p m, pm] at hm₁
    omega
  have witness : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ (p % 3 = 2 → r % 3 = 2) := by
    by_cases h : p % 3 = 2
    · obtain ⟨r,rp,rd,rm⟩ := exists_prime_mod3 m (residue h)
      exact ⟨r,rp,rd,fun _ => rm⟩
    · obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd m1
      exact ⟨r,rp,rd,fun hi => (h hi).elim⟩
  obtain ⟨r,rp,rd,rm⟩ := witness
  have rP : r ≠ p := by
    intro h
    have p2 : p ^ 2 ∣ Q := hm ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left p (h ▸ rd))
    have := (padicValNat_dvd_iff_le (p := p) (n := 2) (by omega : Q ≠ 0)).mp p2
    omega
  have rQ : r ∣ Q := hm ▸ dvd_mul_of_dvd_right rd p
  have rLarge : r ∣ 2 ^ (2 ^ k * p ^ (t+1)) + 1 := by
    rw [pow_succ, ← mul_assoc, pow_mul, add_comm, he]
    exact dvd_mul_of_dvd_right rQ _
  have rSmall : ¬ r ∣ x+1 := by
    intro div
    have modr : Q ≡ p [MOD r] := Nat.ModEq.of_dvd div hcon
    exact rP ((Nat.prime_dvd_prime_iff_eq rp pp).mp ((modr.dvd_iff dvd_rfl).mp rQ))
  have r2 : r ≠ 2 := by
    intro h
    have e : 2 ∣ (2 : ℕ) ^ (2 ^ k * p ^ (t+1)) := dvd_pow_self 2 (by positivity)
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) ((Nat.dvd_add_right e).mp (h ▸ rLarge))
  refine ⟨r,rp,r2,rP,rLarge,?_⟩
  have ord : orderOf (-((2 : ZMod r) ^ (2 ^ k))) = p ^ (t + 1) := by
    apply orderOf_eq_prime_pow
    · rw [(po.pow : Odd (p^t)).neg_pow, ← pow_mul]
      intro h
      apply rSmall
      apply (ZMod.natCast_eq_zero_iff _ r).mp
      change ((2 ^ (2 ^ k * p ^ t) + 1 : ℕ) : ZMod r) = 0
      push_cast
      linear_combination -h
    · rw [(po.pow : Odd (p^(t+1))).neg_pow, ← pow_mul]
      have h := (ZMod.natCast_eq_zero_iff _ r).mpr rLarge
      push_cast at h
      linear_combination -h
  exact ⟨ord, layer_stride rp r2 po ord, rm⟩

private theorem shift_prime_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p ∈ n.primeFactors) (qp : q.Prime) (q2 : q ≠ 2)
    (d : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have div := d.trans (Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) pm)
  rw [hsum] at div
  exact (qp.dvd_mul.mp div).resolve_left (fun hd => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp hd))

/-- Every attained Fermat-factor power level yields a distinct odd divisor of n. -/
theorem ranked_fermat_layers {n k u p j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 0 < k) (hu : Odd u) (ha : n.factorization 2 = 2^k*u)
    (pp : p.Prime) (fermat : p ∣ Nat.fermatNumber k) (div : p^j ∣ u) :
    ∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2) ∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i)) := by
  have twoMember : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, ha]
    exact mul_ne_zero (by positivity) hu.pos.ne'
  have each (i : Fin j) : ∃ r : ℕ,
      r ∈ (2^(n.factorization 2)+1).primeFactors ∧ r ∈ n.primeFactors ∧ r ≠ 2 ∧ r ≠ p ∧
      orderOf (-((2 : ZMod r)^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ r-1 ∧ (p % 3 = 2 → r % 3 = 2) ∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization r) := by
    obtain ⟨r,rp,r2,rpne,root,ord,stride,mod3⟩ := primitive_above_fermat (t := i.val) hk pp fermat
    obtain ⟨m, hm⟩ := (pow_dvd_pow p (Nat.succ_le_of_lt i.isLt)).trans div
    have mo := (Nat.odd_mul.mp (hm ▸ hu)).2
    have seed : (2 ^ (2 ^ k * p ^ (i.val+1)) + 1) ∣ 2 ^ n.factorization 2 + 1 := by
      have d := mo.nat_add_dvd_pow_add_pow (2^(2^k*p^(i.val+1))) 1
      rw [one_pow, ← pow_mul] at d
      rw [ha, hm, ← mul_assoc]
      exact d
    have rm := root.trans seed
    have rn := shift_prime_dvd hn twoMember rp r2 (by simpa [add_comm] using rm)
    have rmem := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
    refine ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rm,by positivity⟩,rmem,r2,rpne,ord,stride,mod3,?_⟩
    intro p3 absent
    have pos := rp.factorization_pos_of_dvd hn.2.ne' rn
    by_contra! no
    have simple : n.factorization r = 1 := by omega
    have q3 : 3 ∣ 1+r^n.factorization r := by
      rw [simple, pow_one]
      have := mod3 p3
      omega
    exact absent (shift_prime_dvd hn rmem Nat.prime_three (by decide) q3)
  classical
  choose f hf using each
  refine ⟨f, ?_, hf⟩
  intro i l same
  apply Fin.ext
  have equal : p^(i.val+1) = p^(l.val+1) := by rw [← (hf i).2.2.2.2.1, ← (hf l).2.2.2.2.1, same]
  exact Nat.succ.inj (Nat.pow_right_injective pp.two_le equal)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1.PrimitiveLayers

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1
open Finset
open Finset

theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n := by
  obtain ⟨pos,eq⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rwa [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod pos.ne'] at eq

theorem unit_ledger {n k m q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mo : Odd m)
    (row : n.factorization 2=2^k*m) (qp : q.Prime) (seed : q∣2^(2^k)+1) :
    let O := ∏ p∈n.primeFactors.erase 2, (1+p^n.factorization p)
    n.factorization q = (2^(2^k)+1).factorization q + m.factorization q + O.factorization q := by
  have q2 : q≠2 := by
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by positivity : 2^k≠0))).mp seed)
  have tpos : 2^k*m≠0 := mul_ne_zero (by positivity) mo.pos.ne'
  have has : 2∈n.primeFactors := Finsupp.mem_support_iff.mpr (row ▸ tpos)
  have all := balance hn
  rw [←Finset.mul_prod_erase _ _ has] at all
  let O := ∏ p∈n.primeFactors.erase 2, (1+p^n.factorization p)
  have o0 : O≠0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  change (1+2^n.factorization 2)*O=2*n at all
  have v := congrArg (fun x : ℕ => x.factorization q) all
  simp only [Nat.factorization_mul (by positivity : 1+2^n.factorization 2≠0) o0,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization,Finsupp.single_apply,if_neg (Ne.symm q2),zero_add] at v
  let : Fact q.Prime := ⟨qp⟩
  have nt : ¬q∣2^(2^k) := fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow h))
  have val := padicValNat.pow_add_pow (qp.odd_of_ne_two q2) seed nt mo
  rw [one_pow] at val
  change n.factorization q = _ + _ + O.factorization q
  rw [←v,row,pow_mul,add_comm 1,Nat.factorization_def _ qp,val,
    Nat.factorization_def (2^(2^k)+1) qp,Nat.factorization_def m qp]

theorem component_val (T : Finset ℕ) (prime : ∀ p∈T, p.Prime) (e : ℕ→ℕ) (q : ℕ) :
    (∏ p∈T, p^e p).factorization q = if q∈T then e q else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (prime p hp).ne_zero)]
  calc
    _ = ∑ p∈T, if p=q then e p else 0 := sum_congr rfl (by
      intro p hp
      by_cases eq : p=q
      · subst q; rw [Nat.factorization_pow_self (prime p hp)]; simp
      · simp [Nat.factorization_pow,(prime p hp).factorization,eq])
    _ = _ := by simp

/-- Three disjoint parts of the common divisor: square divisors of the Fermat block,
simple block primes lifted by the odd binary exponent, and the remaining odd suppliers. -/
theorem collision_partition {n k m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mo : Odd m)
    (row : n.factorization 2=2^k*m) :
    let F := 2^(2^k)+1
    let O := ∏ p∈n.primeFactors.erase 2, (1+p^n.factorization p)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let W := F.primeFactors.filter (fun p => 2≤F.factorization p)
    let J := F.primeFactors.filter (fun p => F.factorization p=1 ∧ p∣m)
    let D := F.primeFactors.filter (fun p => F.factorization p=1 ∧ ¬p∣m ∧ p∣O)
    Nat.gcd (∏ p∈R, p^n.factorization p) F = (∏ p∈W,p^F.factorization p)*(∏ p∈J,p)*(∏ p∈D,p) := by
  intro F O R W J D
  have f0 : F≠0 := by dsimp [F]; positivity
  have o0 : O≠0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have priR (p) (h : p∈R) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have priW (p) (h : p∈W) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have priJ (p) (h : p∈J) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have priD (p) (h : p∈D) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have c0 : (∏ p∈R, p^n.factorization p)≠0 := prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (priR p h).ne_zero
  have w0 : (∏ p∈W, p^F.factorization p)≠0 := prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (priW p h).ne_zero
  have j0 : (∏ p∈J, p)≠0 := prod_ne_zero_iff.mpr fun p h => (priJ p h).ne_zero
  have d0 : (∏ p∈D, p)≠0 := prod_ne_zero_iff.mpr fun p h => (priD p h).ne_zero
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right f0) (mul_ne_zero (mul_ne_zero w0 j0) d0)
  intro q
  have vJ := component_val J priJ (fun _ => 1) q
  have vD := component_val D priD (fun _ => 1) q
  simp only [pow_one] at vJ vD
  rw [Nat.factorization_gcd c0 f0,Finsupp.inf_apply,Nat.factorization_mul (mul_ne_zero w0 j0) d0,
    Finsupp.add_apply,Nat.factorization_mul w0 j0,Finsupp.add_apply,vJ,vD,
    component_val R priR,component_val W priW]
  simp only [W,J,D,R,Finset.mem_filter]
  by_cases hm : q∈F.primeFactors
  · have qp := Nat.prime_of_mem_primeFactors hm
    have qF := Nat.dvd_of_mem_primeFactors hm
    have ledger := unit_ledger hn mo row qp qF
    change n.factorization q=F.factorization q + m.factorization q + O.factorization q at ledger
    have fpos := qp.factorization_pos_of_dvd f0 qF
    have nmem : q∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization q≠0)
    have q2 : q≠2 := by
      intro eq
      subst q
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by positivity : 2^k≠0))).mp qF)
    have jm := qp.dvd_iff_one_le_factorization mo.pos.ne'
    have dm := qp.dvd_iff_one_le_factorization o0
    simp only [hm,nmem,true_and,jm,dm]
    split_ifs <;> omega
  · have fz : F.factorization q=0 := not_ne_iff.mp (fun h => hm (Finsupp.mem_support_iff.mpr h))
    simp [hm,fz]

open Finset

theorem small_order {q p e k : ℕ} (qp : q.Prime) (qF : q=2^(2^k)+1)
    (root : q∣p^e+1) {b : ℕ} (low : ¬2^b∣e) :
    (p : ZMod q)^(2^b)=1 := by
  let : Fact q.Prime := ⟨qp⟩
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr root
  push_cast at z
  have minus : (p : ZMod q)^e = -1 := eq_neg_of_add_eq_zero_left z
  have ep : e ≠ 0 := by rintro rfl; simp at low
  have pn : (p : ZMod q)≠0 := by intro hz; rw [hz,zero_pow ep] at minus; simp at minus
  have ord := ZMod.orderOf_dvd_card_sub_one pn
  rw [show q-1=2^(2^k) by rw [qF,Nat.add_sub_cancel]] at ord
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ord
  have two := orderOf_dvd_of_pow_eq_one (x:=(p:ZMod q)) (n:=e*2) (by rw [pow_mul,minus,neg_one_sq])
  rw [hv] at two
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [hv]
  apply pow_dvd_pow
  by_contra! big
  have up := (pow_dvd_pow 2 (show b+1 ≤ v by omega)).trans two
  rw [pow_succ] at up
  exact low ((Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp up)

/-- A small odd prime in the subgroup generated by two modulo a Fermat prime is
the negative of a power of two, with an even positive exponent. -/
theorem small_donor {q p e k : ℕ} (qp : q.Prime) (qF : q=2^(2^k)+1)
    (hk : 2 ≤ k) (pp : p.Prime) (po : p≠2) (small : p < q) (root : q∣p^e+1)
    (low : ¬2^(k+1)∣e) :
    ∃ i : ℕ, 0 < i ∧ i < 2^k ∧ Even i ∧ q=p+2^i ∧ 3*q+1 ≤ 4*p := by
  let : Fact q.Prime := ⟨qp⟩
  let A := 2^k
  have A4 : 4 ≤ A := Nat.pow_le_pow_right (by decide : 0<2) hk
  have qbig : 17 ≤ q := by
    have h:=Nat.pow_le_pow_right (by decide : 0 < 2) A4
    change 16 ≤ 2^(2^k) at h
    omega
  let : Fact (2 < q) := ⟨by omega⟩
  have m : (2:ZMod q)^A = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have := (ZMod.natCast_eq_zero_iff (2^A+1) q).mpr (show q∣2^A+1 by rw [←qF])
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using this
  have ord : orderOf (2:ZMod q)=2^(k+1) := orderOf_eq_prime_pow
    (by change (2:ZMod q)^A ≠ 1; rw [m]; exact ZMod.neg_one_ne_one)
    (by rw [pow_succ,pow_mul,m,neg_one_sq])
  have primitive := IsPrimitiveRoot.orderOf (2:ZMod q)
  rw [ord] at primitive
  obtain ⟨j,jlt,pow⟩ := primitive.eq_pow_of_pow_eq_one (small_order qp qF root low)
  change j < A*2 at jlt
  have twop (j) (lt : j < A) : 2^j < q := by
    have h := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
    change q=2^A+1 at qF
    omega
  by_cases below : j < A
  · have co : 2^j ≡ p [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by exact_mod_cast pow)
    have val : 2^j=p := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (twop _ below),Nat.mod_eq_of_lt small] using co
    have : p∣(2:ℕ)^j := by rw [val]
    exact (po ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow this))).elim
  · let i := j-A
    have sub : j=A+i := by dsimp [i]; omega
    have il : i < A := by omega
    rw [sub,pow_add,m,neg_one_mul] at pow
    have sum : q∣p+2^i := (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; linear_combination -pow)
    obtain ⟨z,hz⟩ := sum
    have less := twop i il
    have eq : q=p+2^i := by
      have positive : 0 < p+2^i := by positivity
      by_cases one : z=1
      · simpa [one] using hz.symm
      · have nz : z ≠ 0 := by rintro rfl; rw [mul_zero] at hz; omega
        have zp : 2 ≤ z := by omega
        have := Nat.mul_le_mul_left q zp
        omega
    have pOdd := pp.odd_of_ne_two po
    have i0 : 0 < i := by
      by_contra! zi
      have iz : i=0 := by omega
      rw [iz,pow_zero] at eq
      have qo := qp.odd_of_ne_two (by omega)
      have := Nat.odd_iff.mp qo
      have := Nat.odd_iff.mp pOdd
      omega
    have Ae : Even A := even_two.pow_of_ne_zero (by omega : k≠0)
    have qmod : q % 3=2 := by
      obtain ⟨s,hs⟩ := Ae
      have congr : (2:ℕ)^A ≡ 1 [MOD 3] := by
        rw [hs,←two_mul,pow_mul]
        simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow s
      change q=2^A+1 at qF
      rw [qF,Nat.add_mod,show 2^A%3=1 from congr]
    have ie : Even i := by
      by_contra even
      obtain ⟨j,ji⟩ := Nat.not_even_iff_odd.mp even
      have cong : (2:ℕ)^i ≡ 2 [MOD 3] := by
        rw [ji,pow_succ,pow_mul]
        simpa using ((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j).mul_right 2
      have modp : 3∣p := by
        rw [eq,Nat.add_mod,show 2^i%3=2 from cong] at qmod
        omega
      have three := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp modp
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ A by omega)
      rw [pow_succ] at ub
      change q=2^A+1 at qF
      omega
    have gap : i+2 ≤ A := by have := Nat.even_iff.mp Ae; have := Nat.even_iff.mp ie; omega
    have ub := Nat.pow_le_pow_right (by decide : 0 < 2) gap
    rw [pow_add] at ub
    change q=2^A+1 at qF
    refine ⟨i,i0,il,ie,eq,?_⟩
    norm_num at ub
    omega

theorem quadratic_donor {p q e x : ℕ} (qp : q.Prime) (qF : q=x^2+1)
    (xp : 4 ≤ x) (xe : Even x) (pp : p.Prime) (po : p≠2) (small : p < q)
    (root : q ∣ p^e+1) (e2 : e%4=2) (pure : ∃ k : ℕ, q=2^(2^k)+1) :
    p+x=q ∧ p^2+1=q*((x-1)^2+1) := by
  obtain ⟨k,hk⟩ := pure
  let : Fact q.Prime := ⟨qp⟩
  have fourth := small_order qp hk root (b:=2) (by change ¬4∣e; omega)
  have pow := (ZMod.natCast_eq_zero_iff _ q).mpr root
  push_cast at pow
  have minus := eq_neg_of_add_eq_zero_left pow
  have two : (p:ZMod q)^2=-1 := by
    rw [←minus]
    exact pow_eq_pow_of_modEq (n:=4) (by exact e2.symm : 2 ≡ e [MOD 4]) fourth
  have xval : (x:ZMod q)^2=-1 := by
    apply eq_neg_of_add_eq_zero_left
    have := (ZMod.natCast_eq_zero_iff (x^2+1) q).mpr (show q∣x^2+1 by rw [←qF])
    exact_mod_cast this
  have same := sq_eq_sq_iff_eq_or_eq_neg.mp (two.trans xval.symm)
  have less : x < q := by nlinarith
  have pe := pp.odd_of_ne_two po
  have sum : p+x=q := by
    rcases same with same|opp
    · have co := (ZMod.natCast_eq_natCast_iff' p x q).mp same
      rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt less] at co
      exact False.elim ((Nat.not_even_iff_odd.mpr pe) (co ▸ xe))
    · have divides : q∣p+x := (ZMod.natCast_eq_zero_iff _ q).mp (by push_cast; linear_combination opp)
      obtain ⟨z,hz⟩ := divides
      by_cases z1 : z=1
      · simpa [z1] using hz
      · have nz : z ≠ 0 := by rintro rfl; rw [mul_zero] at hz; omega
        have zp : 2 ≤ z := by omega
        have := Nat.mul_le_mul_left q zp
        omega
  refine ⟨sum,?_⟩
  have hx : x-1+1=x := by omega
  zify [show 1 ≤ x by omega] at qF sum ⊢
  rw [show (p:ℤ)=q-x by linarith,qF]
  ring

/-- Even-exponent recipients and the 3-adic valuation jointly pay for all lifts,
including when 3 divides n. -/
theorem lift_budget {n k m q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hk : 0 < k)
    (mo : Odd m) (row : n.factorization 2=2^k*m) (qp : q.Prime) (qF : q∣Nat.fermatNumber k)
    (q3 : q%3=2) :
    m.factorization q ≤ n.factorization 3 +
      (n.primeFactors.filter (fun r => r%3=2 ∧ n.factorization r%2=0 ∧
        q∣r-1 ∧ r∣2^(n.factorization 2)+1)).card := by
  classical
  let j := m.factorization q
  obtain ⟨f,inj,facts⟩ := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1.PrimitiveLayers.ranked_fermat_layers hn hk mo row qp qF
    (show q^j∣m from Nat.ordProj_dvd m q)
  let T := Finset.univ.image f
  have count : T.card=j := by simp [T,Finset.card_image_of_injective _ inj]
  have details (r) (hr : r∈T) : r∈n.primeFactors ∧ r%3=2 ∧ q∣r-1 ∧ r∣2^(n.factorization 2)+1 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨b,mem,_,_,_,stride,res,_⟩ := facts i
    exact ⟨mem,res q3,(dvd_mul_of_dvd_right (dvd_pow_self q (Nat.succ_ne_zero _)) _).trans stride,
      Nat.dvd_of_mem_primeFactors b⟩
  let paid := T.filter (fun r => n.factorization r % 2=1)
  have pays : paid.card ≤ n.factorization 3 := by
    have charge : (∏ p∈paid, (3:ℕ)) ∣ ∏ p∈paid, (1+p^n.factorization p) := Finset.prod_dvd_prod_of_dvd _ _ (by
      intro p hp
      obtain ⟨mem,odd⟩ := Finset.mem_filter.mp hp
      have res := (details p mem).2.1
      have hit : 3∣p+1 := by omega
      simpa only [one_pow,add_comm 1] using hit.trans ((Nat.odd_iff.mpr odd).nat_add_dvd_pow_add_pow p 1))
    have sub : paid⊆n.primeFactors := fun _ h => (details _ (Finset.mem_filter.mp h).1).1
    have divides := charge.trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    rw [balance hn] at divides
    simp only [Finset.prod_const] at divides
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp divides
    simpa [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Nat.prime_two.factorization] using v
  have rest := Finset.card_le_card (show (T.filter (fun r => ¬ n.factorization r%2=1)) ⊆
      n.primeFactors.filter (fun r => r%3=2 ∧ n.factorization r%2=0 ∧ q∣r-1 ∧ r∣2^n.factorization 2+1) by
    intro r h
    obtain ⟨mem,odd⟩ := Finset.mem_filter.mp h
    obtain ⟨nm,res,idx,div⟩ := details r mem
    exact Finset.mem_filter.mpr ⟨nm,res,by omega,idx,div⟩)
  have eq := Finset.card_filter_add_card_filter_not (s:=T) (fun r => n.factorization r%2=1)
  change (T.filter _).card≤n.factorization 3 at pays
  change j≤_
  omega

theorem quad_factor {n p q x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (qeq : q=x^2+1) (xp : 4≤x) (xm : x%4=0) (xr : x%3=1)
    (e2 : n.factorization p%4=2) (identity : p^2+1=q*((x-1)^2+1)) :
    let u := ((x-1)^2+1)/2
    2*u=(x-1)^2+1 ∧ u∣n ∧ 4*u≥q ∧ 2*u<q ∧ u%3=2 ∧
    (∃ r∈u.primeFactors, r%3=2) ∧ ∀ r∈u.primeFactors, r%4=1 := by
  let u := ((x-1)^2+1)/2
  have z4 : (x-1)^2 ≡ 1 [MOD 4] := by
    have z : x-1 ≡ 3 [MOD 4] := by change (x-1)%4=3; omega
    exact (z.pow 2).trans (by decide)
  have z3 : (x-1)^2 ≡ 0 [MOD 3] := by
    have z : x-1 ≡ 0 [MOD 3] := by change (x-1)%3=0; omega
    simpa using z.pow 2
  change (x-1)^2%4=1 at z4
  change (x-1)^2%3=0 at z3
  have two : 2*u=(x-1)^2+1 := by dsimp [u]; omega
  have positive : 0<u := by omega
  have third : u%3=2 := by omega
  have m : Odd (n.factorization p/2) := Nat.odd_iff.mpr (by omega)
  have sh : p^2+1∣p^(n.factorization p)+1 := by
    have de : n.factorization p=2*(n.factorization p/2) := by omega
    conv_rhs => rw [de,pow_mul]
    simpa using m.nat_add_dvd_pow_add_pow (p^2) 1
  have div : 2*u∣2*n := by
    rw [←balance hn]
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) pm)
    rw [add_comm 1]
    apply dvd_trans _ sh
    rw [identity,two]
    exact dvd_mul_left _ _
  have un : u∣n := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp div
  have xeq : x-1+1=x := by omega
  have bounds : q≤4*u ∧ 2*u<q := by
    zify [show 1≤x by omega] at two qeq xp ⊢
    constructor <;> nlinarith
  obtain ⟨r,rp,dr,res⟩ := OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1.PrimitiveLayers.exists_prime_mod3 u third
  refine ⟨two,un,bounds.1,bounds.2,third,⟨r,Nat.mem_primeFactors.mpr ⟨rp,dr,positive.ne'⟩,res⟩,?_⟩
  intro r rm
  have prime := Nat.prime_of_mem_primeFactors rm
  have du := Nat.dvd_of_mem_primeFactors rm
  change r∣u at du
  have r2 : r≠2 := by rintro rfl; omega
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two r2)
  let : Fact r.Prime := ⟨prime⟩
  have d : r∣(x-1)^2+1 := two ▸ du.trans (dvd_mul_left u 2)
  have zero := (ZMod.natCast_eq_zero_iff _ r).mpr d
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at zero
  have no := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left zero)
  omega

/-- The quadratic donor's cofactor belongs to a binary layer of index twice
an odd number. It is coprime to every binary successor with index divisible by four. -/
theorem companion_layer {k : ℕ} (hk : 2≤k) :
    let A := 2^k
    let x := 2^(2^(k-1))
    let u := ((x-1)^2+1)/2
    u ∣ 2^(2*(A-1))+1 ∧ (∀ a : ℕ, 4∣a → u.Coprime (2^a+1)) ∧
    (3≤k → ∀ j : ℕ, u.Coprime (Nat.fermatNumber j)) := by
  let A := 2^k
  let x := 2^(2^(k-1))
  let u := ((x-1)^2+1)/2
  let y := 2^(A-1)
  have A4 : 4≤A := Nat.pow_le_pow_right (by decide : 0<2) hk
  have Aeven : 2∣A := dvd_pow_self 2 (by omega : k≠0)
  have odd : Odd (A-1) := Nat.odd_iff.mpr (by omega)
  have xx : x^2=2^A := by
    dsimp only [A,x]
    rw [←pow_mul,←pow_succ,show k-1+1=k by omega]
  have ep : 2≤(2:ℕ)^(k-1) := Nat.le_pow (by omega)
  have xp : 4≤x := Nat.pow_le_pow_right (by decide : 0<2) ep
  have xfour : 4∣x := pow_dvd_pow 2 ep
  have xf : x%4=0 := Nat.mod_eq_zero_of_dvd xfour
  have yy : y*2=x^2 := by dsimp only [y]; rw [←pow_succ,show A-1+1=A by omega,xx]
  have z : x-1 ≡ 3 [MOD 4] := by change (x-1)%4=3; omega
  have z4 : (x-1)^2%4=1 := (z.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 4])
  have twice : 2*u=(x-1)^2+1 := by dsimp only [u]; omega
  have product : u*(y+x+1)=y^2+1 := by
    zify [show 1≤x by omega] at yy twice ⊢
    have lin : (u:ℤ) = y-x+1 := by nlinarith
    rw [lin]
    nlinarith
  have du : u ∣ 2^(2*(A-1))+1 := by
    rw [mul_comm 2,pow_mul]
    exact ⟨_,product.symm⟩
  have avoid (a : ℕ) (four : 4∣a) : u.Coprime (2^a+1) := by
    apply Nat.coprime_of_dvd
    intro r prime ur binary
    have r2 : r≠2 := by rintro rfl; omega
    let : Fact r.Prime := ⟨prime⟩
    let : Fact (2 < r) := ⟨by have := prime.two_le; omega⟩
    have first := (ZMod.natCast_eq_zero_iff _ r).mpr (ur.trans du)
    have second := (ZMod.natCast_eq_zero_iff _ r).mpr binary
    push_cast at first second
    have h := eq_neg_of_add_eq_zero_left first
    have g := eq_neg_of_add_eq_zero_left second
    obtain ⟨s,hs⟩ := four
    have collision : ((2:ZMod r)^(2*(A-1)))^(2*s) = ((2:ZMod r)^a)^(A-1) := by
      rw [←pow_mul,←pow_mul,hs]
      congr 1
      ring
    rw [h,g,pow_mul,neg_one_sq,one_pow,odd.neg_one_pow] at collision
    exact ZMod.neg_one_ne_one collision.symm
  refine ⟨du,avoid,?_⟩
  intro large j
  match j with
  | 0 =>
    have ev : Even ((2:ℕ)^(k-1)) := even_two.pow_of_ne_zero (by omega)
    obtain ⟨s,hs⟩ := ev
    have xr : x%3=1 := by
      dsimp only [x]; rw [hs,←two_mul,pow_mul]
      change (2^2)^s ≡ 1 [MOD 3]
      simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow s
    have zm : x-1 ≡ 0 [MOD 3] := by change (x-1)%3=0; omega
    have z3 : (x-1)^2%3=0 := by change (x-1)^2 ≡ 0 [MOD 3]; simpa using zm.pow 2
    change u.Coprime 3
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣u by omega)).symm
  | 1 =>
    have step : 4∣(2:ℕ)^(k-1) := pow_dvd_pow 2 (show 2≤k-1 by omega)
    obtain ⟨s,hs⟩ := step
    have xr : x%5=1 := by
      dsimp only [x]; rw [hs,pow_mul]
      change (2^4)^s ≡ 1 [MOD 5]
      simpa using (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow s
    have zm : x-1 ≡ 0 [MOD 5] := by change (x-1)%5=0; omega
    have z5 : (x-1)^2%5=0 := by change (x-1)^2 ≡ 0 [MOD 5]; simpa using zm.pow 2
    change u.Coprime 5
    exact (Nat.prime_five.coprime_iff_not_dvd.mpr (show ¬5∣u by omega)).symm
  | j+2 => exact avoid (2^(j+2)) (pow_dvd_pow 2 (show 2≤j+2 by omega))

/-- Some 2 mod 3 prime has odd multiplicity in an integer that is 2 mod 3. -/
theorem odd_three_witness {u : ℕ} (res : u%3=2) :
    ∃ r∈u.primeFactors, r%3=2 ∧ u.factorization r%2=1 := by
  classical
  by_contra! none
  have eq (r) (hr : r∈u.primeFactors) : (r:ZMod 3)^u.factorization r=1 := by
    have nr : r%3≠0 := by
      intro dz
      have du := (Nat.dvd_of_mod_eq_zero dz).trans (Nat.dvd_of_mem_primeFactors hr)
      omega
    by_cases one : r%3=1
    · have z : (r:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff' r 1 3).mpr one
      simp [z]
    · have two : r%3=2 := by omega
      have ne := none r hr two
      have ev : Even (u.factorization r) := Nat.even_iff.mpr (by omega)
      have z : (r:ZMod 3)= -1 := by
        have w := (ZMod.natCast_eq_natCast_iff' r 2 3).mpr two
        exact w.trans (by decide)
      simp [z,ev.neg_one_pow]
  have val : (u:ZMod 3)=1 := calc
    (u:ZMod 3) = ∏ r∈u.primeFactors,(r:ZMod 3)^u.factorization r := by
      have h := congrArg (fun z : ℕ => (z:ZMod 3)) (Nat.prod_primeFactors_pow_factorization (show u≠0 by omega))
      push_cast at h
      exact h
    _ = ∏ _r∈u.primeFactors,(1:ZMod 3) := Finset.prod_congr rfl eq
    _ = 1 := Finset.prod_const_one
  have one := (ZMod.natCast_eq_natCast_iff' u 1 3).mp val
  omega

/-- An odd valuation on the smaller cofactor either reaches the 3-ledger,
lifts through the quadratic donor exponent, or needs another odd source. -/
theorem secondary_charge {n p q u r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pm : p∈n.primeFactors) (_p2 : p≠2) (qp : q.Prime) (e2 : n.factorization p%4=2)
    (factor : p^2+1=2*q*u) (small : 2*u < q) (un : u∣n)
    (avoid : u.Coprime (2^n.factorization 2+1)) (rm : r∈u.primeFactors) (r3 : r%3=2)
    (ro : r≠2) (odd : u.factorization r%2=1) :
    (n.factorization r%2=1 ∧ 3∣n) ∨ r∣n.factorization p/2 ∨
      ∃ b∈n.primeFactors.erase 2, b≠p ∧ b≠r ∧ (1+b^n.factorization b).factorization r%2=1 := by
  classical
  let f := fun b : ℕ => 1+b^n.factorization b
  have prime := Nat.prime_of_mem_primeFactors rm
  have ru := Nat.dvd_of_mem_primeFactors rm
  have up : u≠0 := (Nat.mem_primeFactors.mp rm).2.2
  have rn := ru.trans un
  have present := Nat.mem_primeFactors.mpr ⟨prime,rn,hn.2.ne'⟩
  by_cases paying : n.factorization r%2=1
  · left
    have div : 3∣r+1 := by omega
    have sh := div.trans ((Nat.odd_iff.mpr paying).nat_add_dvd_pow_add_pow r 1)
    have hit : 3∣f r := by simpa only [f,one_pow,add_comm 1] using sh
    have total := hit.trans (Finset.dvd_prod_of_mem f present)
    change 3∣∏ b∈n.primeFactors,(1+b^n.factorization b) at total
    rw [balance hn] at total
    exact ⟨paying,(Nat.prime_three.dvd_mul.mp total).resolve_left (by decide)⟩
  right
  by_cases lift : r∣n.factorization p/2
  · exact Or.inl lift
  right
  let T := n.primeFactors.erase p
  have noB : ¬r∣2^n.factorization 2+1 := fun hd => (Nat.not_coprime_of_dvd_of_dvd prime.one_lt ru hd) avoid
  have nrq : ¬r∣q := by
    intro rq
    have same := (Nat.prime_dvd_prime_iff_eq prime qp).mp rq
    have bound := Nat.le_of_dvd (Nat.pos_of_ne_zero up) ru
    omega
  have nrtwo : ¬r∣2 := fun dv => ro ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp dv)
  have vz : (p^2+1).factorization r = u.factorization r := by
    rw [factor,Nat.factorization_mul (mul_ne_zero (by decide) qp.ne_zero) up,Finsupp.add_apply,
      Nat.factorization_mul (by decide) qp.ne_zero,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nrq,
      Nat.factorization_eq_zero_of_not_dvd nrtwo,zero_add,zero_add]
  have rd : r∣p^2+1 := factor ▸ ru.trans (dvd_mul_left u _)
  have rp : ¬r∣p^2 := fun dv => prime.not_dvd_one ((Nat.dvd_add_right dv).mp rd)
  have om : Odd (n.factorization p/2) := Nat.odd_iff.mpr (by omega)
  let : Fact r.Prime := ⟨prime⟩
  have lte := padicValNat.pow_add_pow (prime.odd_of_ne_two ro) rd rp om
  rw [one_pow,←pow_mul,show 2*(n.factorization p/2)=n.factorization p by omega,
    padicValNat.eq_zero_of_not_dvd lift,add_zero] at lte
  have val : (f p).factorization r=u.factorization r := by
    rw [←vz,Nat.factorization_def _ prime,Nat.factorization_def _ prime]
    simpa only [f,add_comm 1] using lte
  have all := balance hn
  change (∏ b∈n.primeFactors,f b)=2*n at all
  rw [←Finset.mul_prod_erase _ f pm] at all
  have nonzero (b) : f b≠0 := by dsimp [f]; positivity
  have pos : ∀ b∈T,f b≠0 := fun b _ => nonzero b
  have led := congrArg (fun z : ℕ => z.factorization r) all
  change (f p*(∏ b∈T,f b)).factorization r=(2*n).factorization r at led
  rw [Nat.factorization_mul (nonzero p) (Finset.prod_ne_zero_iff.mpr pos),Finsupp.add_apply,
    val,Nat.factorization_prod_apply pos,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nrtwo,zero_add] at led
  by_contra! missing
  have allEven : ∀ b∈T, Even ((f b).factorization r) := by
    intro b hb
    obtain ⟨bp,bmem⟩ := Finset.mem_erase.mp hb
    apply Nat.even_iff.mpr
    by_cases b2 : b=2
    · subst b
      have h : ¬r∣f 2 := by simpa only [f,add_comm 1] using noB
      simp [Nat.factorization_eq_zero_of_not_dvd h]
    by_cases br : b=r
    · subst b
      have h : ¬r∣f r := fun d => prime.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self r (Finsupp.mem_support_iff.mp present : n.factorization r≠0))).mp d)
      simp [Nat.factorization_eq_zero_of_not_dvd h]
    have h := missing b (Finset.mem_erase.mpr ⟨b2,bmem⟩) bp br
    change (f b).factorization r%2≠1 at h
    omega
  have even : Even (∑ b∈T,(f b).factorization r) := by
    rw [Finset.even_sum_iff_even_card_odd]
    have none := Finset.filter_false_of_mem (s:=T) (p:=fun b => Odd ((f b).factorization r))
      (fun b hb => Nat.not_odd_iff_even.mpr (allEven b hb))
    simp [none]
  have := Nat.even_iff.mp even
  omega

/-- The smaller quadratic supplier itself occupies the binary order immediately
below the seed's two-part, with odd order part exactly three. -/
theorem donor_binary_order {k p m : ℕ} (hk : 2≤k) (pp : p.Prime)
    (eq : p+2^(2^(k-1))=2^(2^k)+1) :
    orderOf (2 : ZMod p)=3*2^k ∧ ¬p∣2^(2^k*m)+1 := by
  let x := 2^(2^(k-1))
  have ep : 2≤(2:ℕ)^(k-1) := Nat.le_pow (by omega)
  have xp : 4≤x := Nat.pow_le_pow_right (by decide : 0<2) ep
  have xx : x^2=2^(2^k) := by
    dsimp only [x]; rw [←pow_mul,←pow_succ,show k-1+1=k by omega]
  change p+x=2^(2^k)+1 at eq
  rw [←xx] at eq
  have xp' : x < p := by nlinarith
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (2<p) := ⟨by omega⟩
  have ident : x^3+1=(x+1)*p := by
    zify at eq ⊢
    rw [show (p:ℤ)=x^2+1-x by linarith]
    ring
  have d : p∣x^3+1 := ident ▸ dvd_mul_left p _
  have zero := (ZMod.natCast_eq_zero_iff _ p).mpr d
  push_cast at zero
  have neg := eq_neg_of_add_eq_zero_left zero
  have ca : ((2:ZMod p)^3)^(2^(k-1)) = -1 := by
    rw [←pow_mul,mul_comm 3,pow_mul]
    simpa only [x,Nat.cast_pow,Nat.cast_ofNat] using neg
  have six : (2:ZMod p)^(3*2^k)=1 := by
    rw [show k=(k-1)+1 by omega,pow_succ,pow_mul,pow_mul,ca,neg_one_sq]
  have ord2 : orderOf ((2:ZMod p)^3)=2^k := by
    have result := orderOf_eq_prime_pow (p:=2) (n:=k-1) (x:=((2:ZMod p)^3))
      (fun bad => ZMod.neg_one_ne_one (ca.symm.trans bad)) (by rw [show k-1+1=k by omega, ←pow_mul]; exact six)
    rwa [show k-1+1=k by omega] at result
  have xnot : (2:ZMod p)^(2^k)≠1 := by
    intro bad
    have cons : (x:ZMod p)^2+1=(x:ZMod p) := by
      have h := congrArg (fun t : ℕ => (t:ZMod p)) eq
      push_cast at h
      simpa using h.symm
    have castSq : (x:ZMod p)^2 = (2:ZMod p)^(2^k) := by exact_mod_cast congrArg (fun t : ℕ => (t:ZMod p)) xx
    rw [castSq,bad] at cons
    have mod := (ZMod.natCast_eq_natCast_iff' x 2 p).mp (by norm_num at cons ⊢; exact cons.symm)
    rw [Nat.mod_eq_of_lt xp',Nat.mod_eq_of_lt (by omega : 2<p)] at mod
    omega
  have ord3 : orderOf ((2:ZMod p)^(2^k))=3 := orderOf_eq_prime (p:=3)
    (by rw [←pow_mul,mul_comm]; exact six) xnot
  have lower2 : 2^k ∣ orderOf (2:ZMod p) := by rw [←ord2]; exact orderOf_pow_dvd (x := (2:ZMod p)) 3
  have lower3 : 3 ∣ orderOf (2:ZMod p) := by rw [←ord3]; exact orderOf_pow_dvd (x := (2:ZMod p)) (2^k)
  have cop : Nat.Coprime 3 (2^k) := (show Nat.Coprime 3 2 by decide).pow_right _
  refine ⟨Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one six) (cop.mul_dvd_of_dvd_of_dvd lower3 lower2),?_⟩
  intro hit
  have zero := (ZMod.natCast_eq_zero_iff _ p).mpr hit
  push_cast at zero
  have neg := eq_neg_of_add_eq_zero_left zero
  have same : ((2:ZMod p)^(2^k*m))^3 = ((2:ZMod p)^(3*2^k))^m := by
    rw [←pow_mul,←pow_mul]; congr 1; ring
  rw [neg,six,one_pow] at same
  exact ZMod.neg_one_ne_one (by norm_num at same; exact same)

/-- Bounds on the three disjoint arithmetic contributions for composite Fermat blocks. -/
def H1 : Prop := ∃ L : ℕ, ∀ n k m : ℕ,
  let a := n.factorization 2
  let F := 2^(2^k)+1
  let O := ∏ p∈n.primeFactors.erase 2, (1+p^n.factorization p)
  Erdos1052.IsUnitaryPerfect n → 2^a+1 ∣ n/2^a → 4≤a → 2≤k → Odd m → a=2^k*m →
  4≤(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card →
  (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)).Nonempty →
  a+1=∑ p∈n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 →
  F.primeFactors ⊆ n.primeFactors.erase 2 → ¬F.Prime →
  (∏ p∈F.primeFactors.filter (fun p => 2≤F.factorization p), p^F.factorization p) ≤ L ∧
  (∏ p∈F.primeFactors.filter (fun p => F.factorization p=1 ∧ p∣m), p) ≤ L ∧
  (∏ p∈F.primeFactors.filter (fun p => F.factorization p=1 ∧ ¬p∣m ∧ p∣O), p) ≤ L

/-- Index bound for prime blocks without a smaller order-four supplier. -/
def H2 : Prop := ∃ K : ℕ, ∀ n k m : ℕ,
  let a := n.factorization 2
  let F := 2^(2^k)+1
  Erdos1052.IsUnitaryPerfect n → 2^a+1 ∣ n/2^a → 4≤a → 2≤k → Odd m → a=2^k*m →
  4≤(n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card →
  (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)).Nonempty →
  a+1=∑ p∈n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 →
  F.Prime → 2≤n.factorization F →
  (¬∃ p∈n.primeFactors.erase 2, p < F ∧ n.factorization p%4=2 ∧ F∣1+p^n.factorization p) →
  ((F∣m ∧ F^(1+m.factorization F)∣n ∧ m.factorization F ≤ n.factorization 3 +
    (n.primeFactors.filter (fun r => r%3=2 ∧ n.factorization r%2=0 ∧ F∣r-1 ∧ r∣2^a+1)).card) ∨
   (¬F∣m ∧ ∃ p∈n.primeFactors.erase 2, F∣1+p^n.factorization p ∧
    (F < p ∨ (p < F ∧ (2^(k+1) ∣ n.factorization p ∨
      ∃ i : ℕ, 0 < i ∧ i < 2^k ∧ Even i ∧ F=p+2^i ∧ 3*F+1≤4*p))))) → k≤K

/-- The quadratic donor produces a smaller odd divisor whose prime powers suffice. -/
def H3 : Prop := ∃ L : ℕ, ∀ n k m p : ℕ,
  let a := n.factorization 2
  let F := 2^(2^k)+1
  let x := 2^(2^(k-1))
  let u := ((x-1)^2+1)/2
  Erdos1052.IsUnitaryPerfect n → 2^a+1 ∣ n/2^a → 4≤a → 2≤k → Odd m → a=2^k*m →
  4≤(n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r=1)).card →
  (n.primeFactors.filter (fun r => r≠2 ∧ n.factorization r≠1)).Nonempty →
  a+1=∑ r∈n.primeFactors.erase 2, (1+r^n.factorization r).factorization 2 →
  F.Prime → 2≤n.factorization F → p∈n.primeFactors.erase 2 → p < F →
  n.factorization p%4=2 → F∣1+p^n.factorization p →
  p+x=F → orderOf (2 : ZMod p)=3*2^k → ¬p∣2^a+1 → p^2+1=2*F*u → u∣n → 2*u < F → F≤4*u → u%3=2 →
  (∃ r∈u.primeFactors, r%3=2 ∧ u.factorization r%2=1 ∧
    ((n.factorization r%2=1 ∧ 3∣n) ∨ r∣n.factorization p/2 ∨
     ∃ b∈n.primeFactors.erase 2, b≠p ∧ b≠r ∧ (1+b^n.factorization b).factorization r%2=1)) →
  (∀ r∈u.primeFactors, r%4=1) →
  u∣2^(2*(2^k-1))+1 → u.Coprime (2^a+1) →
  (3≤k → ∀ j : ℕ, u.Coprime (Nat.fermatNumber j)) →
  ∀ r∈u.primeFactors, r^(u.factorization r)≤L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R1.H2 := by
  classical
  rintro ⟨L₁,h₁⟩ ⟨K,h₂⟩ ⟨L₃,h₃⟩
  let A := max 5 (max (L₁^3) (max (2^(2^K)+1) (4*L₃.factorial)))
  refine ⟨A,?_⟩
  intro n hn _ divis S R c a sCount hasR ha hk twos subset _
  let k := a.factorization 2
  let m := ordCompl[2] a
  let F := 2^(2^k)+1
  let O := ∏ p∈n.primeFactors.erase 2,(1+p^n.factorization p)
  have mo : Odd m := Nat.odd_iff.mpr (by have h:=Nat.not_dvd_ordCompl Nat.prime_two (show a≠0 by omega); change ¬2∣m at h; omega)
  have row : a=2^k*m := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have some : 0<F := by dsimp [F]; positivity
  have div : 2^a+1∣n/2^a := by simpa only [a,Nat.factorization_def n Nat.prime_two] using divis
  have cap : c.gcd F ≤ F := Nat.le_of_dvd some (Nat.gcd_dvd_right ..)
  change c.gcd F ≤ A
  by_cases small : k<2
  · have eq : k=1 := by change 1≤k at hk; omega
    change c.gcd (2^(2^k)+1) ≤ A
    exact cap.trans (by simp [F,eq,A])
  have big : 2≤k := by omega
  by_cases fp : F.Prime
  · by_cases giant : 2≤n.factorization F
    · by_cases quad : ∃ p∈n.primeFactors.erase 2, p < F ∧ n.factorization p%4=2 ∧ F∣1+p^n.factorization p
      · obtain ⟨p,pm,ps,e2,donates⟩ := quad
        obtain ⟨po,mem⟩ := mem_erase.mp pm
        let x := 2^(2^(k-1))
        let u := ((x-1)^2+1)/2
        have xx : F=x^2+1 := by
          dsimp only [F,x]
          rw [←pow_mul,←pow_succ,show k-1+1=k by omega]
        have ep : 2≤(2:ℕ)^(k-1) := Nat.le_pow (by omega)
        have xp : 4≤x := Nat.pow_le_pow_right (by decide : 0<2) ep
        have xfour : 4∣x := pow_dvd_pow 2 ep
        have xe : Even x := even_iff_two_dvd.mpr ((by decide : 2∣4).trans xfour)
        have xr : x%3=1 := by
          have ev : Even ((2:ℕ)^(k-1)) := even_two.pow_of_ne_zero (by omega)
          obtain ⟨s,hs⟩ := ev
          change (2:ℕ)^(2^(k-1))%3=1
          rw [hs,←two_mul,pow_mul]
          exact (by simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow s : (2^2)^s ≡ 1 [MOD 3])
        obtain ⟨sum,prod⟩ := quadratic_donor fp xx xp xe (Nat.prime_of_mem_primeFactors mem) po ps
          (by simpa only [add_comm 1] using donates) e2 ⟨k,rfl⟩
        obtain ⟨two,un,b4,b2,three,_,residues⟩ := quad_factor hn mem xx xp
          (Nat.mod_eq_zero_of_dvd xfour) xr e2 prod
        change 2*u=(x-1)^2+1 at two
        have product : p^2+1=2*F*u := by rw [prod,←two]; ring
        obtain ⟨aux,avoid,allF⟩ := companion_layer big
        have four : 4∣a := row ▸ (pow_dvd_pow 2 big).trans (dvd_mul_right _ m)
        obtain ⟨r,member,r3,odd⟩ := odd_three_witness (u:=u) three
        have ro : r≠2 := by have := residues r member; omega
        have transfer := secondary_charge hn mem po fp e2 product b2 un (avoid a four) member r3 ro odd
        obtain ⟨donorOrder,donorOff⟩ := donor_binary_order (m:=m) big (Nat.prime_of_mem_primeFactors mem) sum
        have off : ¬p∣2^a+1 := row ▸ donorOff
        have bound := h₃ n k m p hn div ha big mo row sCount hasR twos fp giant
          pm ps e2 donates sum donorOrder off product un b2 b4 three ⟨r,member,r3,odd,transfer⟩ residues aux (avoid a four) allF
        have pos : 0<u := by change F≤4*u at b4; omega
        have covers : u∣L₃.factorial := by
          apply (Nat.factorization_le_iff_dvd pos.ne' (Nat.factorial_ne_zero _)).mp
          intro r
          by_cases rm : r∈u.primeFactors
          · have pr := Nat.prime_of_mem_primeFactors rm
            exact (pr.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp (Nat.dvd_factorial (pow_pos pr.pos _) (bound r rm))
          · have z : u.factorization r=0 := not_ne_iff.mp (fun v => rm (Finsupp.mem_support_iff.mpr v))
            simp [z]
        have height := Nat.le_of_dvd (Nat.factorial_pos _) covers
        exact cap.trans ((show F≤4*L₃.factorial from b4.trans (Nat.mul_le_mul_left _ height)).trans
          (by simp [A]))
      · have ledger := unit_ledger hn mo row fp (show F∣2^(2^k)+1 from dvd_rfl)
        change n.factorization F=F.factorization F + m.factorization F + O.factorization F at ledger
        rw [fp.factorization_self] at ledger
        apply cap.trans
        have kb := h₂ n k m hn div ha big mo row sCount hasR twos fp giant quad (by
          by_cases lift : F∣m
          · left
            have mod3 : F%3=2 := by
              obtain ⟨j,hj⟩ := (even_two.pow_of_ne_zero (by omega : k≠0) : Even (2^k:ℕ))
              change (2^(2^k)+1)%3=2
              rw [hj,←two_mul,pow_mul,Nat.add_mod]
              have mod : (2^2)^j ≡ 1 [MOD 3] := by simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow j
              rw [show (2^2)^j%3=1 from mod]
            exact ⟨lift,(fp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 1+m.factorization F≤n.factorization F by omega),
              lift_budget hn (by omega) mo row fp (show F∣Nat.fermatNumber k from dvd_rfl) mod3⟩
          · right
            have ez := Nat.factorization_eq_zero_of_not_dvd lift
            have pos : 0<O.factorization F := by omega
            have o0 : O≠0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
            have dO := (fp.dvd_iff_one_le_factorization o0).mpr pos
            obtain ⟨p,pm,edge⟩ := (Prime.dvd_finsetProd_iff fp.prime _).mp dO
            obtain ⟨p2,mem⟩ := mem_erase.mp pm
            have pr := Nat.prime_of_mem_primeFactors mem
            have pF : p≠F := by
              rintro rfl
              exact fp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self F (by omega : n.factorization F≠0))).mp edge)
            refine ⟨lift,p,pm,edge,?_⟩
            by_cases lt : p < F
            · right
              refine ⟨lt,?_⟩
              by_cases high : 2^(k+1)∣n.factorization p
              · exact Or.inl high
              · exact Or.inr (small_donor fp rfl big pr p2 lt (by simpa only [add_comm 1] using edge) high)
            · exact Or.inl (by omega))
        have bound : F≤2^(2^K)+1 := Nat.add_le_add_right
          (Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_right (by decide : 0<2) kb)) _
        exact bound.trans (by simp [A])
    · have non : F∉R := by
        intro mem
        obtain ⟨hm,_,ne⟩ := Finset.mem_filter.mp mem
        have pos : n.factorization F≠0 := Finsupp.mem_support_iff.mp hm
        omega
      have v := component_val R (fun r hr => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) n.factorization F
      change c.factorization F=_ at v
      rw [if_neg non] at v
      have cz : c≠0 := Finset.prod_ne_zero_iff.mpr fun p h =>
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1).ne_zero
      have co := (fp.coprime_iff_not_dvd.mpr (fun d => by have := fp.factorization_pos_of_dvd cz d; omega)).symm
      rw [co.gcd_eq_one]
      simp [A]
  · have bounds := h₁ n k m hn div ha big mo row sCount hasR twos subset fp
    obtain ⟨w,j,d⟩ := bounds
    have eq := collision_partition hn mo row
    change c.gcd F=_ at eq
    rw [eq]
    exact ((Nat.mul_le_mul (Nat.mul_le_mul w j) d).trans_eq (by ring : L₁*L₁*L₁=L₁^3)).trans (by simp [A])

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1
