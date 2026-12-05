import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.NumberTheory.Multiplicity

/-!
If an odd prime p congruent to 2 modulo 3 divides x+1, raising x to the p-th
power creates a new prime divisor congruent to 2 modulo 3 in x^p+1, provided
x is even and congruent to 1 modulo 3. Lifting the exponent gives exactly one
factor of p in the quotient. Removing it leaves a cofactor congruent to 2.

Remove qualifying prime factors of the odd multiplier in decreasing order.
All smaller seed primes survive removal, by the order of -x modulo each prime.
Each removal loses a member of the repeated-prime set, bounding the number of
removals and bounding the recovered exponent in terms of its residual part.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

private theorem quotient_val {x r z b : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hdr : r ∣ x+1) (hz : Odd z) (he : x^z+1 = (x+1)*b) :
    padicValNat r b = padicValNat r z := by
  have : Fact r.Prime := ⟨hr⟩
  have hnot : ¬ r ∣ x := fun hd => hr.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr hdr)
  have hv := padicValNat.pow_add_pow (hr.odd_of_ne_two hr2) hdr hnot hz
  rw [one_pow, he, padicValNat.mul (by omega) (by rintro rfl; simp at he)] at hv
  omega

private theorem next_layer {x z : ℕ} (hx : x % 3 = 1) (xe : Even x)
    (hz : z.Prime) (hz3 : z % 3 = 2) (hz2 : z ≠ 2) (hd : z ∣ x+1) :
    ∃ q, q.Prime ∧ q % 3 = 2 ∧ q ∣ x^z+1 ∧ ¬q ∣ x+1 := by
  have hzo := hz.odd_of_ne_two hz2
  obtain ⟨b,hb⟩ := (show x+1 ∣ x^z+1 by simpa using hzo.nat_add_dvd_pow_add_pow x 1)
  have vb := quotient_val hz hz2 hd hzo hb
  rw [padicValNat.self hz.one_lt] at vb
  have zb : z ∣ b := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨c,hc⟩ := zb
  have hxc : x^z ≡ 1 [MOD 3] := by simpa using (show x ≡ 1 [MOD 3] from hx).pow z
  have hbc := congrArg (fun v => v % 3) hb
  rw [Nat.add_mod, hxc, Nat.mul_mod, Nat.add_mod x 1 3, hx] at hbc
  norm_num at hbc
  have hb3 : b % 3 = 1 := by omega
  have hcc := congrArg (fun v => v % 3) hc
  rw [Nat.mul_mod, hz3] at hcc
  have hc3 : c % 3 = 2 := by omega
  obtain ⟨q,hq,hqc,hq3⟩ := exists_prime_mod3 c hc3
  have hqb : q ∣ b := hc ▸ dvd_mul_of_dvd_right hqc z
  refine ⟨q,hq,hq3,hqb.trans (hb ▸ dvd_mul_left b (x+1)),?_⟩
  intro hqx
  have hq2 : q ≠ 2 := by rintro rfl; obtain ⟨u,hu⟩ := xe; omega
  have val := quotient_val hq hq2 hqx hzo hb
  have bpos : b ≠ 0 := by rintro rfl; simp at hb
  have hqv := hq.factorization_pos_of_dvd bpos hqb
  rw [Nat.factorization_def _ hq, val] at hqv
  have hqz : q = z := (Nat.prime_dvd_prime_iff_eq hq hz).mp (dvd_of_one_le_padicValNat hqv)
  subst q
  have : Fact z.Prime := ⟨hz⟩
  have cpos : c ≠ 0 := by omega
  rw [hc, padicValNat.mul hz.ne_zero cpos, padicValNat.self hz.one_lt] at vb
  have hv := hz.factorization_pos_of_dvd cpos hqc
  rw [Nat.factorization_def _ hz] at hv
  omega

private theorem seed_capture {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hge : ∀ p ∈ S, 2626 ≤ p)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (h4 : 4 ∣ padicValNat 2 n) (ha : 0 < padicValNat 2 n) :
    ∀ q, q.Prime → q%3=2 → q ∣ 2^padicValNat 2 n+1 → q ∈ S := by
  obtain ⟨K,K',P,hP,hK,_,_,E,hm⟩ := setup7 hn hs h2
  obtain ⟨_,hroot,hsingle,_⟩ := facts hP hK E
  have out : ∀ p : ℕ, p < 2626 → p ∉ S := fun p hp m => (not_le_of_gt hp) (hge p m)
  have five := (hm 5).mpr ⟨by decide,by decide,h5,out 5 (by decide)⟩
  intro q hq hq3 hqd
  by_contra hno
  have hq2 : q ≠ 2 := by
    rintro rfl
    have he : 2 ∣ 2^padicValNat 2 n := dvd_pow_self _ ha.ne'
    omega
  have hqP := hroot q hq hq2 hno hqd
  have eq := hsingle 3 (by decide) (by decide) (out 3 (by decide)) q hqP 5 five (by omega) (by decide)
  subst q
  obtain ⟨d,hd⟩ := h4
  have hpow : (2:ℕ)^padicValNat 2 n ≡ 1 [MOD 5] := by
    rw [hd, pow_mul]
    simpa using (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow d
  change (2:ℕ)^padicValNat 2 n % 5 = 1 at hpow
  omega

private theorem descend {q p y : ℕ} (hq : q.Prime) (hp : p.Prime)
    (ho : Odd p) (hle : q ≤ p) (hd : q ∣ y^p+1) : q ∣ y+1 := by
  have : Fact q.Prime := ⟨hq⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  have hm : (-(y : ZMod q)) ^ p = 1 := by rw [ho.neg_pow]; linear_combination -h
  have hne : -(y : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hp.ne_zero] at hm
    exact zero_ne_one hm
  have hor := ZMod.orderOf_dvd_card_sub_one hne
  have ho1 : orderOf (-(y : ZMod q)) = 1 := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hm) with hh | hh
    · exact hh
    · rw [hh] at hor
      have := Nat.le_of_dvd (show 0 < q-1 by have := hq.two_le; omega) hor
      have := hq.two_le
      omega
  have hy := orderOf_eq_one_iff.mp ho1
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -hy

private theorem absorb (B m : ℕ) : ∃ U : ℕ, ∀ (b c : ℕ) (S : Finset ℕ),
    b ≤ B → 0 < b → Even b → Odd c →
    (∀ p ∈ c.primeFactors, p%3=2 ∧ p ∣ 2^(b*c)+1) →
    (∀ q, q.Prime → q%3=2 → q ∣ 2^(b*c)+1 → q ∈ S) →
    (S.filter fun q => q ∣ 2^(b*c)+1).card < m → b*c ≤ U := by
  induction m with
  | zero => exact ⟨B, fun _ _ _ _ _ _ _ _ _ hm => by omega⟩
  | succ m ih =>
    obtain ⟨U,hu⟩ := ih
    refine ⟨max B (U*(2^U+1)),?_⟩
    intro b c S hb hb0 hbe hco hcf cap count
    by_cases h1 : c=1
    · simpa [h1] using hb.trans (le_max_left B (U*(2^U+1)))
    have cpos := hco.pos
    have nonempty : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    let p := c.primeFactors.max' nonempty
    have pm : p ∈ c.primeFactors := Finset.max'_mem _ _
    obtain ⟨hp,hpc,_⟩ := Nat.mem_primeFactors.mp pm
    obtain ⟨d,hd⟩ := hpc
    have hodd := Nat.odd_mul.mp (hd ▸ hco : Odd (p*d))
    let y := 2^(b*d)
    have heq : 2^(b*c) = y^p := by dsimp [y]; rw [←pow_mul,hd]; congr 1; ring
    have hx : y%3=1 := by
      obtain ⟨u,hub⟩ := hbe
      change (2:ℕ)^(b*d) ≡ 1 [MOD 3]
      rw [show b*d=2*(u*d) by rw [hub]; ring, pow_mul]
      simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (u*d)
    have hye : Even y := (even_two).pow_of_ne_zero (Nat.mul_pos hb0 hodd.2.pos).ne'
    obtain ⟨hp3,hpd⟩ := hcf p pm
    rw [heq] at hpd
    have hpy := descend hp hp hodd.1 le_rfl hpd
    have hp2 : p ≠ 2 := by intro he; rw [he] at hodd; norm_num at hodd
    obtain ⟨q,hq,hq3,hql,hqnew⟩ := next_layer hx hye hp hp3 hp2 hpy
    have inc : y+1 ∣ 2^(b*c)+1 := by simpa [heq] using hodd.1.nat_add_dvd_pow_add_pow y 1
    have sub : (S.filter fun r => r ∣ y+1) ⊂ S.filter (fun r => r ∣ 2^(b*c)+1) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun r hr => ?_, fun hs => hqnew ?_⟩
      · obtain ⟨hrS,hrd⟩ := Finset.mem_filter.mp hr
        exact Finset.mem_filter.mpr ⟨hrS,hrd.trans inc⟩
      · rw [←heq] at hql
        have hm : q ∈ S.filter (fun r => r ∣ 2^(b*c)+1) :=
          Finset.mem_filter.mpr ⟨cap q hq hq3 hql,hql⟩
        rw [←hs] at hm
        exact (Finset.mem_filter.mp hm).2
    have hcnt := Finset.card_lt_card sub
    have small : b*d ≤ U := by
      apply hu b d S hb hb0 hbe hodd.2 _ (fun r hr hr3 hrd => cap r hr hr3 (hrd.trans inc))
      · change (S.filter fun r => r ∣ y+1).card < m
        omega
      · intro r hr
        have rc : r ∈ c.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hr, (Nat.dvd_of_mem_primeFactors hr).trans (hd ▸ dvd_mul_left d p), cpos.ne'⟩
        obtain ⟨hr3,hrd⟩ := hcf r rc
        rw [heq] at hrd
        exact ⟨hr3,descend (Nat.prime_of_mem_primeFactors hr) hp hodd.1 (Finset.le_max' _ _ rc) hrd⟩
    have ple : p ≤ 2^U+1 := (Nat.le_of_dvd (Nat.succ_pos y) hpy).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) small) 1)
    rw [hd,show b*(p*d)=b*d*p by ring]
    exact (Nat.mul_le_mul small ple).trans (le_max_right _ _)

private theorem small_not_seed {w k t : ℕ} (wp : w.Prime) (w2 : w ≠ 2)
    (hwle : w ≤ 1100219) (hi : 20 ≤ k) : ¬ w ∣ 2^(2^k*t)+1 := by
  intro hdiv
  rw [mul_comm (2^k) t, pow_mul] at hdiv
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt wp w2 hdiv
  have jpos : 1 ≤ j := by
    by_contra! hj0
    have : j = 0 := by omega
    simp [this] at hj
    exact wp.ne_one hj
  have lb := Nat.mul_le_mul_right (2^(k+1)) jpos
  have big : 2097152 ≤ (2:ℕ)^(k+1) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 21 ≤ k+1 by omega)
  simp only [one_mul] at lb
  omega

/-- Bound the Fermat index for each fixed small repeated prime outside the seed. -/
def H1 : Prop :=
  ∀ w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 → k ≤ L

/-- At a fixed index, bound the remaining prime bases outside the Fermat number. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ t z : ℕ, 10 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    ∀ p : ℕ, p.Prime → p ∣ t → ¬ p ∣ Nat.fermatNumber k →
    (p % 3 ≠ 2 ∨ ¬ p ∣ 2 ^ padicValNat 2 n + 1) → p ≤ P

/-- Bound the multiplicity of each fixed residual prime at a fixed index. -/
def H3 : Prop :=
  ∀ k p : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ t z : ℕ, 10 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    p.Prime → p ∣ t → (p % 3 ≠ 2 ∨ ¬ p ∣ 2 ^ padicValNat 2 n + 1) →
    t.factorization p ≤ E

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  classical
  intro h1 h2 h3
  choose L hL using h1
  choose P hP using h2
  choose E hE using h3
  let K := max 19 ((Finset.range 1100220).sup L)
  let bases (k : ℕ) := Finset.range (max (P k) (Nat.fermatNumber k) + 1)
  let B (k : ℕ) := 2^k * ∏ p ∈ bases k, (p+1)^(E k p)
  let U (k : ℕ) := (absorb (B k) 45).choose
  refine ⟨(Finset.range (K+1)).sup U, ?_⟩
  intro n hn hns S hs ha hb h4 hn3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h607
    h48 hthick hc2 hc44 hge hw h1024 hferm
  obtain ⟨k,t,z,hk,ht,hat,hz,hz3,hzf,hzd⟩ := hferm
  obtain ⟨w,hwm,hwle⟩ := hw
  have hK : k ≤ K := by
    by_cases hi : 20 ≤ k
    · have hnot : ¬ w ∣ 2^padicValNat 2 n+1 := by
        rw [hat]
        exact small_not_seed ((hs w).mp hwm).1 ((hs w).mp hwm).2.1 hwle hi
      have kw := hL w n hn hns S hs ha hb h4 hn3 h5 h7 h19 hres h16 h64 h31 hsmall
        h223 h607 h48 hthick hc2 hc44 hge ⟨w,hwm,hwle⟩ h1024 k t z hi ht hat hz hz3 hzf hzd hwm hwle hnot
      exact (kw.trans (Finset.le_sup (f := L) (Finset.mem_range.mpr (Nat.lt_succ_of_le hwle)))).trans
        (le_max_right _ _)
    · exact (Nat.le_of_lt_succ (Nat.lt_of_not_ge hi)).trans (le_max_left _ _)
  have sizes := hP k n hn hns S hs ha hb h4 hn3 h5 h7 h19 hres h16 h64 h31 hsmall
    h223 h607 h48 hthick hc2 hc44 hge ⟨w,hwm,hwle⟩ h1024 t z hk ht hat hz hz3 hzf hzd
  let good (p : ℕ) := p%3=2 ∧ p ∣ 2^padicValNat 2 n+1
  let G := t.primeFactors.filter good
  let D := t.primeFactors.filter (fun p => ¬ good p)
  let c := ∏ p ∈ G, p^t.factorization p
  let d := ∏ p ∈ D, p^t.factorization p
  have hdc : d*c = t := (Finset.prod_filter_not_mul_prod_filter t.primeFactors good
    (fun p => p^t.factorization p)).trans (Nat.prod_primeFactors_pow_factorization ht.pos.ne').symm
  have hdo := Nat.odd_mul.mp (hdc ▸ ht : Odd (d*c))
  have residual {p : ℕ} (h : p ∈ D) : p%3 ≠ 2 ∨ ¬p ∣ 2^padicValNat 2 n+1 := by
    have hg := (Finset.mem_filter.mp h).2
    by_cases hr : p%3=2
    · exact Or.inr (fun hd => hg ⟨hr,hd⟩)
    · exact Or.inl hr
  have sub : D ⊆ bases k := by
    intro p hp
    have hpt := (Finset.mem_filter.mp hp).1
    apply Finset.mem_range.mpr
    by_cases hf : p ∣ Nat.fermatNumber k
    · have hpF := Nat.le_of_dvd (show 0 < Nat.fermatNumber k from Nat.succ_pos _) hf
      exact Nat.lt_succ_of_le (hpF.trans (le_max_right _ _))
    · have hpP := sizes p (Nat.prime_of_mem_primeFactors hpt) (Nat.dvd_of_mem_primeFactors hpt)
          hf (residual hp)
      exact Nat.lt_succ_of_le (hpP.trans (le_max_left _ _))
  have db : d ≤ ∏ p ∈ bases k, (p+1)^(E k p) := by
    calc
      d ≤ ∏ p ∈ D, (p+1)^(E k p) := by
        apply Finset.prod_le_prod' (s := D)
        intro p hp
        have hpt := (Finset.mem_filter.mp hp).1
        have e := hE k p n hn hns S hs ha hb h4 hn3 h5 h7 h19 hres h16 h64 h31 hsmall
          h223 h607 h48 hthick hc2 hc44 hge ⟨w,hwm,hwle⟩ h1024 t z hk ht hat hz hz3 hzf hzd
          (Nat.prime_of_mem_primeFactors hpt) (Nat.dvd_of_mem_primeFactors hpt) (residual hp)
        exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans (Nat.pow_le_pow_right (Nat.succ_pos p) e)
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' sub (fun p _ _ => Nat.one_le_pow _ _ (Nat.succ_pos p))
  let b := 2^k*d
  have hbct : b*c = padicValNat 2 n := by dsimp [b]; rw [Nat.mul_assoc,hdc,hat]
  have bpos : 0 < b := Nat.mul_pos (by positivity) hdo.1.pos
  have be : Even b := ((show Even (2:ℕ) by decide).pow_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 10) hk))).mul_right d
  have hcf : ∀ p ∈ c.primeFactors, p%3=2 ∧ p ∣ 2^(b*c)+1 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨q,hq,hpq⟩ := (hpr.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
    have hqt := (Finset.mem_filter.mp hq).1
    have eq := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors hqt)).mp
      (hpr.dvd_of_dvd_pow hpq)
    subst q
    rw [hbct]
    exact (Finset.mem_filter.mp hq).2
  have capt := seed_capture hn hs hge (dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)) h5 h4 ((by decide : 0 < 48).trans_le h48)
  have bound := (absorb (B k) 45).choose_spec b c S (Nat.mul_le_mul_left _ db) bpos be hdo.2
    hcf (fun q hq hq3 hqd => capt q hq hq3 (hbct ▸ hqd)) ((Finset.card_filter_le _ _).trans_lt (Nat.lt_succ_of_le hc44))
  exact (hbct ▸ bound : padicValNat 2 n ≤ U k).trans
    (Finset.le_sup (f := U) (Finset.mem_range.mpr (Nat.lt_succ_of_le hK)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2
