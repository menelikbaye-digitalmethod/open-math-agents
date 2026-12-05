import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2

/-!
# Unitary-perfect simple-chain donor obstruction for 131071

Given the forced simple 131071, the binary component 2^a+1 can never
supply 131071 (since 2^17=1 modulo 131071). So some odd prime-power
must supply it. For the required prime chain q+1=2r, p+1=2q,
two sharp cases remain:

* If r+1 supplies 131071, then r=262142k-1. A Lean-checked 21-prime
  modular sieve eliminates every 1 <= k <= 774 from simultaneous primality
  of r, 2r-1, 4r-3, forcing r >= 203160049.

* Otherwise the 131071 donor is distinct from all three chain vertices:
  it cannot be q or p, as those would force r or q equal to 131071,
  contradicting the compulsory exclusion set.

This is a proper two-branch reduction; neither remaining branch is claimed
solved. The component-balance pattern credits @jaredsaintaubin PR #39881.
-/
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open scoped BigOperators
namespace LTS1052S4F


set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma early_cover :
    ∀ k : Fin 774, (∃ d ∈ ({3,5,7,11,13,17,43} : Finset ℕ), 1 < d ∧
      ((d ∣ 262142*(((k:ℕ)+1))-1 ∧ d<262142*(((k:ℕ)+1))-1) ∨
        (d ∣ 524284*(((k:ℕ)+1))-3 ∧ d<524284*(((k:ℕ)+1))-3) ∨
        (d ∣ 1048568*(((k:ℕ)+1))-7 ∧ d<1048568*(((k:ℕ)+1))-7))) ∨
      ((k:ℕ)+1) ∈ ({25,31,61,115,130,151,211,220,235,250,256,295,325,346,376,421,460,466,610,640,676,691} : Finset ℕ) := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 300000 in
lemma late_cover :
    ∀ k ∈ ({25,31,61,115,130,151,211,220,235,250,256,295,325,346,376,421,460,466,610,640,676,691} : Finset ℕ), ∃ d ∈ ({19,31,23,29,53,101,37,67,71,83,89,659,3119,3767} : Finset ℕ), 1 < d ∧
      ((d ∣ 262142*(k)-1 ∧ d<262142*(k)-1) ∨
        (d ∣ 524284*(k)-3 ∧ d<524284*(k)-3) ∨
        (d ∣ 1048568*(k)-7 ∧ d<1048568*(k)-7)) := by
  decide

lemma cover_774 : ∀ k : Fin 774, ∃ d : ℕ, 1 < d ∧
    ((d ∣ 262142*(((k:ℕ)+1))-1 ∧ d<262142*(((k:ℕ)+1))-1) ∨
        (d ∣ 524284*(((k:ℕ)+1))-3 ∧ d<524284*(((k:ℕ)+1))-3) ∨
        (d ∣ 1048568*(((k:ℕ)+1))-7 ∧ d<1048568*(((k:ℕ)+1))-7)) := by
  intro k
  rcases early_cover k with ⟨d,hd,hdgt,hf⟩ | hs
  · exact ⟨d,hdgt,hf⟩
  · obtain ⟨d,hd,hdgt,hf⟩ := late_cover ((k:ℕ)+1) hs
    exact ⟨d,hdgt,hf⟩

lemma no_short_chain (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 775) :
    ¬ (262142*k-1).Prime ∨ ¬ (524284*k-3).Prime ∨ ¬ (1048568*k-7).Prime := by
  let j : Fin 774 := ⟨k-1, by omega⟩
  have hj : (j:ℕ)+1=k := by dsimp [j]; omega
  obtain ⟨d,hdgt,hh⟩ := cover_774 j
  rw [hj] at hh
  rcases hh with ⟨hdiv,hdlt⟩|⟨hdiv,hdlt⟩|⟨hdiv,hdlt⟩
  · left
    intro hp
    rcases hp.eq_one_or_self_of_dvd d hdiv with he | he
    · omega
    · omega
  · right;left
    intro hp
    rcases hp.eq_one_or_self_of_dvd d hdiv with he | he
    · omega
    · omega
  · right;right
    intro hp
    rcases hp.eq_one_or_self_of_dvd d hdiv with he | he
    · omega
    · omega


lemma arith_chain (r q p k : ℕ)
    (hr : 49999 ≤ r) (h : r+1=262142*k) (hqr : q+1=2*r)
    (hpq : p+1=2*q) (hlt : r<203160049) :
    1≤k ∧ k<775 ∧ r=262142*k-1 ∧ q=524284*k-3 ∧ p=1048568*k-7 := by
  omega

set_option maxHeartbeats 500000 in
lemma chain_donor_floor {r q p : ℕ}
    (hr : r.Prime) (hq : q.Prime) (hp : p.Prime)
    (hrlow : 49999 ≤ r)
    (hdiv : 131071 ∣ r+1)
    (hqr : q+1=2*r) (hpq : p+1=2*q) :
    203160049 ≤ r := by
  have h2 : 2 ∣ r+1 := by
    obtain ⟨i,hi⟩ := hr.odd_of_ne_two (by omega)
    exact ⟨i+1,by rw [hi]; ring⟩
  have hc : Nat.Coprime 2 131071 := by decide
  have hm := hc.mul_dvd_of_dvd_of_dvd h2 hdiv
  obtain ⟨k,hk⟩ := hm
  by_contra! hless
  obtain ⟨hkp,hklt,hrform,hqform,hpform⟩ :=
    arith_chain r q p k hrlow hk hqr hpq hless
  rcases no_short_chain k hkp hklt with h|h|h
  · exact h (hrform ▸ hr)
  · exact h (hqform ▸ hq)
  · exact h (hpform ▸ hp)


lemma force_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have h0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have ha := hp.factorization_pos_of_dvd h0 hd
  have hb : ¬ 2 ≤ n.factorization p := fun hh => hs ((hp.pow_dvd_iff_le_factorization h0).mpr hh)
  omega

lemma source_budget {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hz : z.Prime) (hz2 : z≠2) :
    n.factorization z = (2^padicValNat 2 n+1).factorization z +
      ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z := by
  obtain ⟨hpos,hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hpos.ne'⟩
  rw [←Finset.prod_erase_mul _ _ h2mem, mul_comm] at hs
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hs
  have hp0 : (∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hf := congrArg (fun m : ℕ => m.factorization z) hs
  rw [Nat.factorization_mul (by positivity) hp0, Finsupp.add_apply,
      Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num : (2:ℕ)≠0) hpos.ne',
      Finsupp.add_apply] at hf
  have hzero : (2:ℕ).factorization z = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hd))
  rw [hzero,zero_add] at hf
  exact hf.symm

lemma additional_source {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hz : z.Prime) (hz2 : z≠2)
    (hzsq : z^2 ∣ n) (hseed : ¬ z^2 ∣ 2^padicValNat 2 n+1) :
    ∃ p ∈ n.primeFactors.erase 2, p≠z ∧ z ∣ 1+p^n.factorization p := by
  have hb := source_budget hn h2 hz hz2
  have hne := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hlow := (hz.pow_dvd_iff_le_factorization hne).mp hzsq
  have hlt : (2^padicValNat 2 n+1).factorization z < 2 := by
    exact Nat.lt_of_not_ge (fun hh => hseed ((hz.pow_dvd_iff_le_factorization (by positivity)).mpr hh))
  by_contra! hnone
  have hsum : (∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization z) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    by_cases he : p=z
    · subst p
      intro hd
      have hzd : z ∣ z^n.factorization z := by
        have hpos := hz.factorization_pos_of_dvd hne (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk,pow_succ]
        exact dvd_mul_left _ _
      have hone := Nat.dvd_sub hd hzd
      have h' : z ∣ 1 := by simpa using hone
      exact hz.not_dvd_one h'
    · exact hnone p hp he
  rw [hsum,add_zero] at hb
  omega

lemma no_binary_131071 (a : ℕ) : ¬131071 ∣ 2^a+1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff (2^a+1) 131071).mpr hd
  push_cast at hz
  have hn : (2:ZMod 131071)^a = -1 := eq_neg_of_add_eq_zero_left hz
  have h := congrArg (fun z : ZMod 131071 => z^17) hn
  rw [←pow_mul, mul_comm a 17, pow_mul] at h
  change ((2:ZMod 131071)^17)^a = (-1)^17 at h
  rw [show (2:ZMod 131071)^17 = 1 by decide, one_pow] at h
  exact (by decide : (1:ZMod 131071) ≠ (-1)^17) h

lemma source131071 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (h131 : 131071 ∣ n) (h131sq : ¬ 131071^2 ∣ n) :
    ∃ t ∈ n.primeFactors.erase 2, 131071 ∣ 1+t^n.factorization t := by
  have hp : Nat.Prime 131071 := by norm_num
  have hb := source_budget hn h2 hp (by norm_num)
  have hnon : 0<n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hf : n.factorization 131071=1 := force_simple hn hp h131 h131sq
  have hz : (2^padicValNat 2 n+1).factorization 131071=0 :=
    Nat.factorization_eq_zero_of_not_dvd (no_binary_131071 _)
  rw [hf,hz,zero_add] at hb
  by_contra! hno
  have hzero : (∑ t ∈ n.primeFactors.erase 2, (1+t^n.factorization t).factorization 131071)=0 := by
    apply Finset.sum_eq_zero
    intro t ht
    exact Nat.factorization_eq_zero_of_not_dvd (by
      simpa [add_comm] using hno t ht)
  omega


lemma donor_outside_chain {n r q p t : ℕ}
    (ht : t ∈ n.primeFactors.erase 2)
    (htd : 131071 ∣ 1+t^n.factorization t)
    (hrp : r.Prime) (hqp : q.Prime)
    (her : n.factorization r=1) (heq : n.factorization q=1)
    (hep : n.factorization p=1)
    (hrne : r ≠ 131071) (hqne : q ≠ 131071)
    (hqr : q+1=2*r) (hpq : p+1=2*q)
    (hno : ¬131071 ∣ r+1) : t≠r ∧ t≠q ∧ t≠p := by
  have h131prime : Nat.Prime 131071 := by norm_num
  have hne2 : ¬131071 ∣ 2 := by norm_num
  constructor
  · intro ht_eq
    subst t
    apply hno
    simpa [her,add_comm] using htd
  constructor
  · intro ht_eq
    subst t
    have hh : 131071 ∣ q+1 := by simpa [heq,add_comm] using htd
    have hdiv : 131071 ∣ r := by
      have hq : 131071 ∣ 2*r := by rw [←hqr]; exact hh
      exact (h131prime.dvd_mul.mp hq).resolve_left hne2
    exact hrne ((Nat.prime_dvd_prime_iff_eq h131prime hrp).mp hdiv).symm
  · intro ht_eq
    subst t
    have hh : 131071 ∣ p+1 := by simpa [hep,add_comm] using htd
    have hdiv : 131071 ∣ q := by
      have hq : 131071 ∣ 2*q := by rw [←hpq]; exact hh
      exact (h131prime.dvd_mul.mp hq).resolve_left hne2
    exact hqne ((Nat.prime_dvd_prime_iff_eq h131prime hqp).mp hdiv).symm

end LTS1052S4F

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    (∃ r q p : ℕ,
      (r.Prime ∧ n.factorization r = 1 ∧ 49999 ≤ r ∧ r ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (q.Prime ∧ n.factorization q = 1 ∧ 49999 ≤ q ∧ q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (p.Prime ∧ n.factorization p = 1 ∧ 49999 ≤ p ∧ p ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      q + 1 = 2 * r ∧ p + 1 = 2 * q ∧ 131071 ∣ r+1 ∧ 203160049 ≤ r) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    (∃ r q p : ℕ,
      (r.Prime ∧ n.factorization r = 1 ∧ 49999 ≤ r ∧ r ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (q.Prime ∧ n.factorization q = 1 ∧ 49999 ≤ q ∧ q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (p.Prime ∧ n.factorization p = 1 ∧ 49999 ≤ p ∧ p ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      q + 1 = 2 * r ∧ p + 1 = 2 * q ∧ ¬131071 ∣ r+1 ∧
        (∃ t ∈ n.primeFactors.erase 2,
          131071 ∣ 1+t^n.factorization t ∧ t≠r ∧ t≠q ∧ t≠p)) →
    padicValNat 2 n ≤ A

open LTS1052S4F

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩
  refine ⟨max A1 A2, fun n hn hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64ne
      h31 h223 h607 h3967 h48 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n
      hsome hlist hchain => ?_⟩
  obtain ⟨r,q,p,⟨hrp,her,hrlow,hrnone⟩,⟨hqp,heq,hqlow,hqnone⟩,
    ⟨hpp,hep,hplow,hpnone⟩,hqr,hpq⟩ := hchain
  by_cases hr131 : 131071 ∣ r+1
  · have hrfloor := chain_donor_floor hrp hqp hpp hrlow hr131 hqr hpq
    exact (hA1 n hn hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64ne
      h31 h223 h607 h3967 h48 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n
      hsome hlist
      ⟨r,q,p,⟨hrp,her,hrlow,hrnone⟩,⟨hqp,heq,hqlow,hqnone⟩,
        ⟨hpp,hep,hplow,hpnone⟩,hqr,hpq,hr131,hrfloor⟩).trans (le_max_left _ _)
  · have h2 : 2 ∣ n := by
      have hpd : 2^1 ∣ 2^padicValNat 2 n := Nat.pow_dvd_pow 2 ((by decide : 1 ≤ 48).trans h48)
      simpa using hpd.trans (pow_padicValNat_dvd (p:=2) (n:=n))
    obtain ⟨t,ht,htd⟩ := source131071 hn h2 h131 h131n
    have hrne : r≠131071 := by
      intro hh
      subst r
      exact hrnone (by decide)
    have hqne : q≠131071 := by
      intro hh
      subst q
      exact hqnone (by decide)
    have hdis := donor_outside_chain ht htd hrp hqp her heq hep hrne hqne hqr hpq hr131
    exact (hA2 n hn hnsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64ne
      h31 h223 h607 h3967 h48 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n
      hsome hlist
      ⟨r,q,p,⟨hrp,her,hrlow,hrnone⟩,⟨hqp,heq,hqlow,hqnone⟩,
        ⟨hpp,hep,hplow,hpnone⟩,hqr,hpq,hr131,
        ⟨t,ht,htd,hdis.1,hdis.2.1,hdis.2.2⟩⟩).trans (le_max_right _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R2_H1_R1
