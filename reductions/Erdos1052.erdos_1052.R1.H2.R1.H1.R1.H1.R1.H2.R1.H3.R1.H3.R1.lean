import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-!
The factors 2851 and 101917 of 3^19+1 force ten simple primes via
the prime divisors of their successive p+1 factors. Strip all ten. For a positive multiple
a of 2^20, every prime divisor of 2^a+1 is 1 modulo 2^21, and some such
prime q is 2 modulo 3. Remove q from both sides of the balance. If q+1
consumes just one factor of 3, thirteen remain. Otherwise at most twelve remain.
Only the count of residual primes that are 1 modulo 3 needs bounding.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∃ B : ℕ, ∀ (b q : ℕ) (T : Finset ℕ),
    1048576 ∣ b+22 → q.Prime → 2097152 ∣ q-1 → q % 3 = 2 → q ∣ 2^(b+22)+1 →
    (∀ p ∈ T, p.Prime ∧ p ∉ ({2, 3, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917, q} : Finset ℕ)) →
    (q+1).factorization 3 = 1 → (∑ p ∈ T, (p+1).factorization 3) = 13 →
    ((2^(b+22)+1)/q) * (q+1) * (∏ p ∈ T, (p+1)) = 2^b * 4782969 * (∏ p ∈ T, p) →
    (T.filter (fun p => p % 3 = 1)).card ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ (b q : ℕ) (T : Finset ℕ),
    1048576 ∣ b+22 → q.Prime → 2097152 ∣ q-1 → q % 3 = 2 → q ∣ 2^(b+22)+1 →
    (∀ p ∈ T, p.Prime ∧ p ∉ ({2, 3, 5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917, q} : Finset ℕ)) →
    2 ≤ (q+1).factorization 3 → (q+1).factorization 3 + (∑ p ∈ T, (p+1).factorization 3) = 14 →
    ((2^(b+22)+1)/q) * (q+1) * (∏ p ∈ T, (p+1)) = 2^b * 4782969 * (∏ p ∈ T, p) →
    (T.filter (fun p => p % 3 = 1)).card ≤ B

theorem strip_chains {a c K D : ℕ} {P S : Finset ℕ} (hS : S ⊆ P)
    (hL : (1 + 3^19) * (∏ p ∈ S, (p+1)) = 2^c * D * 2)
    (hR : 3^19 * (∏ p ∈ S, p) = K * D) (hD : 0 < D)
    (E : (2^a+1) * (1+3^19) * (∏ p ∈ P, (p+1)) = 2^(a+1) * 3^19 * (∏ p ∈ P, p)) :
    2^c * (2^a+1) * (∏ p ∈ P \ S, (p+1)) = 2^a * K * (∏ p ∈ P \ S, p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hS,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hS, pow_succ (2:ℕ) a] at E
  apply Nat.eq_of_mul_eq_mul_right (show 0 < D * 2 by positivity)
  calc
    _ = (2^a+1) * ((1+3^19) * (∏ p ∈ S, (p+1))) * (∏ p ∈ P \ S, (p+1)) := by rw [hL]; ring
    _ = 2^a * 2 * (3^19 * (∏ p ∈ S, p)) * (∏ p ∈ P \ S, p) := by linear_combination E
    _ = _ := by rw [hR]; ring

theorem collapse {b c F e : ℕ} {Q : Finset ℕ} (hF : 0 < F) (hd : F ∣ 2^(b+c)+1)
    (E : 2^c * (2^(b+c)+1) * (∏ p ∈ Q, (p+1)) =
      2^(b+c) * (F * 3^e) * (∏ p ∈ Q, p)) :
    ((2^(b+c)+1) / F) * (∏ p ∈ Q, (p+1)) = 2^b * 3^e * (∏ p ∈ Q, p) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^c * F by positivity)
  calc
    _ = 2^c * (F * ((2^(b+c)+1) / F)) * (∏ p ∈ Q, (p+1)) := by ring
    _ = _ := by rw [Nat.mul_div_cancel' hd, E, pow_add]; ring

theorem three_budget {b c F e : ℕ} {Q : Finset ℕ} (ha : Even (b+c))
    (hd : F ∣ 2^(b+c)+1) (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 3)
    (E : ((2^(b+c)+1) / F) * (∏ p ∈ Q, (p+1)) = 2^b * 3^e * (∏ p ∈ Q, p)) :
    (∑ p ∈ Q, (p+1).factorization 3) = e := by
  have hN : ¬ 3 ∣ 2^(b+c)+1 := by
    obtain ⟨t, ht⟩ := ha
    have h4 : Nat.ModEq 3 4 1 := by decide
    have h := h4.pow t
    change 4^t % 3 = 1^t % 3 at h
    simp only [one_pow] at h
    rw [ht, ← two_mul, pow_mul]
    change ¬ 3 ∣ 4^t + 1
    omega
  have hc : ¬ 3 ∣ (2^(b+c)+1)/F := fun h => hN (h.trans (Nat.div_dvd_of_dvd hd))
  have hz : (2^(b+c)+1)/F ≠ 0 := fun h => hc (h ▸ dvd_zero 3)
  have V : 0 < ∏ p ∈ Q, p := Finset.prod_pos (fun p hp => (hQ p hp).1.pos)
  have U := Finset.prod_pos (s := Q) (f := fun p : ℕ => p+1) (fun p _ => Nat.succ_pos p)
  have w := congrArg (fun x : ℕ => x.factorization 3) E
  change (((2^(b+c)+1)/F) * (∏ p ∈ Q, (p+1))).factorization 3 =
    (2^b * 3^e * (∏ p ∈ Q, p)).factorization 3 at w
  rw [Nat.factorization_mul hz U.ne', Nat.factorization_mul (a := 2^b * 3^e) (by positivity) V.ne',
      Nat.factorization_mul (a := 2^b) (b := 3^e) (by positivity) (by positivity)] at w
  have z : (∏ p ∈ Q, p).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (hQ p hp).1.ne_zero)]
    exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd
      (fun h => (hQ p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp).1).mp h).symm)
  simpa only [Finsupp.add_apply, z, Nat.factorization_pow_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd hc, Nat.factorization_prod_apply (g := fun p : ℕ => p+1)
      (fun p _ => Nat.succ_ne_zero p), Nat.factorization_eq_zero_of_not_dvd
      (show ¬ 3 ∣ 2^b from fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)),
    zero_add, add_zero] using w

theorem card_from_budget {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 3) :
    Q.card ≤ (Q.filter (fun p => p % 3 = 1)).card + ∑ p ∈ Q, (p+1).factorization 3 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hp ih =>
    have h := hQ p (Finset.mem_insert_self p Q)
    have hi := ih (fun q hq => hQ q (Finset.mem_insert_of_mem hq))
    have hn : p ∉ Q.filter (fun q => q % 3 = 1) := fun hh => hp (Finset.mem_filter.mp hh).1
    by_cases h1 : p % 3 = 1
    · simp [Finset.filter_insert, hp, h1, hn] at *
      omega
    · have hz : ¬ 3 ∣ p := fun hd => h.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h.1).mp hd).symm
      have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p)
        (show 3 ∣ p+1 by omega)
      simp [Finset.filter_insert, hp, h1] at *
      omega

theorem bound_of_card (K : ℕ) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ K → padicValNat 2 n ≤ A := by
  have hf := (Set.finite_Iic K).biUnion (fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n h hk => hA ?_⟩
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨h, rfl⟩, rfl⟩

theorem large_root {a q : ℕ} (ha : 1048576 ∣ a) (ha0 : 0 < a) (hq : q.Prime)
    (hd : q ∣ 2^a+1) : 2097152 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 ha0.ne')).mp hd) (by decide)
  have hn : (2 : ZMod q) ≠ 0 := by
    intro h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  obtain ⟨t, rfl⟩ := ha
  let x := (2 : ZMod q)^t
  have hminus : x ^ 2^20 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at h
    dsimp [x]
    rw [← pow_mul, mul_comm t]
    exact eq_neg_of_add_eq_zero_left h
  have hnot : x ^ 2^20 ≠ 1 := by
    rw [hminus]
    intro he
    apply hn
    linear_combination (-1 : ZMod q) * he
  have hfin : x ^ 2^(20+1) = 1 := by rw [pow_succ, pow_mul, hminus]; norm_num
  have hord := orderOf_eq_prime_pow hnot hfin
  change 2^(20+1) ∣ q-1
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero t hn)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
  obtain ⟨A, hA⟩ := bound_of_card (max B₁ B₂ + 27)
  refine ⟨A, fun n h hiff he ha => ?_⟩
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  change a ≤ _
  have hn0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩)
    (by norm_num) hsimple
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1) * (1+3^19) * (∏ p ∈ P, (p+1)) = 2^(a+1) * 3^19 * (∏ p ∈ P, p) at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^19 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨nextPrime, rootPrime, _, _, _, _, fixedPrime, _⟩ := facts hP hK E
  have g2851 : 2851 ∈ P := fixedPrime 2851 (by norm_num) (by decide) (by decide) (by decide)
  have g101917 : 101917 ∈ P := fixedPrime 101917 (by norm_num) (by decide) (by decide) (by decide)
  have g23 : 23 ∈ P := nextPrime 23 (by norm_num) (by decide) (by decide) 2851 g2851 (by decide)
  have g31 : 31 ∈ P := nextPrime 31 (by norm_num) (by decide) (by decide) 2851 g2851 (by decide)
  have g131 : 131 ∈ P := nextPrime 131 (by norm_num) (by decide) (by decide) 101917 g101917 (by decide)
  have g389 : 389 ∈ P := nextPrime 389 (by norm_num) (by decide) (by decide) 101917 g101917 (by decide)
  have g11 : 11 ∈ P := nextPrime 11 (by norm_num) (by decide) (by decide) 131 g131 (by decide)
  have g5 : 5 ∈ P := nextPrime 5 (by norm_num) (by decide) (by decide) 389 g389 (by decide)
  have g13 : 13 ∈ P := nextPrime 13 (by norm_num) (by decide) (by decide) 389 g389 (by decide)
  have g7 : 7 ∈ P := nextPrime 7 (by norm_num) (by decide) (by decide) 13 g13 (by decide)
  have good {S : Finset ℕ} {p : ℕ} (hp : p ∈ P \ S) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    have hpP := (Finset.mem_sdiff.mp hp).1
    exact ⟨(hP p hpP).1, (hP p hpP).2, by simpa using (Finset.mem_filter.mp hpP).2⟩
  change a % 1048576 = 0 at ha
  replace ha : 1048576 ∣ a := Nat.dvd_of_mod_eq_zero ha
  by_cases ha0 : a = 0
  · simp [ha0]
  have hlo : 22 ≤ a := by omega
  have hev : Even a := Nat.even_iff.mpr (by omega)
  have hmod : (2^a+1) % 3 = 2 := by
    obtain ⟨t, ht⟩ := hev
    rw [ht, ← two_mul, pow_mul]
    have h4 : Nat.ModEq 3 4 1 := by decide
    have hpow := h4.pow t
    change 4^t % 3 = 1^t % 3 at hpow
    simp only [one_pow] at hpow
    change (4^t+1) % 3 = 2
    omega
  obtain ⟨q, hq, hd, hq3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ hmod
  have hr := large_root ha (by omega) hq hd
  have hqmin := hq.two_le
  have hlarge : 101917 < q := by omega
  have gq := rootPrime q hq (by omega) (by simp; omega) hd
  let S : Finset ℕ := {5,7,11,13,23,31,131,389,2851,101917}
  let Q := P \ S
  let T := Q.erase q
  have hS : S ⊆ P := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hqQ : q ∈ Q := Finset.mem_sdiff.mpr ⟨gq, by simp [S]; omega⟩
  have hQT : insert q T = Q := Finset.insert_erase hqQ
  have hqT : q ∉ T := Finset.notMem_erase _ _
  have goodT {p : ℕ} (hp : p ∈ T) : p.Prime ∧ p ∉ ({2,3,5,7,11,13,23,31,131,389,2851,101917,q} : Finset ℕ) := by
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    obtain ⟨hpr, hn2, hn3⟩ := good hm
    have hs := (Finset.mem_sdiff.mp hm).2
    exact ⟨hpr, by simpa [S, hn2, hn3, hne] using hs⟩
  let b := a-22
  have hab : b+22 = a := by dsimp [b]; omega
  have E' := strip_chains (c := 22) (K := 1 * 3^14) (D := 12839988387786258834135) hS
    (by decide) (by decide) (by decide) E
  rw [← hab] at E' hd ha hev
  have eq₀ := collapse (by decide : 0 < 1) (one_dvd _) E'
  simp only [Nat.div_one] at eq₀
  have weight := three_budget (F := 1) hev (one_dvd _) (Q := Q)
    (fun _ hp => ⟨(good hp).1, (good hp).2.2⟩) (by simpa only [Nat.div_one] using eq₀)
  change (2^(b+22)+1) * (∏ p ∈ Q, (p+1)) = 2^b * 4782969 * (∏ p ∈ Q, p) at eq₀
  rw [← hQT, Finset.prod_insert hqT, Finset.prod_insert hqT] at eq₀
  have eq : ((2^(b+22)+1)/q) * (q+1) * (∏ p ∈ T, (p+1)) = 2^b * 4782969 * (∏ p ∈ T, p) := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = (q * ((2^(b+22)+1)/q)) * ((q+1) * (∏ p ∈ T, (p+1))) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hd, eq₀]; ring
  rw [← hQT, Finset.sum_insert hqT] at weight
  have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) (show 3 ∣ q+1 by omega)
  change 0 < (q+1).factorization 3 at hv
  have hc : (T.filter (fun p => p % 3 = 1)).card ≤ max B₁ B₂ := by
    by_cases hv1 : (q+1).factorization 3 = 1
    · exact (h₁ b q T ha hq hr hq3 hd (fun _ hp => goodT hp) hv1 (by omega) eq).trans (le_max_left _ _)
    · exact (h₂ b q T ha hq hr hq3 hd (fun _ hp => goodT hp) (by omega) weight eq).trans (le_max_right _ _)
  have ht := card_from_budget (Q := T) (fun p hp => by
    obtain ⟨hp', hn⟩ := goodT hp
    exact ⟨hp', by intro h; simp [h] at hn⟩)
  have sub : n.primeFactors ⊆ ({q,2,3,5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ) ∪ T := by
    intro p hp
    by_cases hm : p ∈ ({q,2,3,5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ)
    · exact Finset.mem_union_left _ hm
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      push Not at hm
      simp [T, Q, P, S, hp, hm]
  have hsize : ({q,2,3,5,7,11,13,23,31,131,389,2851,101917} : Finset ℕ).card ≤ 13 := by
    exact (Finset.card_insert_le _ _).trans (by decide)
  have hcN := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  apply hA n h
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
