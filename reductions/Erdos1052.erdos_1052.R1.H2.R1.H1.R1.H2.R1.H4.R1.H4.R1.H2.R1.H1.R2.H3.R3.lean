import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2
import Mathlib

/-!
Erdős 1052, repeated prime 19. A uniform bound for the exponent of 2 reduces
to three possible simple-prime configurations. The 13-present branch has
only two surviving suppliers, 1663 and 3301. The latter also forces 2887.

The balance, forest and leaf machinery comes from the accepted reductions
by @adammcarter and @aroth01. The small-prime proof pattern also builds on
RGerhardt-Pressmind's SeventeenSmall (note 209116).
-/
-- Credit: @ANaka

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3

namespace SmallLeaves

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem zleaves_outside2 {z s s2 : ℕ} {Q : Finset ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → (2 ^ k * z - 1).Prime → 2 ^ k * z - 1 ∈ Q)
    (hs2 : ∀ k : ℕ, 1 ≤ k → k ≤ s2 → ¬ (2 ^ k * z ^ 2 - 1).Prime) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => x ∉ Q),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
        ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
          (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩
      rcases hzo with ⟨v, hv⟩
      omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [pow_zero, mul_one] at hkj
      rw [hkj] at hxz
      exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hu2 : 3 ≤ 2 ^ s2 * z ^ 2 :=
    le_trans (le_trans (by omega : 3 ≤ z) (Nat.le_self_pow (by norm_num) z))
      (Nat.le_mul_of_pos_left (z ^ 2) (pow_pos (by norm_num) s2))
  have key : ∀ T : Finset ℕ,
      (∀ x ∈ T, x ∈ L ∧ x ∉ Q ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j) →
      ∏ x ∈ T, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3)) *
          ((((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2)) *
            (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2))) := by
    intro T hT
    have hA : ∏ x ∈ T.filter (fun x => z ^ 3 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        (z : ℚ) ^ 3 / ((z : ℚ) ^ 3 - 3) :=
      zleaf_bound (z := z) (by omega) 3 (by norm_num) _ (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, -, k, j, hk, hj, hkj⟩ := hT x hx1
        refine ⟨k, j, hk, ?_, hkj⟩
        by_contra hj3
        have hj2 : j ≤ 2 := by omega
        have h3 : z ^ 3 = z ^ j * z ^ (3 - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hkj, h3, mul_comm (2 ^ k)] at hzz
        have hd : z ^ (3 - j) ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_left (pow_pos hz.pos j) hzz
        exact hzpow k (dvd_trans (dvd_pow_self z (by omega)) hd))
    have hB2 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) / (((2 ^ s2 * z ^ 2 : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s2 * z ^ 2) hu2 _ (fun x hx => by
        obtain ⟨hx1, hz2⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx2, hz3⟩ := Finset.mem_filter.mp hx1
        obtain ⟨hxL, -, k, j, hk, hj, hkj⟩ := hT x hx2
        have h1 : 2 ≤ j := by
          by_contra hlt
          have hj1 : j = 1 := by omega
          subst hj1
          rw [hkj, pow_one, pow_two] at hz2
          exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hz2)
        have h2 : j ≤ 2 := by
          by_contra hgt
          apply hz3
          rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        have hj2 : j = 2 := by omega
        rw [hj2] at hkj
        have hks : s2 < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z ^ 2 - 1 := by omega
          exact hs2 k hk (by omega) (hx' ▸ (hLp x hxL).1)
        refine ⟨k - s2, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]
        congr 2
        omega)
    have hB1 : ∏ x ∈ (T.filter (fun x => ¬ z ^ 3 ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
        (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
          ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
      fiber_bound (u := 2 ^ s * z)
        (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
        (fun x hx => by
          obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
          obtain ⟨hx2, -⟩ := Finset.mem_filter.mp hx1
          obtain ⟨hxL, hxq, k, j, hk, hj, hkj⟩ := hT x hx2
          have hj1 : j = 1 := by
            by_contra hne
            apply hzz
            rw [hkj]
            exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
          rw [hj1, pow_one] at hkj
          have hks : s < k := by
            by_contra hle
            have hx' : x = 2 ^ k * z - 1 := by omega
            apply hxq
            rw [hx']
            exact hs k hk (by omega) (hx' ▸ (hLp x hxL).1)
          refine ⟨k - s, by omega, ?_⟩
          rw [hkj, ← mul_assoc, ← pow_add]
          congr 2
          omega)
    have hn : ∀ S : Finset ℕ, S ⊆ T → (0 : ℚ) ≤ ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      fun S hS => Finset.prod_nonneg fun x hx => hB0 x (hT x (hS hx)).1
    have h125 : (125 : ℚ) ≤ (z : ℚ) ^ 3 := by
      have h' : 125 ≤ z ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hz5 3)
      exact_mod_cast h'
    have hu2q : (3 : ℚ) ≤ ((2 ^ s2 * z ^ 2 : ℕ) : ℚ) := by exact_mod_cast hu2
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun x => z ^ 3 ∣ x + 1),
      ← Finset.prod_filter_mul_prod_filter_not (T.filter (fun x => ¬ z ^ 3 ∣ x + 1))
        (fun x => z ^ 2 ∣ x + 1)]
    refine mul_le_mul hA (mul_le_mul hB2 hB1 ?_ ?_) ?_ ?_
    · exact hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    · exact div_nonneg (by positivity) (by linarith)
    · exact mul_nonneg
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
        (hn _ (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1))
    · exact div_nonneg (by positivity) (by linarith)
  exact key _ (fun x hx =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2,
      hform x (Finset.mem_filter.mp hx).1⟩)

end SmallLeaves

namespace Nineteen

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem thirteen_binary_iff {a : ℕ} (ha : a % 4 = 2) :
    13 ∣ 2^a+1 ↔ 3 ∣ a := by
  have aux : 2^a % 13 = 2^(a%12) % 13 := by
    conv_lhs => rw [← Nat.mod_add_div a 12, pow_add, pow_mul,
      Nat.mul_mod, Nat.pow_mod (2^12)]
    norm_num
  have h4 : (a%12)%4=2 := by simpa [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12)] using ha
  have h3 : a%3=(a%12)%3 := by omega
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, aux, h3]
  have hlt := Nat.mod_lt a (by decide : 0 < 12)
  interval_cases h : a%12 <;> simp_all

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem thirteen_not_fourth {b e : ℕ} (he : 4 ∣ e) : ¬ 13 ∣ b^e+1 := by
  obtain ⟨k,rfl⟩ := he
  intro hd
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hh
  rw [mul_comm 4 k, pow_mul] at hh
  exact (show ∀ x : ZMod 13, x^4+1 ≠ 0 by decide) _ hh

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem thirteen_budget {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : a%4=2) (he : 4 ∣ e)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) :
    (3 ∣ a → 13 ∈ P ∧ ∀ q ∈ P, ¬ 13 ∣ q+1) ∧
    (¬ 3 ∣ a → 13 ∈ P → ∃! q, q ∈ P ∧ 13 ∣ q+1) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,seed,unique,noParent,_,_,_,_⟩ := facts hp hK bal
  constructor
  · intro h3
    have hd := (thirteen_binary_iff ha).mpr h3
    exact ⟨seed 13 (by decide) (by decide) (by decide) hd,
      noParent 13 (by decide) (by decide) (by decide) hd⟩
  · intro h3 h13
    have hd := (Finset.dvd_prod_of_mem (fun p : ℕ => p) h13).mul_left (2^(a+1)*19^e)
    rw [← bal] at hd
    have prime : Nat.Prime 13 := by decide
    rcases prime.dvd_mul.mp hd with hd | hd
    · rcases prime.dvd_mul.mp hd with hd | hd
      · exact (h3 ((thirteen_binary_iff ha).mp hd)).elim
      · exact (thirteen_not_fourth he (add_comm 1 (19^e) ▸ hd)).elim
    obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp hd
    refine ⟨q,⟨hq,hdiv⟩,?_⟩
    intro r hr
    exact unique 13 prime (by decide) (by decide) r hr.1 q hq hr.2 hdiv

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem thirteen_excludes {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : a%4=2) (h13 : 13 ∈ P)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) :
    7 ∈ P ∧ 31 ∉ P ∧ 37 ∉ P := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,_,_,_,_,_,_,_⟩ := facts hp hK bal
  obtain ⟨h3,h5,_,_⟩ := setup5 hp (by decide) (by decide) bal ha
  have h7 := child 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  refine ⟨h7,?_,?_⟩
  · intro h31
    apply lower_kill hp (by decide) bal (S := {3,5,7,13,31})
    · intro p h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
    · norm_num
  · intro h37
    apply lower_kill hp (by decide) bal (S := {3,5,7,13,37})
    · intro p h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> assumption
    · norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma mod_three_one {q : ℕ} (h : ¬ 3 ∣ q) (h' : ¬ 3 ∣ q+1) : q%3=1 := by omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma mod_thirteen_pred {q : ℕ} (h : 13 ∣ q+1) : q%13=12 := by omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma crt13 {q : ℕ} (h2 : q%2=1) (h3 : q%3=1) (h13 : q%13=12) : q%78=25 := by
  have finite : ∀ t : Fin 78, t.val%2=1 → t.val%3=1 → t.val%13=12 → t.val=25 := by decide
  apply finite ⟨q%78, Nat.mod_lt _ (by decide)⟩
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 78)] using h2
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 78)] using h3
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 13 ∣ 78)] using h13

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem small_absent {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : a%4=2)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) :
    ∀ r ∈ ({11,17,41,43,59,67,79,97,109} : Finset ℕ), r ∉ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,_,_,_,_,square,_,_⟩ := facts hp hK bal
  obtain ⟨_,_,no5,only5⟩ := setup5 hp (by decide) (by decide) bal ha
  have no11 : 11 ∉ P := by intro h; have := only5 11 h (by decide); omega
  have no17 : 17 ∉ P := by intro h; have := only5 17 h (by decide); omega
  have no41 : 41 ∉ P := by intro h; have := only5 41 h (by decide); omega
  have no43 : 43 ∉ P := fun h => no11 (child 11 (by decide) (by decide) (by decide) 43 h (by decide))
  have no59 : 59 ∉ P := by intro h; have := only5 59 h (by decide); omega
  have no67 : 67 ∉ P := fun h => no17 (child 17 (by decide) (by decide) (by decide) 67 h (by decide))
  have no79 : 79 ∉ P := fun h => no5 79 h (by decide)
  have no97 : 97 ∉ P := fun h => square 7 (by decide) (by decide) (by decide) 97 h (by decide)
  have no109 : 109 ∉ P := fun h => no5 109 h (by decide)
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem thirteen_supplier_size {a e q : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : a%4=2) (h13 : 13 ∈ P)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p)
    (hq : q ∈ P) (hd : 13 ∣ q+1) :
    q%78=25 ∧ (q=103 ∨ q=1663 ∨ 3301 ≤ q) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts hp hK bal
  obtain ⟨_,_,no5,only5⟩ := setup5 hp (by decide) (by decide) bal ha
  have prime := (hp q hq).1
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (hp q hq).2)
  have no3 : ¬ 3 ∣ q := by
    intro hh
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hh
    omega
  have no3' : ¬ 3 ∣ q+1 := by intro hh; have := only5 q hq hh; omega
  have hmod3 := mod_three_one no3 no3'
  have hmod13 := mod_thirteen_pred hd
  have res := crt13 odd hmod3 hmod13
  refine ⟨res,?_⟩
  by_contra! bad
  have no7 : ¬ 7 ∣ q+1 := by
    intro hh
    have := unique 7 (by decide) (by decide) (by decide) q hq 13 h13 hh (by decide)
    omega
  have no169 := square 13 (by decide) (by decide) (by decide) q hq
  have no103 : ¬ 103 ∣ q+1 := by
    intro hh
    have h103 := child 103 (by decide) (by decide) (by decide) q hq hh
    exact bad.1 (unique 13 (by decide) (by decide) (by decide) q hq 103 h103 hd (by decide))
  have absent := small_absent hp ha bal
  have noChild : ∀ r ∈ ({11,17,41,43,59,67,79,97,109} : Finset ℕ), ¬ r ∣ q+1 := by
    intro r hr hh
    have hpr : r.Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr2 : r ≠ 2 := by intro hh; subst r; norm_num at hr
    have hr19 : r ∉ ({19} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; intro hh; subst r; norm_num at hr
    exact absent r hr (child r hpr hr2 hr19 q hq hh)
  have cases' : q=181 ∨ q=727 ∨ q=1039 ∨ q=1429 ∨ q=103 ∨ q=337 ∨ q=571 ∨ q=883 ∨ q=1117 ∨ q=1663 ∨ q=1741 ∨
      q=2053 ∨ q=2131 ∨ q=2287 ∨ q=2521 ∨ q=2677 ∨ q=2833 ∨ q=3067 := by
    let k := q/78
    have eq : q=78*k+25 := by dsimp [k]; omega
    have hk : k<42 := by omega
    have cert : ∀ t : Fin 42, (78*t.val+25).Prime →
      78*t.val+25 ∈ ({181,727,1039,1429,103,337,571,883,1117,1663,1741,2053,2131,2287,2521,2677,2833,3067} : Finset ℕ) := by
      intro t ht
      fin_cases t <;> norm_num at *
    have hh := cert ⟨k,hk⟩ (eq ▸ prime)
    change 78*k+25 ∈ _ at hh
    rw [← eq] at hh
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hh
  rcases cases' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact bad.1 rfl
    | exact bad.2.1 rfl
    | exact no5 _ hq (by decide)
    | exact no7 (by decide)
    | exact no169 (by decide)
    | exact no103 (by decide)
    | exact noChild 11 (by decide) (by decide)
    | exact noChild 17 (by decide) (by decide)
    | exact noChild 41 (by decide) (by decide)
    | exact noChild 43 (by decide) (by decide)
    | exact noChild 59 (by decide) (by decide)
    | exact noChild 67 (by decide) (by decide)
    | exact noChild 79 (by decide) (by decide)
    | exact noChild 97 (by decide) (by decide)
    | exact noChild 109 (by decide) (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem exclusions103 {a e : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ha : a%4=2) (h13 : 13 ∈ P) (h103 : 103 ∈ P)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) :
    127 ∉ P ∧ 151 ∉ P := by
  classical
  obtain ⟨h3,h5,_,_⟩ := setup5 hp (by decide) (by decide) bal ha
  have h7 := (thirteen_excludes hp ha h13 bal).1
  constructor
  · intro h127
    apply lower_kill hp (by decide) bal (S := {3,5,7,13,103,127})
    · intro p h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · norm_num
  · intro h151
    apply lower_kill hp (by decide) bal (S := {3,5,7,13,103,151})
    · intro p h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · norm_num

end Nineteen

namespace NineteenLeaves

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (fiber_bound zleaf_bound two_pow_mul_pow_of_odd_primes_eq)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem weighted_fiber {u s : ℕ} (hu : 3 ≤ 2^s*u) (Q S : Finset ℕ) (β : ℕ → ℚ)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q+1 = 2^k*u)
    (hsmall : ∀ q ∈ Q, ∀ k, 1 ≤ k → k ≤ s → q+1 = 2^k*u → q ∈ S)
    (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (hS : ∀ q ∈ S, 1 ≤ β q) :
    ∏ q ∈ Q, β q ≤ (∏ q ∈ S, β q) *
      ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2) := by
  classical
  have hhead : ∏ q ∈ Q.filter (fun q => q ∈ S), β q ≤ ∏ q ∈ S, β q :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
      (fun q hq _ => hS q hq)
  have htail := fiber_bound hu (Q.filter (fun q => q ∉ S)) (fun q hq => by
    obtain ⟨hqQ,hqS⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,hk,he⟩ := hQ q hqQ
    have hsk : s < k := by
      by_contra! h
      exact hqS (hsmall q hqQ k hk h he)
    refine ⟨k-s, by omega, ?_⟩
    rw [he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : s ≤ k)])
  have htail' : ∏ q ∈ Q.filter (fun q => q ∉ S), β q ≤
      ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2) :=
    (Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)).trans htail
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun q => q ∈ S)]
  simpa only [mul_div_assoc] using mul_le_mul hhead htail'
    (Finset.prod_nonneg (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1))
    (Finset.prod_nonneg (fun q hq => (zero_le_one.trans (hS q hq))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem split_three {z : ℕ} (hz : 4 ≤ z) (L : Finset ℕ) (β : ℕ → ℚ)
    (hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1 = 2^k*z^j)
    (hβ : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (C : ℕ → ℚ) (hC : ∀ j ∈ ({1,2,3}:Finset ℕ), 1 ≤ C j)
    (hfiber : ∀ j ∈ ({1,2,3}:Finset ℕ), ∀ Q : Finset ℕ, Q ⊆ L →
      (∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q+1 = 2^k*z^j) → ∏ q ∈ Q, β q ≤ C j) :
    ∏ q ∈ L, β q ≤ (C 1*C 2*C 3) * ((z:ℚ)^4/((z:ℚ)^4-3)) := by
  classical
  choose! K J hKJ using hform
  let S := L.filter (fun q => J q < 4)
  have hS : S ⊆ L := Finset.filter_subset _ _
  have hjS : ∀ q ∈ S, J q ∈ ({1,2,3}:Finset ℕ) := by
    intro q hq
    have lo := (hKJ q (hS hq)).2.1
    have hi := (Finset.mem_filter.mp hq).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hhead : ∏ q ∈ S, β q ≤ C 1*C 2*C 3 := by
    rw [← Finset.prod_fiberwise_of_maps_to (g:=J) (t:=({1,2,3}:Finset ℕ)) hjS]
    have h := Finset.prod_le_prod
      (f := fun j => ∏ q ∈ S.filter (fun q => J q = j), β q)
      (g := C)
      (fun j _ => Finset.prod_nonneg (fun q hq => (hβ q (hS (Finset.mem_filter.mp hq).1)).1))
      (fun j hj => hfiber j hj _ (fun q hq => hS (Finset.mem_filter.mp hq).1) (fun q hq => by
        obtain ⟨hqS,he⟩ := Finset.mem_filter.mp hq
        refine ⟨K q, (hKJ q (hS hqS)).1, ?_⟩
        rw [← he]
        exact (hKJ q (hS hqS)).2.2))
    simpa [Finset.prod_insert, mul_assoc] using h
  have htail := zleaf_bound hz 4 (by decide) (L.filter (fun q => ¬ J q < 4))
    (fun q hq => by
      obtain ⟨hqL,hi⟩ := Finset.mem_filter.mp hq
      exact ⟨K q,J q,(hKJ q hqL).1,by omega,(hKJ q hqL).2.2⟩)
  have htail' : ∏ q ∈ L.filter (fun q => ¬ J q < 4), β q ≤
      (z:ℚ)^4/((z:ℚ)^4-3) :=
    (Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
      (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)).trans htail
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => J q < 4)]
  exact mul_le_mul hhead htail'
    (Finset.prod_nonneg (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1))
    (mul_nonneg (mul_nonneg (zero_le_one.trans (hC 1 (by simp)))
      (zero_le_one.trans (hC 2 (by simp)))) (zero_le_one.trans (hC 3 (by simp))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem exact_fiber {u s : ℕ} (hu : 3 ≤ 2^s*u) (Q : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q+1 = 2^k*u)
    (hβ : ∀ q ∈ Q, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (hw : ∀ q, q.Prime → 1 ≤ β q) : ∏ q ∈ Q, β q ≤ (fun (u s : ℕ) (β : ℕ → ℚ) => (((∏ q ∈ (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)) : ℚ)) u s β := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  let bound (u s : ℕ) (β : ℕ → ℚ) : ℚ :=
    (∏ q ∈ heads u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)
  change ∏ q ∈ Q, β q ≤ bound u s β
  refine weighted_fiber hu Q (heads u s) β hQ ?_ hβ ?_
  · intro q hq k hk hks he
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨hk,hks⟩,by omega⟩,hp q hq⟩
  · exact fun q hq => hw q (Finset.mem_filter.mp hq).2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem mersenne (L : Finset ℕ) (β : ℕ → ℚ) (hp : ∀ q ∈ L, q.Prime)
    (hform : ∀ q ∈ L, ∃ k, q+1=2^k)
    (hβ : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (hw : ∀ q, q.Prime → 1 ≤ β q) : ∏ q ∈ L, β q ≤ (fun (u s : ℕ) (β : ℕ → ℚ) => (((∏ q ∈ (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)) : ℚ)) 1 24 β := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  let bound (u s : ℕ) (β : ℕ → ℚ) : ℚ :=
    (∏ q ∈ heads u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)
  change ∏ q ∈ L, β q ≤ bound 1 24 β
  apply exact_fiber (by decide) L β hp _ hβ hw
  intro q hq
  obtain ⟨k,he⟩ := hform q hq
  refine ⟨k,?_,by simpa using he⟩
  by_contra! bad
  have hk : k=0 := by omega
  rw [hk,pow_zero] at he
  have := (hp q hq).two_le
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem nineteen (L : Finset ℕ) (β : ℕ → ℚ)
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hleaf : ∀ q ∈ L, ∀ c, c.Prime → c ≠ 2 → c ∣ q+1 → c=19)
    (hβ : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (hw : ∀ q, q.Prime → 1 ≤ β q)
    (h1 : 1 ≤ (fun (u s : ℕ) (β : ℕ → ℚ) => (((∏ q ∈ (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)) : ℚ)) 19 16 β) (h2 : 1 ≤ (fun (u s : ℕ) (β : ℕ → ℚ) => (((∏ q ∈ (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)) : ℚ)) 361 15 β) (h3 : 1 ≤ (fun (u s : ℕ) (β : ℕ → ℚ) => (((∏ q ∈ (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)) : ℚ)) 6859 8 β) :
    ∏ q ∈ L.filter (fun q => 19 ∣ q+1), β q ≤
      ((fun (u s : ℕ) (β : ℕ → ℚ) => (((∏ q ∈ (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)) : ℚ)) 19 16 β * (fun (u s : ℕ) (β : ℕ → ℚ) => (((∏ q ∈ (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)) : ℚ)) 361 15 β * (fun (u s : ℕ) (β : ℕ → ℚ) => (((∏ q ∈ (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)) : ℚ)) 6859 8 β) * (130321/130318) := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  let bound (u s : ℕ) (β : ℕ → ℚ) : ℚ :=
    (∏ q ∈ heads u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)
  change ∏ q ∈ L.filter (fun q => 19 ∣ q+1), β q ≤
      (bound 19 16 β * bound 361 15 β * bound 6859 8 β) * (130321/130318)
  classical
  let T := L.filter (fun q => 19 ∣ q+1)
  have hTL : T ⊆ L := Finset.filter_subset _ _
  have hform : ∀ q ∈ T, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*19^j := by
    intro q hq
    obtain ⟨k,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=19)
      (by omega) (hleaf q (hTL hq))
    refine ⟨k,j,?_,?_,he⟩
    · by_contra! h
      have hk : k=0 := by omega
      rw [hk,pow_zero,one_mul] at he
      have hodd := Nat.odd_iff.mp ((hLp q (hTL hq)).1.odd_of_ne_two (hLp q (hTL hq)).2)
      have hzodd := Nat.odd_iff.mp (show Odd (19^j) from (show Odd 19 by decide).pow)
      omega
    · by_contra! h
      have hj : j=0 := by omega
      rw [hj,pow_zero,mul_one] at he
      have hd := (Finset.mem_filter.mp hq).2
      rw [he] at hd
      have := (show Nat.Prime 19 by decide).dvd_of_dvd_pow hd
      norm_num at this

  let C : ℕ → ℚ := fun j => if j=1 then bound 19 16 β else if j=2 then bound 361 15 β else bound 6859 8 β
  have hC : ∀ j ∈ ({1,2,3}:Finset ℕ), 1 ≤ C j := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
  have h := split_three (z:=19) (by decide) T β hform
    (fun q hq => hβ q (hTL hq)) C hC (by
      intro j hj Q hQT hQ
      have hp (q) (hq : q ∈ Q) := (hLp q (hTL (hQT hq))).1
      have hb (q) (hq : q ∈ Q) := hβ q (hTL (hQT hq))
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · exact exact_fiber (by decide) Q β hp (by simpa using hQ) hb hw
      · exact exact_fiber (by decide) Q β hp (by norm_num at hQ ⊢; exact hQ) hb hw
      · exact exact_fiber (by decide) Q β hp (by norm_num at hQ ⊢; exact hQ) hb hw)
  norm_num [C] at h ⊢
  exact h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem heads_1 : (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) 1 24 = {3,7,31,127,8191,131071,524287} := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  change heads 1 24 = {3,7,31,127,8191,131071,524287}
  ext x
  constructor
  · intro hx
    obtain ⟨hm,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hm
    obtain ⟨il,ih⟩ := Finset.mem_Icc.mp hi
    subst x
    interval_cases i <;> first | (norm_num at px; done) | norm_num
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨2,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨7,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨13,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨17,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨19,by decide,by norm_num⟩,by norm_num⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem heads_19 : (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) 19 16 = {37,151,607} := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  change heads 19 16 = {37,151,607}
  ext x
  constructor
  · intro hx
    obtain ⟨hm,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hm
    obtain ⟨il,ih⟩ := Finset.mem_Icc.mp hi
    subst x
    interval_cases i <;> first | (norm_num at px; done) | norm_num
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨1,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5,by decide,by norm_num⟩,by norm_num⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem heads_361 : (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) 361 15 = {2887,11551,184831,739327} := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  change heads 361 15 = {2887,11551,184831,739327}
  ext x
  constructor
  · intro hx
    obtain ⟨hm,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hm
    obtain ⟨il,ih⟩ := Finset.mem_Icc.mp hi
    subst x
    interval_cases i <;> first | (norm_num at px; done) | norm_num
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨3,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨5,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨9,by decide,by norm_num⟩,by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨11,by decide,by norm_num⟩,by norm_num⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem heads_6859 : (fun (u s : ℕ) => ((((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime) : Finset ℕ)) 6859 8 = ∅ := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  change heads 6859 8 = ∅
  ext x
  constructor
  · intro hx
    obtain ⟨hm,px⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hm
    obtain ⟨il,ih⟩ := Finset.mem_Icc.mp hi
    subst x
    interval_cases i <;> norm_num at px
  · intro hx
    exact (Finset.notMem_empty x hx).elim

end NineteenLeaves

namespace NineteenSimple13

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h31 : p≠31) (h37 : p≠37) (h127 : p≠127) (h151 : p≠151) :
    1+1/(p:ℚ) ≤ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 6145024/4937177 else
  if p=13 then 768128/705311 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=103 then 4992832/4937177 else
  if p=127 then 1/1 else
  if p=151 then 1/1 else
  if p=607 then 7297216/7276787 else
  if p=823 then 4944824/4937177 else
  if p=1213 then 7285214/7276787 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p ∧ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 6145024/4937177 else
  if p=13 then 768128/705311 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=103 then 4992832/4937177 else
  if p=127 then 1/1 else
  if p=151 then 1/1 else
  if p=607 then 7297216/7276787 else
  if p=823 then 4944824/4937177 else
  if p=1213 then 7285214/7276787 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 6145024/4937177 else
      if p=13 then 768128/705311 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=103 then 4992832/4937177 else
      if p=127 then 1/1 else
      if p=151 then 1/1 else
      if p=607 then 7297216/7276787 else
      if p=823 then 4944824/4937177 else
      if p=1213 then 7285214/7276787 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  change 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1)
  by_cases e3 : p=3
  · subst p
    norm_num [weight]
  by_cases e5 : p=5
  · subst p
    norm_num [weight]
  by_cases e7 : p=7
  · subst p
    norm_num [weight]
  by_cases e13 : p=13
  · subst p
    norm_num [weight]
  by_cases e103 : p=103
  · subst p
    norm_num [weight]
  by_cases e607 : p=607
  · subst p
    norm_num [weight]
  by_cases e823 : p=823
  · subst p
    norm_num [weight]
  by_cases e1213 : p=1213
  · subst p
    norm_num [weight]
  simp only [weight,e3,e5,e7,e13,h31,h37,e103,h127,h151,e607,e823,e1213,ite_false]
  exact ⟨one_add_le_B hp.two_le, le_rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem one_le_weight {p : ℕ} (hp : p.Prime) : 1 ≤ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 6145024/4937177 else
  if p=13 then 768128/705311 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=103 then 4992832/4937177 else
  if p=127 then 1/1 else
  if p=151 then 1/1 else
  if p=607 then 7297216/7276787 else
  if p=823 then 4944824/4937177 else
  if p=1213 then 7285214/7276787 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p := by
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 6145024/4937177 else
      if p=13 then 768128/705311 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=103 then 4992832/4937177 else
      if p=127 then 1/1 else
      if p=151 then 1/1 else
      if p=607 then 7297216/7276787 else
      if p=823 then 4944824/4937177 else
      if p=1213 then 7285214/7276787 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  change 1 ≤ weight p
  by_cases h31 : p=31
  · subst p
    norm_num [weight]
  by_cases h37 : p=37
  · subst p
    norm_num [weight]
  by_cases h127 : p=127
  · subst p
    norm_num [weight]
  by_cases h151 : p=151
  · subst p
    norm_num [weight]
  exact (le_add_of_nonneg_right (by positivity) : (1:ℚ) ≤ 1+1/(p:ℚ)).trans (weight_bounds hp h31 h37 h127 h151).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem no103 {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (he : 4 ≤ e)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) : 103 ∉ P := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  let leafBound (u s : ℕ) (β : ℕ → ℚ) : ℚ :=
    (∏ q ∈ heads u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 6145024/4937177 else
      if p=13 then 768128/705311 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=103 then 4992832/4937177 else
      if p=127 then 1/1 else
      if p=151 then 1/1 else
      if p=607 then 7297216/7276787 else
      if p=823 then 4944824/4937177 else
      if p=1213 then 7285214/7276787 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  classical
  intro h103
  have hz : Nat.Prime 19 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,_,unique,noParent,seedSq,_,_,_⟩ := facts hp hK bal
  obtain ⟨p3,p5,no5,only5⟩ := setup5 hp hz (by decide) bal ha
  have h13 := child 13 (by decide) (by decide) (by decide) 103 h103 (by decide)
  obtain ⟨_,no31,no37⟩ := Nineteen.thirteen_excludes hp ha h13 bal
  obtain ⟨no127,no151⟩ := Nineteen.exclusions103 hp ha h13 h103 bal
  have ha14 : 14 ≤ a := by
    by_contra! hlo
    have cases : a=2 ∨ a=6 ∨ a=10 := by omega
    rcases cases with rfl|rfl|rfl
    · have sub : ({3,5} : Finset ℕ) ⊆ P := by
        intro p hh
        simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl|rfl <;> assumption
      have hl := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
        (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
      norm_num at hl
      have hb := balance_q hp (by positivity) bal
      have hzq : (0 : ℚ) < ((19 ^ e : ℕ) : ℚ) := by positivity
      have hr : (1:ℚ) < ((1 + 19^e : ℕ) : ℚ) / ((19^e : ℕ) : ℚ) := by
        rw [lt_div_iff₀ hzq,Nat.cast_add,Nat.cast_one]
        linarith
      norm_num at hr hb
      have hprod : (0:ℚ) < ∏ p ∈ P, (1+(p:ℚ)⁻¹) := by positivity
      nlinarith only [hl,hb,mul_pos (sub_pos.mpr hr) hprod]
    · exact noParent 13 (by decide) (by decide) (by decide) (by decide) 103 h103 (by decide)
    · exact seedSq 5 (by decide) (by decide) (by decide) (by decide)
  have wb (p) (h : p ∈ P) := weight_bounds (hp p h).1 (fun e => no31 (e ▸ h)) (fun e => no37 (e ▸ h))
    (fun e => no127 (e ▸ h)) (fun e => no151 (e ▸ h))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*weight p ≤ weight c := by
    intro p hpp c hc hd hmin hne
    have prime := (hp p hpp).1
    have hw := (wb p hpp).2
    by_cases h3 : c=3
    · subst c
      have eq := only5 p hpp hd
      subst p
      norm_num [weight]
    by_cases h5 : c=5
    · subst c
      exact (no5 p hpp hd).elim
    by_cases h7 : c=7
    · subst c
      have eq := unique 7 (by decide) (by decide) (by decide) p hpp 13 h13 hd (by decide)
      subst p
      norm_num [weight]
    by_cases h13c : c=13
    · subst c
      have eq := unique 13 (by decide) (by decide) (by decide) p hpp 103 h103 hd (by decide)
      subst p
      norm_num [weight]
    by_cases h31 : c=31
    · exact (no31 (h31 ▸ hc)).elim
    by_cases h37 : c=37
    · exact (no37 (h37 ▸ hc)).elim
    by_cases h127 : c=127
    · exact (no127 (h127 ▸ hc)).elim
    by_cases h151 : c=151
    · exact (no151 (h151 ▸ hc)).elim
    by_cases h103 : c=103
    · subst c
      by_cases big : 2000 ≤ p
      · exact far_step (c:=103) (N:=2000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : p=103*k-1 := by omega
      have kt : k < 20 := by omega
      subst p
      interval_cases k
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · exfalso
        have := hmin 3 (by decide) (by decide) (by decide) (by decide)
        omega
      · norm_num at prime
      · norm_num [weight]
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
    by_cases h607 : c=607
    · subst c
      by_cases big : 4000 ≤ p
      · exact far_step (c:=607) (N:=4000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : p=607*k-1 := by omega
      have kt : k < 7 := by omega
      subst p
      interval_cases k
      · norm_num at prime
      · norm_num at prime
      · norm_num [weight]
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
    by_cases h823 : c=823
    · subst c
      by_cases big : 6000 ≤ p
      · exact far_step (c:=823) (N:=6000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : p=823*k-1 := by omega
      have kt : k < 8 := by omega
      subst p
      interval_cases k
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · exfalso
        have := hmin 3 (by decide) (by decide) (by decide) (by decide)
        omega
      · norm_num at prime
    by_cases h1213 : c=1213
    · subst c
      by_cases big : 6000 ≤ p
      · exact far_step (c:=1213) (N:=6000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : p=1213*k-1 := by omega
      have kt : k < 5 := by omega
      subst p
      interval_cases k
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
      · norm_num at prime
    exact (hne (by simp [weight,h3,h5,h7,h13c,h31,h37,h103,h127,h151,h607,h823,h1213])).elim
  obtain ⟨L,hLP,hL,hm⟩ := master_gen hp hK (by positivity) bal weight wb h4
  have prime (x) (hx : x ∈ L) := (hp x (hLP hx)).1
  have wbL (x) (hx : x∈L) : 0 ≤ weight x ∧ weight x ≤ ((x:ℚ)+1)/((x:ℚ)-1) :=
    ⟨zero_le_one.trans (one_le_weight (prime x hx)), (wb x (hLP hx)).2⟩
  have leaf (x) (hx : x ∈ L) (c) (hpr : c.Prime) (h2 : c ≠ 2) (hd : c ∣ x+1) : c=19 :=
    Finset.mem_singleton.mp (hL x hx c hpr h2 hd)
  have mersenneHead : ((Finset.Icc 1 24).image (fun k : ℕ => 2^k-1)).filter Nat.Prime =
                      {3,7,31,127,8191,131071,524287} := by
    simpa only [Nat.mul_one] using NineteenLeaves.heads_1
  have hM := NineteenLeaves.mersenne (L.filter (fun x => ¬19∣x+1)) weight
    (fun x hx => prime x (Finset.mem_filter.mp hx).1) (by
      intro x hx
      obtain ⟨hxL,hx19⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      exact fun c hc h2 hd => hx19 (leaf x hxL c hc h2 hd ▸ hd))
    (fun x hx => wbL x (Finset.mem_filter.mp hx).1) (fun _ pr => one_le_weight pr)
  have hZ := NineteenLeaves.nineteen L weight (fun x hx => hp x (hLP hx)) leaf wbL (fun _ pr => one_le_weight pr)
    (by norm_num [leafBound,heads,NineteenLeaves.heads_19,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_361,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_6859,weight])
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 19 ∣ x+1) weight,
    mul_comm _ (∏ x ∈ _, weight x)] at hm
  have combined := mul_le_mul hM hZ
    (Finset.prod_nonneg fun x hx => (wbL x (Finset.mem_filter.mp hx).1).1)
    (by norm_num [leafBound,heads,mersenneHead,weight] : 0 ≤ leafBound 1 24 weight)
  have hmain := hm.trans (mul_le_mul_of_nonneg_left combined (by positivity))
  apply table_close ha14 hmain (by positivity)
    (kk_le (z:=19) (a:=19) (b:=4) (by decide) (by decide) he)
    (by norm_num [leafBound,heads,mersenneHead,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_19,NineteenLeaves.heads_361,NineteenLeaves.heads_6859,weight])
    (le_refl _)
  norm_num [leafBound,heads,mersenneHead,NineteenLeaves.heads_19,NineteenLeaves.heads_361,NineteenLeaves.heads_6859,weight]

end NineteenSimple13

namespace NineteenPositive

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem exponent_lower {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : ¬3∣a)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) : 22≤a := by
  have hz : Nat.Prime 19 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,seed,_,_,seedSq,_,_,_⟩ := facts hp hK bal
  obtain ⟨p3,p5,no5,_⟩ := setup5 hp hz (by decide) bal ha
  by_contra! hlo
  have cases : a=2 ∨ a=10 ∨ a=14 := by omega
  rcases cases with rfl|rfl|rfl
  · have sub : ({3,5} : Finset ℕ) ⊆ P := by
      intro p hh
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with rfl|rfl <;> assumption
    have hl := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
      (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
    norm_num at hl
    have hb := balance_q hp (by positivity) bal
    have hzq : (0 : ℚ) < ((19 ^ e : ℕ) : ℚ) := by positivity
    have hr : (1:ℚ) < ((1 + 19^e : ℕ) : ℚ) / ((19^e : ℕ) : ℚ) := by
      rw [lt_div_iff₀ hzq,Nat.cast_add,Nat.cast_one]
      linarith
    norm_num at hr hb
    have hprod : (0:ℚ) < ∏ p ∈ P, (1+(p:ℚ)⁻¹) := by positivity
    nlinarith only [hl,hb,mul_pos (sub_pos.mpr hr) hprod]
  · exact seedSq 5 (by decide) (by decide) (by decide) (by decide)
  · have h29 := seed 29 (by decide) (by decide) (by decide) (by decide)
    exact no5 29 h29 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma weight_bounds {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (h : p ∈ P)
    (no31 : 31∉P) (no37 : 37∉P) :
    1+1/(p:ℚ) ≤ (fun (P : Finset ℕ) (p : ℕ) => ((if p=3 then 8/5
  else if p=5 then 6/5
  else if p=7 then 16/13*(1664/1662)
  else if p=13 then 14/13*(1664/1662)
  else if p=31 then 1
  else if p=37 then 1
  else if p=127 then (if 127∈P then 128/127*(3302/3300) else 1)
  else if p=151 then (if 151∈P then 152/151*(4832/4830) else 1)
  else ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) P p ∧ (fun (P : Finset ℕ) (p : ℕ) => ((if p=3 then 8/5
  else if p=5 then 6/5
  else if p=7 then 16/13*(1664/1662)
  else if p=13 then 14/13*(1664/1662)
  else if p=31 then 1
  else if p=37 then 1
  else if p=127 then (if 127∈P then 128/127*(3302/3300) else 1)
  else if p=151 then (if 151∈P then 152/151*(4832/4830) else 1)
  else ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) P p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  let weightFor (P : Finset ℕ) (p : ℕ) : ℚ :=
    if p=3 then 8/5
      else if p=5 then 6/5
      else if p=7 then 16/13*(1664/1662)
      else if p=13 then 14/13*(1664/1662)
      else if p=31 then 1
      else if p=37 then 1
      else if p=127 then (if 127∈P then 128/127*(3302/3300) else 1)
      else if p=151 then (if 151∈P then 152/151*(4832/4830) else 1)
      else ((p:ℚ)+1)/((p:ℚ)-1)
  change 1+1/(p:ℚ) ≤ weightFor P p ∧ weightFor P p ≤ ((p:ℚ)+1)/((p:ℚ)-1)
  unfold weightFor
  split_ifs
  all_goals first | (subst_vars; contradiction) | (subst p; norm_num) | exact ⟨one_add_le_B hp.two_le,le_rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem compulsory {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : ¬3∣a) (h13 : 13∈P) (he : 4 ≤ e)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) :
    127 ∈ P ∧ 151 ∈ P := by
  let weightFor (P : Finset ℕ) (p : ℕ) : ℚ :=
    if p=3 then 8/5
      else if p=5 then 6/5
      else if p=7 then 16/13*(1664/1662)
      else if p=13 then 14/13*(1664/1662)
      else if p=31 then 1
      else if p=37 then 1
      else if p=127 then (if 127∈P then 128/127*(3302/3300) else 1)
      else if p=151 then (if 151∈P then 152/151*(4832/4830) else 1)
      else ((p:ℚ)+1)/((p:ℚ)-1)
  classical
  by_contra missing
  have hz : Nat.Prime 19 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hp hK bal
  obtain ⟨_,_,no5,only5⟩ := setup5 hp hz (by decide) bal ha
  have ha22 := exponent_lower hp ha h3a bal
  obtain ⟨_,no31,no37⟩ := Nineteen.thirteen_excludes hp ha h13 bal
  have no103 := NineteenSimple13.no103 hp ha he bal
  let weight := weightFor P
  have wb (p) (h : p ∈ P) := weight_bounds (hp p h).1 h no31 no37
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*weight p ≤ weight c := by
    intro p hpp c hc hd hmin hne
    have prime := (hp p hpp).1
    have hw := (wb p hpp).2
    by_cases h3 : c=3
    · subst c
      have eq := only5 p hpp hd
      subst p
      norm_num [weight,weightFor]
    by_cases h5 : c=5
    · subst c
      exact (no5 p hpp hd).elim
    by_cases h7 : c=7
    · subst c
      have eq := unique 7 (by decide) (by decide) (by decide) p hpp 13 h13 hd (by decide)
      subst p
      norm_num [weight,weightFor]
    by_cases h13c : c=13
    · subst c
      obtain ⟨_,eq|far⟩ := Nineteen.thirteen_supplier_size hp ha h13 bal hpp hd
      · exact (no103 (eq ▸ hpp)).elim
      · have lb : 1663≤p := by rcases far with rfl|hh <;> omega
        exact far_step (c:=13) (N:=1663) (by decide) lb hw (by norm_num [weight,weightFor])
    by_cases h31 : c=31
    · exact (no31 (h31 ▸ hc)).elim
    by_cases h37 : c=37
    · exact (no37 (h37 ▸ hc)).elim
    by_cases h127 : c=127
    · subst c
      have lb : 3301 ≤ p := by
        by_contra! h
        obtain ⟨k,hk⟩ := hd
        have hk26 : k<26 := by omega
        have eq : p=127*k-1 := by omega
        subst p
        interval_cases k <;> first
          | omega
          | (norm_num at prime; done)
          | (have := hmin 3 (by decide) (by decide) (by decide) (by decide); omega)
          | (have := hmin 5 (by decide) (by decide) (by decide) (by decide); omega)
          | (have := hmin 7 (by decide) (by decide) (by decide) (by decide); omega)
      exact far_step (c:=127) (N:=3301) (by decide) lb hw (by norm_num [weight,weightFor,hc])
    by_cases h151 : c=151
    · subst c
      have lb : 4831 ≤ p := by
        by_contra! h
        obtain ⟨k,hk⟩ := hd
        have hk32 : k<32 := by omega
        have eq : p=151*k-1 := by omega
        subst p
        interval_cases k <;> first
          | omega
          | (norm_num at prime; done)
          | (have := hmin 3 (by decide) (by decide) (by decide) (by decide); omega)
          | (have := hmin 5 (by decide) (by decide) (by decide) (by decide); omega)
          | (have := hmin 7 (by decide) (by decide) (by decide) (by decide); omega)
      exact far_step (c:=151) (N:=4831) (by decide) lb hw (by norm_num [weight,weightFor,hc])
    exact (hne (by simp [weight,weightFor,h3,h5,h7,h13c,h31,h37,h127,h151])).elim
  obtain ⟨L,hLP,hL,hm⟩ := master_gen hp hK (by positivity) bal weight wb h4
  have prime (x) (hx : x ∈ L) := (hp x (hLP hx)).1
  have wp (x) (hx : x ∈ L) : 0 < weight x :=
    lt_of_lt_of_le (by positivity) (wb x (hLP hx)).1
  have leaf (x) (hx : x ∈ L) (c) (hpr : c.Prime) (h2 : c ≠ 2) (hd : c ∣ x+1) : c=19 :=
    Finset.mem_singleton.mp (hL x hx c hpr h2 hd)
  have hM : ∏ x ∈ L.filter (fun x => ¬19 ∣ x+1), weight x ≤
      (weight 3*weight 7*weight 31*weight 127)*(2048/2047) := by
    apply mersenne_bound
    · exact fun x hx => prime x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL,hx19⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      exact fun c hc h2 hd => hx19 (leaf x hxL c hc h2 hd ▸ hd)
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨wp x hxL,(wb x (hLP hxL)).2⟩
    · by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151]
  let S := L.filter (fun x => 19 ∣ x+1)
  let Q : Finset ℕ := {37,151,607}
  have hQ : ∀ x ∈ Q, 1 ≤ weight x := by
    intro x hx
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151]
  have hsub : S.filter (fun x => x ∈ Q) ⊆ Q := fun x hx => (Finset.mem_filter.mp hx).2
  have hsmall : ∏ x ∈ S.filter (fun x => x ∈ Q), weight x ≤ weight 37*weight 151*weight 607 := by
    have hh := Finset.prod_le_prod_of_subset_of_one_le (f:=weight) hsub
      (fun x hx => (zero_le_one.trans (hQ x (hsub hx)))) (fun x hx _ => hQ x hx)
    simpa [Q,mul_assoc] using hh
  have hout := SmallLeaves.zleaves_outside2 (z:=19) (s:=11) (s2:=2) (Q:=Q) hz (by decide)
    (by intro k hk1 hk11 hpr; interval_cases k <;> norm_num [Q] at *)
    (by intro k hk1 hk2; interval_cases k <;> norm_num)
    (L:=L) (fun x hx => hp x (hLP hx)) leaf
  have hrest : ∏ x ∈ S.filter (fun x => x ∉ Q), weight x ≤
      (6859/6856 : ℚ)*((1444/1442)*(38912/38910)) := by
    refine le_trans (Finset.prod_le_prod (g:=fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) ?_ ?_) ?_
    · intro x hx
      exact (wp x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le
    · intro x hx
      exact (wb x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2
    · convert hout using 1 <;> norm_num
      rfl
  have hZ : ∏ x ∈ S, weight x ≤ weight 37*weight 151*weight 607*((6859/6856)*((1444/1442)*(38912/38910))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x ∈ Q)]
    exact mul_le_mul hsmall hrest
      (Finset.prod_nonneg fun x hx => (wp x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (by by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151])
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 19 ∣ x+1) weight,
    mul_comm _ (∏ x ∈ _, weight x)] at hm
  have combined := mul_le_mul hM hZ
    (Finset.prod_nonneg fun x hx => (wp x (Finset.mem_filter.mp hx).1).le)
    (by by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151] : (0:ℚ) ≤ weight 3*weight 7*weight 31*weight 127*(2048/2047))
  have hmain := hm.trans (mul_le_mul_of_nonneg_left combined (by positivity))
  apply table_close ha22 hmain (by positivity)
    (kk_le (z:=19) (a:=19) (b:=4) (by decide) (by decide) he)
    (by by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151]) (by by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151]) (le_refl _)
  by_cases hh127 : 127∈P
  · have hh151 : 151∉P := fun hh => missing ⟨hh127,hh⟩
    norm_num [weight,weightFor,hh127,hh151]
  · by_cases hh151 : 151∈P <;> norm_num [weight,weightFor,hh127,hh151]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem small_support {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : ¬3∣a) (h13 : 13∈P) (he : 4 ≤ e)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p)
    {q : ℕ} (hq : q∈P) (hlt : q<943) : q ∈ ({3,5,7,13,127,151} : Finset ℕ) := by
  classical
  by_contra absent
  obtain ⟨h127,h151⟩ := compulsory hp ha h3a h13 he bal
  obtain ⟨h7,_,_⟩ := Nineteen.thirteen_excludes hp ha h13 bal
  obtain ⟨h3,h5,_,_⟩ := setup5 hp (by decide) (by decide) bal ha
  apply lower_kill hp (by decide) bal (S := insert q {3,5,7,13,127,151})
  · intro p hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · rw [Finset.prod_insert absent]
    have qpos : (0:ℚ) < q := by exact_mod_cast (hp q hq).1.pos
    have qle : (q:ℚ) ≤ 942 := by exact_mod_cast (show q ≤ 942 by omega)
    have low : (1:ℚ)/942 ≤ 1/(q:ℚ) := one_div_le_one_div_of_le qpos qle
    norm_num at low ⊢
    linarith

end NineteenPositive

namespace NineteenParentTable

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem smooth_of {n : ℕ} (hn : 0 < n) (hle : n ≤ 787)
    (hall : ∀ d, d.Prime → d∣n → d ∈ ({2,19,127,151} : Finset ℕ)) : n ∈ (({1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}) : Finset ℕ) := by
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change n ∈ smooth
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases eq : n=1
    · subst n
      decide
    let d := n.minFac
    have pd : d.Prime := Nat.minFac_prime eq
    have dn : d ∣ n := Nat.minFac_dvd n
    obtain ⟨t,ht⟩ := dn
    have td : t ∣ n := ⟨d,ht.trans (Nat.mul_comm _ _)⟩
    have tpos : 0 < t := by
      by_contra! hb
      have eqt : t=0 := by omega
      rw [eqt,Nat.mul_zero] at ht
      omega
    have tlt : t<n := by
      rw [ht]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right pd.one_lt tpos
    have tin := ih t tlt tpos (by omega) (fun q pq qd => hall q pq (dvd_trans qd td))
    have din := hall d pd (Nat.minFac_dvd n)
    have closure : ∀ t ∈ smooth, ∀ d ∈ ({2,19,127,151}:Finset ℕ), d*t ≤ 787 → d*t∈smooth := by
      dsimp only [smooth]
      decide
    rw [ht]
    exact closure t tin d din (ht ▸ hle)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem half_smooth {c k : ℕ} (hc : 127 ≤ c) (hk : 0 < k) (hle : k ≤ 1574)
    (heven : 2 ∣ k) (live : ¬ ∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) c k d) : k/2 ∈ (({1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}) : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change k/2 ∈ smooth
  apply smooth_of (by omega) (by omega)
  intro d pd hd
  by_contra out
  have d2 : d ≠ 2 := by intro h; subst d; exact out (by decide)
  have d19 : d ≠ 19 := by intro h; subst d; exact out (by decide)
  have d127 : d ≠ 127 := by intro h; subst d; exact out (by decide)
  have d151 : d ≠ 151 := by intro h; subst d; exact out (by decide)
  have small := Nat.le_of_dvd (by omega : 0<k/2) hd
  have hk2 : k/2 ∣ k := ⟨2,by omega⟩
  apply live
  refine ⟨d,Or.inl ⟨pd,d2,d19,dvd_trans hd hk2,?_⟩⟩
  by_cases lt : d<c
  · exact Or.inl lt
  · right
    refine ⟨by omega,?_⟩
    simp only [Core,Finset.mem_insert,Finset.mem_singleton]
    omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed127 {k : ℕ} (hk : k < 1576) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 127 k d) ∨ 127*k-1 ∈ (∅ : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 127 k d) ∨ 127*k-1 ∈ (∅ : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 127 k d
  · exact Or.inl dead
  right
  have prime : (127*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 127 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 127) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (sq (by decide)).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (sq (by decide)).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (sq (by decide)).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed151 {k : ℕ} (hk : k < 1326) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 151 k d) ∨ 151*k-1 ∈ ({4831,5737,91807} : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 151 k d) ∨ 151*k-1 ∈ ({4831,5737,91807} : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 151 k d
  · exact Or.inl dead
  right
  have prime : (151*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 151 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 151) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · decide
  · decide
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (sq (by decide)).elim
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (sq (by decide)).elim
  · decide
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · exact (sq (by decide)).elim
  · norm_num at prime
  · omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed2887 {k : ℕ} (hk : k < 71) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 2887 k d) ∨ 2887*k-1 ∈ ({92383} : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 2887 k d) ∨ 2887*k-1 ∈ ({92383} : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 2887 k d
  · exact Or.inl dead
  right
  have prime : (2887*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 2887 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 2887) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · decide
  · norm_num at prime
  · norm_num at prime
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed4831 {k : ℕ} (hk : k < 43) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 4831 k d) ∨ 4831*k-1 ∈ ({9661,154591,183577} : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 4831 k d) ∨ 4831*k-1 ∈ ({9661,154591,183577} : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 4831 k d
  · exact Or.inl dead
  right
  have prime : (4831*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 4831 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 4831) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · decide
  · decide
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed5737 {k : ℕ} (hk : k < 36) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 5737 k d) ∨ 5737*k-1 ∈ (∅ : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 5737 k d) ∨ 5737*k-1 ∈ (∅ : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 5737 k d
  · exact Or.inl dead
  right
  have prime : (5737*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 5737 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 5737) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed8191 {k : ℕ} (hk : k < 26) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 8191 k d) ∨ 8191*k-1 ∈ ({16381} : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 8191 k d) ∨ 8191*k-1 ∈ ({16381} : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 8191 k d
  · exact Or.inl dead
  right
  have prime : (8191*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 8191 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 8191) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · decide
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed9661 {k : ℕ} (hk : k < 22) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 9661 k d) ∨ 9661*k-1 ∈ (∅ : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 9661 k d) ∨ 9661*k-1 ∈ (∅ : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 9661 k d
  · exact Or.inl dead
  right
  have prime : (9661*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 9661 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 9661) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed11551 {k : ℕ} (hk : k < 19) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 11551 k d) ∨ 11551*k-1 ∈ (∅ : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 11551 k d) ∨ 11551*k-1 ∈ (∅ : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 11551 k d
  · exact Or.inl dead
  right
  have prime : (11551*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 11551 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 11551) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem listed16381 {k : ℕ} (hk : k < 14) :
    (∃ d, (fun (c k d : ℕ) => (((fun (c k d : ℕ) => ((d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ (({3,5,7,13,127,151}) : Finset ℕ)))) : Prop)) c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime) : Prop)) 16381 k d) ∨ 16381*k-1 ∈ (∅ : Finset ℕ) := by
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722}
  change (∃ d, Rejected 16381 k d) ∨ 16381*k-1 ∈ (∅ : Finset ℕ)
  classical
  by_cases dead : ∃ d, Rejected 16381 k d
  · exact Or.inl dead
  right
  have prime : (16381*k-1).Prime := by by_contra hp; exact dead ⟨0,Or.inr (Or.inr hp)⟩
  have sq : ¬ 16381 ∣ k := fun hh => dead ⟨0,Or.inr (Or.inl hh)⟩
  have pos : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    subst k
    norm_num at prime
  have odd := prime.odd_of_ne_two (by omega)
  obtain ⟨t,ht⟩ := odd
  have even : 2 ∣ k := by omega
  have sm := half_smooth (by decide : 127 ≤ 16381) pos (by omega) even dead
  have branches : k ∈ ({2,4,8,16,32,38,64,76,128,152,254,256,302,304,508,512,604,608,722,1016,1024,1208,1216,1444} : Finset ℕ) := by
    simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at sm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at branches
  rcases branches with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num at prime
  · norm_num at prime
  · norm_num at prime
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

end NineteenParentTable

namespace NineteenSimpleBound

open NineteenParentTable

open NineteenPositive (exponent_lower small_support)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h31 : p≠31) (h37 : p≠37) (h607 : p≠607) :
    1+1/(p:ℚ) ≤ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 1920016/1559987 else
  if p=13 then 1680014/1559987 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 25600128/25399873 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 46208/46191 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  if p=131071 then 262144/262141 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p ∧ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 1920016/1559987 else
  if p=13 then 1680014/1559987 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 25600128/25399873 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 46208/46191 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  if p=131071 then 262144/262141 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 1920016/1559987 else
      if p=13 then 1680014/1559987 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 25600128/25399873 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 46208/46191 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      if p=131071 then 262144/262141 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  change 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1)
  by_cases e3 : p=3
  · subst p
    norm_num [weight]
  by_cases e5 : p=5
  · subst p
    norm_num [weight]
  by_cases e7 : p=7
  · subst p
    norm_num [weight]
  by_cases e13 : p=13
  · subst p
    norm_num [weight]
  by_cases e127 : p=127
  · subst p
    norm_num [weight]
  by_cases e151 : p=151
  · subst p
    norm_num [weight]
  by_cases e2887 : p=2887
  · subst p
    norm_num [weight]
  by_cases e4831 : p=4831
  · subst p
    norm_num [weight]
  by_cases e5737 : p=5737
  · subst p
    norm_num [weight]
  by_cases e8191 : p=8191
  · subst p
    norm_num [weight]
  by_cases e9661 : p=9661
  · subst p
    norm_num [weight]
  by_cases e11551 : p=11551
  · subst p
    norm_num [weight]
  by_cases e16381 : p=16381
  · subst p
    norm_num [weight]
  by_cases e131071 : p=131071
  · subst p
    norm_num [weight]
  simp only [weight,e131071,e3,e5,e7,e13,h31,h37,e127,e151,h607,e2887,e4831,e5737,e8191,e9661,e11551,e16381,ite_false]
  exact ⟨one_add_le_B hp.two_le, le_rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem one_le_weight {p : ℕ} (hp : p.Prime) : 1 ≤ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 1920016/1559987 else
  if p=13 then 1680014/1559987 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 25600128/25399873 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 46208/46191 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  if p=131071 then 262144/262141 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p := by
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 1920016/1559987 else
      if p=13 then 1680014/1559987 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 25600128/25399873 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 46208/46191 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      if p=131071 then 262144/262141 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  change 1 ≤ weight p
  by_cases h31 : p=31
  · subst p
    norm_num [weight]
  by_cases h37 : p=37
  · subst p
    norm_num [weight]
  by_cases h607 : p=607
  · subst p
    norm_num [weight]
  exact (le_add_of_nonneg_right (by positivity) : (1:ℚ) ≤ 1+1/(p:ℚ)).trans (weight_bounds hp h31 h37 h607).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem supplier_lt {a e q : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : ¬3∣a) (he : 8 ≤ e) (hq : q∈P) (hdq : 13∣q+1)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) : q < 120000 := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  let leafBound (u s : ℕ) (β : ℕ → ℚ) : ℚ :=
    (∏ q ∈ heads u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 1920016/1559987 else
      if p=13 then 1680014/1559987 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 25600128/25399873 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 46208/46191 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      if p=131071 then 262144/262141 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  classical
  by_contra! qbig
  have ha22 : 22≤a := exponent_lower hp ha h3a bal
  have hz : Nat.Prime 19 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts hp hK bal
  obtain ⟨_,_,no5,only5⟩ := setup5 hp hz (by decide) bal ha
  have h13 := child 13 (by decide) (by decide) (by decide) q hq hdq
  obtain ⟨_,no31,no37⟩ := Nineteen.thirteen_excludes hp ha h13 bal
  have ss := fun {x} (hx : x ∈ P) (hlt : x < 943) => small_support hp ha h3a h13 (by omega) bal hx hlt
  have no607 : 607 ∉ P := by
    intro hh
    have mem := ss hh (by decide)
    norm_num at mem
  have wb (p) (h : p ∈ P) := weight_bounds (hp p h).1 (fun e => no31 (e ▸ h)) (fun e => no37 (e ▸ h)) (fun e => no607 (e ▸ h))
  have live (c p k d : ℕ) (hc : c.Prime) (hc2 : c≠2) (hc19 : c∉({19}:Finset ℕ))
      (hpp : p ∈ P) (eq : p+1=c*k)
      (hmin : ∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) :
      ¬ Rejected c k d := by
    rintro (obs|hcc|hcom)
    · obtain ⟨hpr,hd2,hd19,hd,hm⟩ := obs
      have hdK : d∉({19}:Finset ℕ) := by simpa using hd19
      have hdp : d ∣ p+1 := by rw [eq]; exact Dvd.dvd.mul_left hd c
      rcases hm with lo | ⟨lo,out⟩
      · exact (not_lt_of_ge (hmin d hpr hd2 hdK hdp)) lo
      · exact out (ss (child d hpr hd2 hdK p hpp hdp) lo)
    · apply square c hc hc2 hc19 p hpp
      rw [eq]
      exact Nat.mul_dvd_mul_left c hcc
    · apply hcom
      have eqp : c*k-1=p := by omega
      rw [eqp]
      exact (hp p hpp).1
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*weight p ≤ weight c := by
    intro p hpp c hc hd hmin hne
    have prime := (hp p hpp).1
    have hw := (wb p hpp).2
    by_cases h3 : c=3
    · subst c
      have eq := only5 p hpp hd
      subst p
      norm_num [weight]
    by_cases h5 : c=5
    · subst c
      exact (no5 p hpp hd).elim
    by_cases h7 : c=7
    · subst c
      have eq := unique 7 (by decide) (by decide) (by decide) p hpp 13 h13 hd (by decide)
      subst p
      norm_num [weight]
    by_cases h13c : c=13
    · subst c
      have eq := unique 13 (by decide) (by decide) (by decide) p hpp q hq hd hdq
      have big : 120000 ≤ p := eq ▸ qbig
      exact far_step (c:=13) (N:=120000) (by decide) big hw (by norm_num [weight])
    by_cases h31 : c=31
    · exact (no31 (h31 ▸ hc)).elim
    by_cases h37 : c=37
    · exact (no37 (h37 ▸ hc)).elim
    by_cases h607 : c=607
    · exact (no607 (h607 ▸ hc)).elim
    by_cases h127 : c=127
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=127) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 127*k-1=p := by omega
      rcases listed127 (by omega : k < 1576) with ⟨d,dead⟩ | mem
      · exact (live 127 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h151 : c=151
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=151) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 151*k-1=p := by omega
      rcases listed151 (by omega : k < 1326) with ⟨d,dead⟩ | mem
      · exact (live 151 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl <;> norm_num [weight]
    by_cases h2887 : c=2887
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=2887) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 2887*k-1=p := by omega
      rcases listed2887 (by omega : k < 71) with ⟨d,dead⟩ | mem
      · exact (live 2887 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_singleton] at mem
        rw [mem]
        norm_num [weight]
    by_cases h4831 : c=4831
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=4831) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 4831*k-1=p := by omega
      rcases listed4831 (by omega : k < 43) with ⟨d,dead⟩ | mem
      · exact (live 4831 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl <;> norm_num [weight]
    by_cases h5737 : c=5737
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=5737) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 5737*k-1=p := by omega
      rcases listed5737 (by omega : k < 36) with ⟨d,dead⟩ | mem
      · exact (live 5737 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h8191 : c=8191
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=8191) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 8191*k-1=p := by omega
      rcases listed8191 (by omega : k < 26) with ⟨d,dead⟩ | mem
      · exact (live 8191 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_singleton] at mem
        rw [mem]
        norm_num [weight]
    by_cases h9661 : c=9661
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=9661) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 9661*k-1=p := by omega
      rcases listed9661 (by omega : k < 22) with ⟨d,dead⟩ | mem
      · exact (live 9661 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h11551 : c=11551
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=11551) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 11551*k-1=p := by omega
      rcases listed11551 (by omega : k < 19) with ⟨d,dead⟩ | mem
      · exact (live 11551 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h16381 : c=16381
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=16381) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 16381*k-1=p := by omega
      rcases listed16381 (by omega : k < 14) with ⟨d,dead⟩ | mem
      · exact (live 16381 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h131071 : c=131071
    · subst c
      have lower : 524283 ≤ p := by
        by_contra! bad
        obtain ⟨k,hk⟩ := hd
        have hi : k<4 := by omega
        have eq : p=131071*k-1 := by omega
        subst p
        interval_cases k <;> norm_num at prime
      exact far_step (c:=131071) (N:=524283) (by decide) lower hw (by norm_num [weight])
    exact (hne (by simp [weight,h131071,h3,h5,h7,h13c,h31,h37,h607,h127,h151,h2887,h4831,h5737,h8191,h9661,h11551,h16381])).elim
  obtain ⟨L,hLP,hL,hm⟩ := master_gen hp hK (by positivity) bal weight wb h4
  have prime (x) (hx : x ∈ L) := (hp x (hLP hx)).1
  have wbL (x) (hx : x∈L) : 0 ≤ weight x ∧ weight x ≤ ((x:ℚ)+1)/((x:ℚ)-1) :=
    ⟨zero_le_one.trans (one_le_weight (prime x hx)), (wb x (hLP hx)).2⟩
  have leaf (x) (hx : x ∈ L) (c) (hpr : c.Prime) (h2 : c ≠ 2) (hd : c ∣ x+1) : c=19 :=
    Finset.mem_singleton.mp (hL x hx c hpr h2 hd)
  have mersenneHead : ((Finset.Icc 1 24).image (fun k : ℕ => 2^k-1)).filter Nat.Prime =
                      {3,7,31,127,8191,131071,524287} := by
    simpa only [Nat.mul_one] using NineteenLeaves.heads_1
  have hM := NineteenLeaves.mersenne (L.filter (fun x => ¬19∣x+1)) weight
    (fun x hx => prime x (Finset.mem_filter.mp hx).1) (by
      intro x hx
      obtain ⟨hxL,hx19⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      exact fun c hc h2 hd => hx19 (leaf x hxL c hc h2 hd ▸ hd))
    (fun x hx => wbL x (Finset.mem_filter.mp hx).1) (fun _ pr => one_le_weight pr)
  have hZ := NineteenLeaves.nineteen L weight (fun x hx => hp x (hLP hx)) leaf wbL (fun _ pr => one_le_weight pr)
    (by norm_num [leafBound,heads,NineteenLeaves.heads_19,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_361,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_6859,weight])
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 19 ∣ x+1) weight,
    mul_comm _ (∏ x ∈ _, weight x)] at hm
  have combined := mul_le_mul hM hZ
    (Finset.prod_nonneg fun x hx => (wbL x (Finset.mem_filter.mp hx).1).1)
    (by norm_num [leafBound,heads,mersenneHead,weight] : 0 ≤ leafBound 1 24 weight)
  have hmain := hm.trans (mul_le_mul_of_nonneg_left combined (by positivity))
  apply table_close ha22 hmain (by positivity)
    (kk_le (z:=19) (a:=19) (b:=8) (by decide) (by decide) he)
    (by norm_num [leafBound,heads,mersenneHead,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_19,NineteenLeaves.heads_361,NineteenLeaves.heads_6859,weight])
    (le_refl _)
  norm_num [leafBound,heads,mersenneHead,NineteenLeaves.heads_19,NineteenLeaves.heads_361,NineteenLeaves.heads_6859,weight]

end NineteenSimpleBound

namespace NineteenChoices

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem smooth_of {n : ℕ} (hn : 0 < n) (hle : n ≤ 4615)
    (hall : ∀ d, d.Prime → d∣n → d ∈ (({2,19,127,151,2887}) : Finset ℕ)) : n ∈ (({1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722,1016,1024,1208,1216,1444,2032,2048,2413,2416,2432,2869,2887,2888,4064,4096}) : Finset ℕ) := by
  let generators : Finset ℕ :=
    {2,19,127,151,2887}
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722,1016,1024,1208,1216,1444,2032,2048,2413,2416,2432,2869,2887,2888,4064,4096}
  change n ∈ smooth
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases eq : n=1
    · subst n
      decide
    let d := n.minFac
    have pd : d.Prime := Nat.minFac_prime eq
    have dn : d ∣ n := Nat.minFac_dvd n
    obtain ⟨t,ht⟩ := dn
    have td : t ∣ n := ⟨d,ht.trans (Nat.mul_comm _ _)⟩
    have tpos : 0 < t := by
      by_contra! hb
      have eqt : t=0 := by omega
      rw [eqt,Nat.mul_zero] at ht
      omega
    have tlt : t<n := by
      rw [ht]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right pd.one_lt tpos
    have tin := ih t tlt tpos (by omega) (fun q pq qd => hall q pq (dvd_trans qd td))
    have din := hall d pd (Nat.minFac_dvd n)
    have closure : ∀ t ∈ smooth, ∀ d ∈ generators, d*t ≤ 4615 → d*t∈smooth := by
      dsimp only [smooth,generators]
      decide
    rw [ht]
    exact closure t tin d din (ht ▸ hle)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem supplier_cases {a e q : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : ¬3∣a) (he : 8 ≤ e) (hq : q∈P) (hdq : 13∣q+1)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) :
    q=1663 ∨ q=3301 := by
  let generators : Finset ℕ :=
    {2,19,127,151,2887}
  let support : Finset ℕ :=
    {3,5,7,13,127,151,2887}
  let smooth : Finset ℕ :=
    {1,2,4,8,16,19,32,38,64,76,127,128,151,152,254,256,302,304,361,508,512,604,608,722,1016,1024,1208,1216,1444,2032,2048,2413,2416,2432,2869,2887,2888,4064,4096}
  have hi := NineteenSimpleBound.supplier_lt hp ha h3a he hq hdq bal
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts hp hK bal
  obtain ⟨_,_,no5,only5⟩ := setup5 hp (by decide) (by decide) bal ha
  have h13 := child 13 (by decide) (by decide) (by decide) q hq hdq
  have qlo : 1663 ≤ q := by
    obtain ⟨_,h|h|h⟩ := Nineteen.thirteen_supplier_size hp ha h13 bal hq hdq
    · exact (NineteenSimple13.no103 hp ha (by omega) bal (h ▸ hq)).elim
    · omega
    · omega
  have clean (p : ℕ) (hpp : p∈P) (pl : 100<p) (d : ℕ) (hd : d∣p+1) :
      d≠3 ∧ d≠5 ∧ d≠7 := by
    refine ⟨?_,?_,?_⟩
    · intro e
      subst d
      have := only5 p hpp hd
      omega
    · intro e
      subst d
      exact no5 p hpp hd
    · intro e
      subst d
      have := unique 7 (by decide) (by decide) (by decide) p hpp 13 h13 hd (by decide)
      omega
  have small (p : ℕ) (hpp : p∈P) (hpl : p≤4615) (hpq : p<q) : p∈support := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases lo : p<943
      · have mem := NineteenPositive.small_support hp ha h3a h13 (by omega) bal hpp lo
        simp only [support,Finset.mem_insert,Finset.mem_singleton] at mem ⊢
        tauto
      have odd := (hp p hpp).1.odd_of_ne_two (hp p hpp).2
      obtain ⟨u,hu⟩ := odd
      let t := (p+1)/2
      have teq : p+1=2*t := by dsimp [t]; omega
      have tpos : 0<t := by omega
      have tlt : t<p := by omega
      have tin : t∈smooth := by
        apply smooth_of tpos (by omega)
        intro d pd hd
        by_cases d2 : d=2
        · subst d
          decide
        by_cases d19 : d=19
        · subst d
          decide
        have hdK : d∉({19}:Finset ℕ) := by simpa using d19
        have hdp : d∣p+1 := by rw [teq]; exact Dvd.dvd.mul_left hd 2
        have dp := child d pd d2 hdK p hpp hdp
        have dle := Nat.le_of_dvd tpos hd
        have mem := ih d (by omega) dp (by omega) (by omega)
        obtain ⟨d3,d5,d7⟩ := clean p hpp (by omega) d hdp
        have d13 : d≠13 := by
          intro eq
          subst d
          have := unique 13 (by decide) (by decide) (by decide) p hpp q hq hdp hdq
          omega
        simp only [generators,support,Finset.mem_insert,Finset.mem_singleton] at mem ⊢
        tauto
      have prime := (hp p hpp).1
      have value : p=2*t-1 := by omega
      rw [value] at prime ⊢
      simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at tin
      rcases tin with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · rw [ht]; decide
      · rw [ht] at prime; norm_num at prime
      · rw [ht] at prime; norm_num at prime
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  obtain ⟨k,hk⟩ := hdq
  obtain ⟨u,hu⟩ := (hp q hq).1.odd_of_ne_two (hp q hq).2
  let t := k/2
  have teq : k=2*t := by dsimp [t]; omega
  have tpos : 0<t := by omega
  have tin : t∈smooth := by
    apply smooth_of tpos (by omega)
    intro d pd hd
    by_cases d2 : d=2
    · subst d
      decide
    by_cases d19 : d=19
    · subst d
      decide
    have hdK : d∉({19}:Finset ℕ) := by simpa using d19
    have hdk : d∣k := by rw [teq]; exact Dvd.dvd.mul_left hd 2
    have hdp : d∣q+1 := by rw [hk]; exact Dvd.dvd.mul_left hdk 13
    have dp := child d pd d2 hdK q hq hdp
    have dle := Nat.le_of_dvd tpos hd
    have mem := small d dp (by omega) (by omega)
    obtain ⟨d3,d5,d7⟩ := clean q hq (by omega) d hdp
    have d13 : d≠13 := by
      intro eq
      subst d
      apply square 13 (by decide) (by decide) (by decide) q hq
      rw [hk]
      exact Nat.mul_dvd_mul_left 13 hdk
    simp only [generators,support,Finset.mem_insert,Finset.mem_singleton] at mem ⊢
    tauto
  have prime := (hp q hq).1
  have value : q=26*t-1 := by omega
  rw [value] at prime ⊢
  simp only [smooth,Finset.mem_insert,Finset.mem_singleton] at tin
  rcases tin with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [ht]; decide
  · rw [ht] at prime; norm_num at prime
  · rw [ht]; decide
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime
  · rw [ht] at prime; norm_num at prime

end NineteenChoices

namespace NineteenChoices

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem exact_divisors {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=19)
    (ha : padicValNat 2 n % 4=2) (h3 : ¬3∣padicValNat 2 n)
    (he4 : 4∣n.factorization 19) (he8 : 8 ≤ n.factorization 19) (h13n : 13∣n) :
    (1663∣n ∧ ¬3301∣n) ∨ (3301∣n ∧ ¬1663∣n) := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' single
  obtain ⟨hp,bal⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide,hzn,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at bal
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({19}:Finset ℕ))
  have mem {p : ℕ} (pr : p.Prime) (p2 : p≠2) (p19 : p≠19) (dn : p∣n) : p∈P := by
    have pf := Nat.mem_primeFactors.mpr ⟨pr,dn,h.2.ne'⟩
    simp [P,p2,p19,pf]
  have divn {p : ℕ} (hx : p∈P) : p∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
  have h13 := mem (by decide : Nat.Prime 13) (by decide) (by decide) h13n
  obtain ⟨q,⟨hq,hdq⟩,uq⟩ := (Nineteen.thirteen_budget hp ha he4 bal).2 h3 h13
  rcases supplier_cases hp ha h3 he8 hq hdq bal with rfl|rfl
  · left
    refine ⟨divn hq,fun dn => ?_⟩
    have := uq 3301 ⟨mem (by norm_num) (by decide) (by decide) dn,by decide⟩
    omega
  · right
    refine ⟨divn hq,fun dn => ?_⟩
    have := uq 1663 ⟨mem (by norm_num) (by decide) (by decide) dn,by decide⟩
    omega

end NineteenChoices

namespace Nineteen3301

open NineteenParentTable

open NineteenPositive (exponent_lower small_support)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h31 : p≠31) (h37 : p≠37) (h607 : p≠607) (h2887 : p≠2887) :
    1+1/(p:ℚ) ≤ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 16256/13203 else
  if p=13 then 14224/13203 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 128/127 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 1/1 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  if p=3301 then 13208/13203 else
  if p=131071 then 262144/262141 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p ∧ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 16256/13203 else
  if p=13 then 14224/13203 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 128/127 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 1/1 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  if p=3301 then 13208/13203 else
  if p=131071 then 262144/262141 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 16256/13203 else
      if p=13 then 14224/13203 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 128/127 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 1/1 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      if p=3301 then 13208/13203 else
      if p=131071 then 262144/262141 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  change 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1)
  by_cases e3 : p=3
  · subst p
    norm_num [weight]
  by_cases e5 : p=5
  · subst p
    norm_num [weight]
  by_cases e7 : p=7
  · subst p
    norm_num [weight]
  by_cases e13 : p=13
  · subst p
    norm_num [weight]
  by_cases e127 : p=127
  · subst p
    norm_num [weight]
  by_cases e151 : p=151
  · subst p
    norm_num [weight]
  by_cases e3301 : p=3301
  · subst p
    norm_num [weight]
  by_cases e4831 : p=4831
  · subst p
    norm_num [weight]
  by_cases e5737 : p=5737
  · subst p
    norm_num [weight]
  by_cases e8191 : p=8191
  · subst p
    norm_num [weight]
  by_cases e9661 : p=9661
  · subst p
    norm_num [weight]
  by_cases e11551 : p=11551
  · subst p
    norm_num [weight]
  by_cases e16381 : p=16381
  · subst p
    norm_num [weight]
  by_cases e131071 : p=131071
  · subst p
    norm_num [weight]
  simp only [weight,h2887,e3301,e131071,e3,e5,e7,e13,h31,h37,e127,e151,h607,e4831,e5737,e8191,e9661,e11551,e16381,ite_false]
  exact ⟨one_add_le_B hp.two_le, le_rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem one_le_weight {p : ℕ} (hp : p.Prime) : 1 ≤ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 16256/13203 else
  if p=13 then 14224/13203 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 128/127 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 1/1 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  if p=3301 then 13208/13203 else
  if p=131071 then 262144/262141 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p := by
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 16256/13203 else
      if p=13 then 14224/13203 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 128/127 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 1/1 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      if p=3301 then 13208/13203 else
      if p=131071 then 262144/262141 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  change 1 ≤ weight p
  by_cases h31 : p=31
  · subst p
    norm_num [weight]
  by_cases h37 : p=37
  · subst p
    norm_num [weight]
  by_cases h607 : p=607
  · subst p
    norm_num [weight]
  by_cases h2887 : p=2887
  · subst p
    norm_num [weight]
  exact (le_add_of_nonneg_right (by positivity) : (1:ℚ) ≤ 1+1/(p:ℚ)).trans (weight_bounds hp h31 h37 h607 h2887).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem compulsory2887 {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : ¬3∣a) (he : 8 ≤ e) (h3301P : 3301∈P)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) : 2887∈P := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  let leafBound (u s : ℕ) (β : ℕ → ℚ) : ℚ :=
    (∏ q ∈ heads u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 16256/13203 else
      if p=13 then 14224/13203 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 128/127 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 1/1 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      if p=3301 then 13208/13203 else
      if p=131071 then 262144/262141 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  classical
  by_contra no2887
  have ha22 : 22≤a := exponent_lower hp ha h3a bal
  have hz : Nat.Prime 19 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts hp hK bal
  obtain ⟨_,_,no5,only5⟩ := setup5 hp hz (by decide) bal ha
  have h13 := child 13 (by decide) (by decide) (by decide) 3301 h3301P (by decide)
  obtain ⟨_,no31,no37⟩ := Nineteen.thirteen_excludes hp ha h13 bal
  have ss := fun {x} (hx : x ∈ P) (hlt : x < 943) => small_support hp ha h3a h13 (by omega) bal hx hlt
  have no607 : 607 ∉ P := by
    intro hh
    have mem := ss hh (by decide)
    norm_num at mem
  have wb (p) (h : p ∈ P) := weight_bounds (hp p h).1 (fun e => no31 (e ▸ h)) (fun e => no37 (e ▸ h)) (fun e => no607 (e ▸ h)) (fun e => no2887 (e ▸ h))
  have live (c p k d : ℕ) (hc : c.Prime) (hc2 : c≠2) (hc19 : c∉({19}:Finset ℕ))
      (hpp : p ∈ P) (eq : p+1=c*k)
      (hmin : ∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) :
      ¬ Rejected c k d := by
    rintro (obs|hcc|hcom)
    · obtain ⟨hpr,hd2,hd19,hd,hm⟩ := obs
      have hdK : d∉({19}:Finset ℕ) := by simpa using hd19
      have hdp : d ∣ p+1 := by rw [eq]; exact Dvd.dvd.mul_left hd c
      rcases hm with lo | ⟨lo,out⟩
      · exact (not_lt_of_ge (hmin d hpr hd2 hdK hdp)) lo
      · exact out (ss (child d hpr hd2 hdK p hpp hdp) lo)
    · apply square c hc hc2 hc19 p hpp
      rw [eq]
      exact Nat.mul_dvd_mul_left c hcc
    · apply hcom
      have eqp : c*k-1=p := by omega
      rw [eqp]
      exact (hp p hpp).1
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*weight p ≤ weight c := by
    intro p hpp c hc hd hmin hne
    have prime := (hp p hpp).1
    have hw := (wb p hpp).2
    by_cases h3 : c=3
    · subst c
      have eq := only5 p hpp hd
      subst p
      norm_num [weight]
    by_cases h5 : c=5
    · subst c
      exact (no5 p hpp hd).elim
    by_cases h7 : c=7
    · subst c
      have eq := unique 7 (by decide) (by decide) (by decide) p hpp 13 h13 hd (by decide)
      subst p
      norm_num [weight]
    by_cases h13c : c=13
    · subst c
      have eq := unique 13 (by decide) (by decide) (by decide) p hpp 3301 h3301P hd (by decide)
      rw [eq]
      norm_num [weight]
    by_cases h31 : c=31
    · exact (no31 (h31 ▸ hc)).elim
    by_cases h37 : c=37
    · exact (no37 (h37 ▸ hc)).elim
    by_cases h607 : c=607
    · exact (no607 (h607 ▸ hc)).elim
    by_cases h127 : c=127
    · subst c
      have eq := unique 127 (by decide) (by decide) (by decide) p hpp 3301 h3301P hd (by decide)
      subst p
      have := hmin 13 (by decide) (by decide) (by decide) (by decide)
      omega
    by_cases h151 : c=151
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=151) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 151*k-1=p := by omega
      rcases listed151 (by omega : k < 1326) with ⟨d,dead⟩ | mem
      · exact (live 151 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl <;> norm_num [weight]
    by_cases h2887 : c=2887
    · exact (no2887 (h2887 ▸ hc)).elim
    by_cases h3301 : c=3301
    · subst c
      have big : 26407 ≤ p := by
        by_contra! bad
        obtain ⟨k,hk⟩ := hd
        have hi : k<8 := by omega
        have eq : p=3301*k-1 := by omega
        subst p
        interval_cases k <;> norm_num at prime
      exact far_step (c:=3301) (N:=26407) (by decide) big hw (by norm_num [weight])
    by_cases h4831 : c=4831
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=4831) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 4831*k-1=p := by omega
      rcases listed4831 (by omega : k < 43) with ⟨d,dead⟩ | mem
      · exact (live 4831 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl <;> norm_num [weight]
    by_cases h5737 : c=5737
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=5737) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 5737*k-1=p := by omega
      rcases listed5737 (by omega : k < 36) with ⟨d,dead⟩ | mem
      · exact (live 5737 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h8191 : c=8191
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=8191) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 8191*k-1=p := by omega
      rcases listed8191 (by omega : k < 26) with ⟨d,dead⟩ | mem
      · exact (live 8191 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_singleton] at mem
        rw [mem]
        norm_num [weight]
    by_cases h9661 : c=9661
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=9661) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 9661*k-1=p := by omega
      rcases listed9661 (by omega : k < 22) with ⟨d,dead⟩ | mem
      · exact (live 9661 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h11551 : c=11551
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=11551) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 11551*k-1=p := by omega
      rcases listed11551 (by omega : k < 19) with ⟨d,dead⟩ | mem
      · exact (live 11551 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h16381 : c=16381
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=16381) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 16381*k-1=p := by omega
      rcases listed16381 (by omega : k < 14) with ⟨d,dead⟩ | mem
      · exact (live 16381 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h131071 : c=131071
    · subst c
      have lower : 524283 ≤ p := by
        by_contra! bad
        obtain ⟨k,hk⟩ := hd
        have hi : k<4 := by omega
        have eq : p=131071*k-1 := by omega
        subst p
        interval_cases k <;> norm_num at prime
      exact far_step (c:=131071) (N:=524283) (by decide) lower hw (by norm_num [weight])
    exact (hne (by simp [weight,h3301,h131071,h3,h5,h7,h13c,h31,h37,h607,h127,h151,h2887,h4831,h5737,h8191,h9661,h11551,h16381])).elim
  obtain ⟨L,hLP,hL,hm⟩ := master_gen hp hK (by positivity) bal weight wb h4
  have prime (x) (hx : x ∈ L) := (hp x (hLP hx)).1
  have wbL (x) (hx : x∈L) : 0 ≤ weight x ∧ weight x ≤ ((x:ℚ)+1)/((x:ℚ)-1) :=
    ⟨zero_le_one.trans (one_le_weight (prime x hx)), (wb x (hLP hx)).2⟩
  have leaf (x) (hx : x ∈ L) (c) (hpr : c.Prime) (h2 : c ≠ 2) (hd : c ∣ x+1) : c=19 :=
    Finset.mem_singleton.mp (hL x hx c hpr h2 hd)
  have mersenneHead : ((Finset.Icc 1 24).image (fun k : ℕ => 2^k-1)).filter Nat.Prime =
                      {3,7,31,127,8191,131071,524287} := by
    simpa only [Nat.mul_one] using NineteenLeaves.heads_1
  have hM := NineteenLeaves.mersenne (L.filter (fun x => ¬19∣x+1)) weight
    (fun x hx => prime x (Finset.mem_filter.mp hx).1) (by
      intro x hx
      obtain ⟨hxL,hx19⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      exact fun c hc h2 hd => hx19 (leaf x hxL c hc h2 hd ▸ hd))
    (fun x hx => wbL x (Finset.mem_filter.mp hx).1) (fun _ pr => one_le_weight pr)
  have hZ := NineteenLeaves.nineteen L weight (fun x hx => hp x (hLP hx)) leaf wbL (fun _ pr => one_le_weight pr)
    (by norm_num [leafBound,heads,NineteenLeaves.heads_19,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_361,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_6859,weight])
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 19 ∣ x+1) weight,
    mul_comm _ (∏ x ∈ _, weight x)] at hm
  have combined := mul_le_mul hM hZ
    (Finset.prod_nonneg fun x hx => (wbL x (Finset.mem_filter.mp hx).1).1)
    (by norm_num [leafBound,heads,mersenneHead,weight] : 0 ≤ leafBound 1 24 weight)
  have hmain := hm.trans (mul_le_mul_of_nonneg_left combined (by positivity))
  apply table_close ha22 hmain (by positivity)
    (kk_le (z:=19) (a:=19) (b:=8) (by decide) (by decide) he)
    (by norm_num [leafBound,heads,mersenneHead,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_19,NineteenLeaves.heads_361,NineteenLeaves.heads_6859,weight])
    (le_refl _)
  norm_num [leafBound,heads,mersenneHead,NineteenLeaves.heads_19,NineteenLeaves.heads_361,NineteenLeaves.heads_6859,weight]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem dvd2887 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=19)
    (ha : padicValNat 2 n % 4=2) (h3 : ¬3∣padicValNat 2 n)
    (he : 8 ≤ n.factorization 19) (h3301 : 3301∣n) : 2887∣n := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' single
  obtain ⟨hp,bal⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide,hzn,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at bal
  have p3301 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 3301),h3301,h.2.ne'⟩
  have h2887 := compulsory2887 hp ha h3 he (by simp [p3301]) bal
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h2887).1)

end Nineteen3301

namespace NineteenBinary13

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private lemma weight_bounds {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (h : p ∈ P)
    (no31 : 31∉P) (no37 : 37∉P) :
    1+1/(p:ℚ) ≤ (fun (P : Finset ℕ) (p : ℕ) => ((if p=3 then 8/5
  else if p=5 then 6/5
  else if p=7 then 16/13
  else if p=13 then 14/13
  else if p=31 then 1
  else if p=37 then 1
  else if p=127 then (if 127∈P then 128/127*(3302/3300) else 1)
  else if p=151 then (if 151∈P then 152/151*(4832/4830) else 1)
  else ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) P p ∧ (fun (P : Finset ℕ) (p : ℕ) => ((if p=3 then 8/5
  else if p=5 then 6/5
  else if p=7 then 16/13
  else if p=13 then 14/13
  else if p=31 then 1
  else if p=37 then 1
  else if p=127 then (if 127∈P then 128/127*(3302/3300) else 1)
  else if p=151 then (if 151∈P then 152/151*(4832/4830) else 1)
  else ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) P p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  let weightFor (P : Finset ℕ) (p : ℕ) : ℚ :=
    if p=3 then 8/5
      else if p=5 then 6/5
      else if p=7 then 16/13
      else if p=13 then 14/13
      else if p=31 then 1
      else if p=37 then 1
      else if p=127 then (if 127∈P then 128/127*(3302/3300) else 1)
      else if p=151 then (if 151∈P then 152/151*(4832/4830) else 1)
      else ((p:ℚ)+1)/((p:ℚ)-1)
  change 1+1/(p:ℚ) ≤ weightFor P p ∧ weightFor P p ≤ ((p:ℚ)+1)/((p:ℚ)-1)
  unfold weightFor
  split_ifs
  all_goals first | (subst_vars; contradiction) | (subst p; norm_num) | exact ⟨one_add_le_B hp.two_le,le_rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem compulsory {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : 3∣a) (ha10 : 10 ≤ a) (he : 4 ≤ e)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) :
    127 ∈ P ∧ 151 ∈ P := by
  let weightFor (P : Finset ℕ) (p : ℕ) : ℚ :=
    if p=3 then 8/5
      else if p=5 then 6/5
      else if p=7 then 16/13
      else if p=13 then 14/13
      else if p=31 then 1
      else if p=37 then 1
      else if p=127 then (if 127∈P then 128/127*(3302/3300) else 1)
      else if p=151 then (if 151∈P then 152/151*(4832/4830) else 1)
      else ((p:ℚ)+1)/((p:ℚ)-1)
  classical
  by_contra missing
  have hz : Nat.Prime 19 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,seed,unique,noParent,_,_,_,_⟩ := facts hp hK bal
  obtain ⟨_,_,no5,only5⟩ := setup5 hp hz (by decide) bal ha
  have binary := (Nineteen.thirteen_binary_iff ha).mpr h3a
  have h13 := seed 13 (by decide) (by decide) (by decide) binary
  obtain ⟨_,no31,no37⟩ := Nineteen.thirteen_excludes hp ha h13 bal
  let weight := weightFor P
  have wb (p) (h : p ∈ P) := weight_bounds (hp p h).1 h no31 no37
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*weight p ≤ weight c := by
    intro p hpp c hc hd hmin hne
    have prime := (hp p hpp).1
    have hw := (wb p hpp).2
    by_cases h3 : c=3
    · subst c
      have eq := only5 p hpp hd
      subst p
      norm_num [weight,weightFor]
    by_cases h5 : c=5
    · subst c
      exact (no5 p hpp hd).elim
    by_cases h7 : c=7
    · subst c
      have eq := unique 7 (by decide) (by decide) (by decide) p hpp 13 h13 hd (by decide)
      subst p
      norm_num [weight,weightFor]
    by_cases h13c : c=13
    · subst c
      exact (noParent 13 (by decide) (by decide) (by decide) binary p hpp hd).elim
    by_cases h31 : c=31
    · exact (no31 (h31 ▸ hc)).elim
    by_cases h37 : c=37
    · exact (no37 (h37 ▸ hc)).elim
    by_cases h127 : c=127
    · subst c
      have lb : 3301 ≤ p := by
        by_contra! h
        obtain ⟨k,hk⟩ := hd
        have hk26 : k<26 := by omega
        have eq : p=127*k-1 := by omega
        subst p
        interval_cases k <;> first
          | omega
          | (norm_num at prime; done)
          | (have := hmin 3 (by decide) (by decide) (by decide) (by decide); omega)
          | (have := hmin 5 (by decide) (by decide) (by decide) (by decide); omega)
          | (have := hmin 7 (by decide) (by decide) (by decide) (by decide); omega)
      exact far_step (c:=127) (N:=3301) (by decide) lb hw (by norm_num [weight,weightFor,hc])
    by_cases h151 : c=151
    · subst c
      have lb : 4831 ≤ p := by
        by_contra! h
        obtain ⟨k,hk⟩ := hd
        have hk32 : k<32 := by omega
        have eq : p=151*k-1 := by omega
        subst p
        interval_cases k <;> first
          | omega
          | (norm_num at prime; done)
          | (have := hmin 3 (by decide) (by decide) (by decide) (by decide); omega)
          | (have := hmin 5 (by decide) (by decide) (by decide) (by decide); omega)
          | (have := hmin 7 (by decide) (by decide) (by decide) (by decide); omega)
      exact far_step (c:=151) (N:=4831) (by decide) lb hw (by norm_num [weight,weightFor,hc])
    exact (hne (by simp [weight,weightFor,h3,h5,h7,h13c,h31,h37,h127,h151])).elim
  obtain ⟨L,hLP,hL,hm⟩ := master_gen hp hK (by positivity) bal weight wb h4
  have prime (x) (hx : x ∈ L) := (hp x (hLP hx)).1
  have wp (x) (hx : x ∈ L) : 0 < weight x :=
    lt_of_lt_of_le (by positivity) (wb x (hLP hx)).1
  have leaf (x) (hx : x ∈ L) (c) (hpr : c.Prime) (h2 : c ≠ 2) (hd : c ∣ x+1) : c=19 :=
    Finset.mem_singleton.mp (hL x hx c hpr h2 hd)
  have hM : ∏ x ∈ L.filter (fun x => ¬19 ∣ x+1), weight x ≤
      (weight 3*weight 7*weight 31*weight 127)*(2048/2047) := by
    apply mersenne_bound
    · exact fun x hx => prime x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL,hx19⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      exact fun c hc h2 hd => hx19 (leaf x hxL c hc h2 hd ▸ hd)
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨wp x hxL,(wb x (hLP hxL)).2⟩
    · by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151]
  let S := L.filter (fun x => 19 ∣ x+1)
  let Q : Finset ℕ := {37,151,607}
  have hQ : ∀ x ∈ Q, 1 ≤ weight x := by
    intro x hx
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151]
  have hsub : S.filter (fun x => x ∈ Q) ⊆ Q := fun x hx => (Finset.mem_filter.mp hx).2
  have hsmall : ∏ x ∈ S.filter (fun x => x ∈ Q), weight x ≤ weight 37*weight 151*weight 607 := by
    have hh := Finset.prod_le_prod_of_subset_of_one_le (f:=weight) hsub
      (fun x hx => (zero_le_one.trans (hQ x (hsub hx)))) (fun x hx _ => hQ x hx)
    simpa [Q,mul_assoc] using hh
  have hout := SmallLeaves.zleaves_outside2 (z:=19) (s:=11) (s2:=2) (Q:=Q) hz (by decide)
    (by intro k hk1 hk11 hpr; interval_cases k <;> norm_num [Q] at *)
    (by intro k hk1 hk2; interval_cases k <;> norm_num)
    (L:=L) (fun x hx => hp x (hLP hx)) leaf
  have hrest : ∏ x ∈ S.filter (fun x => x ∉ Q), weight x ≤
      (6859/6856 : ℚ)*((1444/1442)*(38912/38910)) := by
    refine le_trans (Finset.prod_le_prod (g:=fun x : ℕ => ((x:ℚ)+1)/((x:ℚ)-1)) ?_ ?_) ?_
    · intro x hx
      exact (wp x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le
    · intro x hx
      exact (wb x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).2
    · convert hout using 1 <;> norm_num
      rfl
  have hZ : ∏ x ∈ S, weight x ≤ weight 37*weight 151*weight 607*((6859/6856)*((1444/1442)*(38912/38910))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun x => x ∈ Q)]
    exact mul_le_mul hsmall hrest
      (Finset.prod_nonneg fun x hx => (wp x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).le)
      (by by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151])
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 19 ∣ x+1) weight,
    mul_comm _ (∏ x ∈ _, weight x)] at hm
  have combined := mul_le_mul hM hZ
    (Finset.prod_nonneg fun x hx => (wp x (Finset.mem_filter.mp hx).1).le)
    (by by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151] : (0:ℚ) ≤ weight 3*weight 7*weight 31*weight 127*(2048/2047))
  have hmain := hm.trans (mul_le_mul_of_nonneg_left combined (by positivity))
  apply table_close ha10 hmain (by positivity)
    (kk_le (z:=19) (a:=19) (b:=4) (by decide) (by decide) he)
    (by by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151]) (by by_cases m127 : 127∈P <;> by_cases m151 : 151∈P <;> norm_num [weight,weightFor,m127,m151]) (le_refl _)
  by_cases hh127 : 127∈P
  · have hh151 : 151∉P := fun hh => missing ⟨hh127,hh⟩
    norm_num [weight,weightFor,hh127,hh151]
  · by_cases hh151 : 151∈P <;> norm_num [weight,weightFor,hh127,hh151]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem exponent_lower {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : 3∣a)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) : 18 ≤ a := by
  by_contra! hlt
  have ea : a = 6 := by omega
  subst a
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,seed,_,_,_,_,_,_⟩ := facts hp hK bal
  have h13 := seed 13 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h7,_,_⟩ := Nineteen.thirteen_excludes hp ha h13 bal
  obtain ⟨h3,h5,_,_⟩ := setup5 hp (by decide) (by decide) bal ha
  have sub : ({3,5,7,13} : Finset ℕ) ⊆ P := by
    intro p hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl <;> assumption
  have hl := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
    (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
  norm_num at hl
  have hb := balance_q hp (by positivity) bal
  have hz : (0 : ℚ) < ((19 ^ e : ℕ) : ℚ) := by positivity
  have hr : (1:ℚ) < ((1 + 19^e : ℕ) : ℚ) / ((19^e : ℕ) : ℚ) := by
    rw [lt_div_iff₀ hz,Nat.cast_add,Nat.cast_one]
    linarith
  norm_num at hr hb
  have hprod : (0:ℚ) < ∏ p ∈ P, (1+(p:ℚ)⁻¹) := by positivity
  nlinarith only [hl,hb,mul_pos (sub_pos.mpr hr) hprod]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem small_support {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : 3∣a) (he : 4 ≤ e)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p)
    {q : ℕ} (hq : q∈P) (hlt : q<943) : q ∈ ({3,5,7,13,127,151} : Finset ℕ) := by
  classical
  by_contra absent
  have ha18 := exponent_lower hp ha h3a bal
  obtain ⟨h127,h151⟩ := compulsory hp ha h3a (by omega) he bal
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,seed,_,_,_,_,_,_⟩ := facts hp hK bal
  have h13 := seed 13 (by decide) (by decide) (by decide) ((Nineteen.thirteen_binary_iff ha).mpr h3a)
  obtain ⟨h7,_,_⟩ := Nineteen.thirteen_excludes hp ha h13 bal
  obtain ⟨h3,h5,_,_⟩ := setup5 hp (by decide) (by decide) bal ha
  apply lower_kill hp (by decide) bal (S := insert q {3,5,7,13,127,151})
  · intro p hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · rw [Finset.prod_insert absent]
    have qpos : (0:ℚ) < q := by exact_mod_cast (hp q hq).1.pos
    have qle : (q:ℚ) ≤ 942 := by exact_mod_cast (show q ≤ 942 by omega)
    have low : (1:ℚ)/942 ≤ 1/(q:ℚ) := one_div_le_one_div_of_le qpos qle
    norm_num at low ⊢
    linarith

end NineteenBinary13

namespace NineteenClosure

open NineteenParentTable

open NineteenBinary13 (exponent_lower small_support)
open Nineteen (thirteen_binary_iff thirteen_excludes)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h31 : p≠31) (h37 : p≠37) (h607 : p≠607) :
    1+1/(p:ℚ) ≤ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 16/13 else
  if p=13 then 14/13 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 25600128/25399873 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 46208/46191 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p ∧ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 16/13 else
  if p=13 then 14/13 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 25600128/25399873 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 46208/46191 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 16/13 else
      if p=13 then 14/13 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 25600128/25399873 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 46208/46191 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  change 1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1)
  by_cases e3 : p=3
  · subst p
    norm_num [weight]
  by_cases e5 : p=5
  · subst p
    norm_num [weight]
  by_cases e7 : p=7
  · subst p
    norm_num [weight]
  by_cases e13 : p=13
  · subst p
    norm_num [weight]
  by_cases e127 : p=127
  · subst p
    norm_num [weight]
  by_cases e151 : p=151
  · subst p
    norm_num [weight]
  by_cases e2887 : p=2887
  · subst p
    norm_num [weight]
  by_cases e4831 : p=4831
  · subst p
    norm_num [weight]
  by_cases e5737 : p=5737
  · subst p
    norm_num [weight]
  by_cases e8191 : p=8191
  · subst p
    norm_num [weight]
  by_cases e9661 : p=9661
  · subst p
    norm_num [weight]
  by_cases e11551 : p=11551
  · subst p
    norm_num [weight]
  by_cases e16381 : p=16381
  · subst p
    norm_num [weight]
  simp only [weight,e3,e5,e7,e13,h31,h37,e127,e151,h607,e2887,e4831,e5737,e8191,e9661,e11551,e16381,ite_false]
  exact ⟨one_add_le_B hp.two_le, le_rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
private theorem one_le_weight {p : ℕ} (hp : p.Prime) : 1 ≤ (fun (p : ℕ) => ((if p=3 then 8/5 else
  if p=5 then 6/5 else
  if p=7 then 16/13 else
  if p=13 then 14/13 else
  if p=31 then 1/1 else
  if p=37 then 1/1 else
  if p=127 then 25600128/25399873 else
  if p=151 then 1945609728/1932190339 else
  if p=607 then 1/1 else
  if p=2887 then 46208/46191 else
  if p=4831 then 1932809664/1932190339 else
  if p=5737 then 1147605738/1147394263 else
  if p=8191 then 3276816384/3276183619 else
  if p=9661 then 1932409662/1932190339 else
  if p=11551 then 2310411552/2310188449 else
  if p=16381 then 3276416382/3276183619 else
  ((p:ℚ)+1)/((p:ℚ)-1)) : ℚ)) p := by
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 16/13 else
      if p=13 then 14/13 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 25600128/25399873 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 46208/46191 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  change 1 ≤ weight p
  by_cases h31 : p=31
  · subst p
    norm_num [weight]
  by_cases h37 : p=37
  · subst p
    norm_num [weight]
  by_cases h607 : p=607
  · subst p
    norm_num [weight]
  exact (le_add_of_nonneg_right (by positivity) : (1:ℚ) ≤ 1+1/(p:ℚ)).trans (weight_bounds hp h31 h37 h607).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem impossible {a e : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a%4=2) (h3a : 3∣a) (he : 4 ≤ e)
    (bal : (2^a+1)*(1+19^e)*∏ p ∈ P,(p+1) = 2^(a+1)*19^e*∏ p ∈ P,p) : False := by
  let heads (u s : ℕ) : Finset ℕ :=
    ((Finset.Icc 1 s).image (fun k => 2^k*u-1)).filter Nat.Prime
  let leafBound (u s : ℕ) (β : ℕ → ℚ) : ℚ :=
    (∏ q ∈ heads u s, β q) * ((2^s*u:ℕ):ℚ)/(((2^s*u:ℕ):ℚ)-2)
  let Core : Finset ℕ :=
    {3,5,7,13,127,151}
  let Obstruction (c k d : ℕ) : Prop :=
    d.Prime ∧ d ≠ 2 ∧ d ≠ 19 ∧ d ∣ k ∧ (d < c ∨ (d < 943 ∧ d ∉ Core))
  let Rejected (c k d : ℕ) : Prop :=
    Obstruction c k d ∨ c ∣ k ∨ ¬ (c*k-1).Prime
  let weight (p : ℕ) : ℚ :=
    if p=3 then 8/5 else
      if p=5 then 6/5 else
      if p=7 then 16/13 else
      if p=13 then 14/13 else
      if p=31 then 1/1 else
      if p=37 then 1/1 else
      if p=127 then 25600128/25399873 else
      if p=151 then 1945609728/1932190339 else
      if p=607 then 1/1 else
      if p=2887 then 46208/46191 else
      if p=4831 then 1932809664/1932190339 else
      if p=5737 then 1147605738/1147394263 else
      if p=8191 then 3276816384/3276183619 else
      if p=9661 then 1932409662/1932190339 else
      if p=11551 then 2310411552/2310188449 else
      if p=16381 then 3276416382/3276183619 else
      ((p:ℚ)+1)/((p:ℚ)-1)
  classical
  have ha18 := exponent_lower hp ha h3a bal
  have hz : Nat.Prime 19 := by decide
  have hK : ∀ c : ℕ, c.Prime → c ∣ 19^e → c ∈ ({19} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨child,seed,unique,noParent,_,square,_,_⟩ := facts hp hK bal
  obtain ⟨_,_,no5,only5⟩ := setup5 hp hz (by decide) bal ha
  have binary := (thirteen_binary_iff ha).mpr h3a
  have h13 := seed 13 (by decide) (by decide) (by decide) binary
  obtain ⟨_,no31,no37⟩ := thirteen_excludes hp ha h13 bal
  have ss := fun {q} (hq : q ∈ P) (hlt : q < 943) => small_support hp ha h3a he bal hq hlt
  have no607 : 607 ∉ P := by
    intro hh
    have mem := ss hh (by decide)
    norm_num at mem
  have wb (p) (h : p ∈ P) := weight_bounds (hp p h).1 (fun e => no31 (e ▸ h)) (fun e => no37 (e ▸ h)) (fun e => no607 (e ▸ h))
  have live (c p k d : ℕ) (hc : c.Prime) (hc2 : c≠2) (hc19 : c∉({19}:Finset ℕ))
      (hpp : p ∈ P) (eq : p+1=c*k)
      (hmin : ∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) :
      ¬ Rejected c k d := by
    rintro (obs|hcc|hcom)
    · obtain ⟨hpr,hd2,hd19,hd,hm⟩ := obs
      have hdK : d∉({19}:Finset ℕ) := by simpa using hd19
      have hdp : d ∣ p+1 := by rw [eq]; exact Dvd.dvd.mul_left hd c
      rcases hm with lo | ⟨lo,out⟩
      · exact (not_lt_of_ge (hmin d hpr hd2 hdK hdp)) lo
      · exact out (ss (child d hpr hd2 hdK p hpp hdp) lo)
    · apply square c hc hc2 hc19 p hpp
      rw [eq]
      exact Nat.mul_dvd_mul_left c hcc
    · apply hcom
      have eqp : c*k-1=p := by omega
      rw [eqp]
      exact (hp p hpp).1
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ d, d.Prime → d ≠ 2 → d ∉ ({19} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
      weight c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*weight p ≤ weight c := by
    intro p hpp c hc hd hmin hne
    have prime := (hp p hpp).1
    have hw := (wb p hpp).2
    by_cases h3 : c=3
    · subst c
      have eq := only5 p hpp hd
      subst p
      norm_num [weight]
    by_cases h5 : c=5
    · subst c
      exact (no5 p hpp hd).elim
    by_cases h7 : c=7
    · subst c
      have eq := unique 7 (by decide) (by decide) (by decide) p hpp 13 h13 hd (by decide)
      subst p
      norm_num [weight]
    by_cases h13c : c=13
    · subst c
      exact (noParent 13 (by decide) (by decide) (by decide) binary p hpp hd).elim
    by_cases h31 : c=31
    · exact (no31 (h31 ▸ hc)).elim
    by_cases h37 : c=37
    · exact (no37 (h37 ▸ hc)).elim
    by_cases h607 : c=607
    · exact (no607 (h607 ▸ hc)).elim
    by_cases h127 : c=127
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=127) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 127*k-1=p := by omega
      rcases listed127 (by omega : k < 1576) with ⟨d,dead⟩ | mem
      · exact (live 127 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h151 : c=151
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=151) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 151*k-1=p := by omega
      rcases listed151 (by omega : k < 1326) with ⟨d,dead⟩ | mem
      · exact (live 151 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl <;> norm_num [weight]
    by_cases h2887 : c=2887
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=2887) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 2887*k-1=p := by omega
      rcases listed2887 (by omega : k < 71) with ⟨d,dead⟩ | mem
      · exact (live 2887 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_singleton] at mem
        rw [mem]
        norm_num [weight]
    by_cases h4831 : c=4831
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=4831) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 4831*k-1=p := by omega
      rcases listed4831 (by omega : k < 43) with ⟨d,dead⟩ | mem
      · exact (live 4831 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl <;> norm_num [weight]
    by_cases h5737 : c=5737
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=5737) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 5737*k-1=p := by omega
      rcases listed5737 (by omega : k < 36) with ⟨d,dead⟩ | mem
      · exact (live 5737 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h8191 : c=8191
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=8191) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 8191*k-1=p := by omega
      rcases listed8191 (by omega : k < 26) with ⟨d,dead⟩ | mem
      · exact (live 8191 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        simp only [Finset.mem_singleton] at mem
        rw [mem]
        norm_num [weight]
    by_cases h9661 : c=9661
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=9661) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 9661*k-1=p := by omega
      rcases listed9661 (by omega : k < 22) with ⟨d,dead⟩ | mem
      · exact (live 9661 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h11551 : c=11551
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=11551) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 11551*k-1=p := by omega
      rcases listed11551 (by omega : k < 19) with ⟨d,dead⟩ | mem
      · exact (live 11551 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    by_cases h16381 : c=16381
    · subst c
      by_cases big : 200000 ≤ p
      · exact far_step (c:=16381) (N:=200000) (by decide) big hw (by norm_num [weight])
      obtain ⟨k,hk⟩ := hd
      have eq : 16381*k-1=p := by omega
      rcases listed16381 (by omega : k < 14) with ⟨d,dead⟩ | mem
      · exact (live 16381 p k d (by norm_num) (by decide) (by decide) hpp hk hmin dead).elim
      · rw [eq] at mem
        exact (Finset.notMem_empty p mem).elim
    exact (hne (by simp [weight,h3,h5,h7,h13c,h31,h37,h607,h127,h151,h2887,h4831,h5737,h8191,h9661,h11551,h16381])).elim
  obtain ⟨L,hLP,hL,hm⟩ := master_gen hp hK (by positivity) bal weight wb h4
  have prime (x) (hx : x ∈ L) := (hp x (hLP hx)).1
  have wbL (x) (hx : x∈L) : 0 ≤ weight x ∧ weight x ≤ ((x:ℚ)+1)/((x:ℚ)-1) :=
    ⟨zero_le_one.trans (one_le_weight (prime x hx)), (wb x (hLP hx)).2⟩
  have leaf (x) (hx : x ∈ L) (c) (hpr : c.Prime) (h2 : c ≠ 2) (hd : c ∣ x+1) : c=19 :=
    Finset.mem_singleton.mp (hL x hx c hpr h2 hd)
  have mersenneHead : ((Finset.Icc 1 24).image (fun k : ℕ => 2^k-1)).filter Nat.Prime =
                      {3,7,31,127,8191,131071,524287} := by
    simpa only [Nat.mul_one] using NineteenLeaves.heads_1
  have hM := NineteenLeaves.mersenne (L.filter (fun x => ¬19∣x+1)) weight
    (fun x hx => prime x (Finset.mem_filter.mp hx).1) (by
      intro x hx
      obtain ⟨hxL,hx19⟩ := Finset.mem_filter.mp hx
      apply two_pow_of_no_odd_prime
      exact fun c hc h2 hd => hx19 (leaf x hxL c hc h2 hd ▸ hd))
    (fun x hx => wbL x (Finset.mem_filter.mp hx).1) (fun _ pr => one_le_weight pr)
  have hZ := NineteenLeaves.nineteen L weight (fun x hx => hp x (hLP hx)) leaf wbL (fun _ pr => one_le_weight pr)
    (by norm_num [leafBound,heads,NineteenLeaves.heads_19,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_361,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_6859,weight])
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 19 ∣ x+1) weight,
    mul_comm _ (∏ x ∈ _, weight x)] at hm
  have combined := mul_le_mul hM hZ
    (Finset.prod_nonneg fun x hx => (wbL x (Finset.mem_filter.mp hx).1).1)
    (by norm_num [leafBound,heads,mersenneHead,weight] : 0 ≤ leafBound 1 24 weight)
  have hmain := hm.trans (mul_le_mul_of_nonneg_left combined (by positivity))
  apply table_close ha18 hmain (by positivity)
    (kk_le (z:=19) (a:=19) (b:=4) (by decide) (by decide) he)
    (by norm_num [leafBound,heads,mersenneHead,weight])
    (by norm_num [leafBound,heads,NineteenLeaves.heads_19,NineteenLeaves.heads_361,NineteenLeaves.heads_6859,weight])
    (le_refl _)
  norm_num [leafBound,heads,mersenneHead,NineteenLeaves.heads_19,NineteenLeaves.heads_361,NineteenLeaves.heads_6859,weight]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem three_not_dvd_exponent {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=19)
    (ha : padicValNat 2 n % 4=2) (he : 4 ≤ n.factorization 19) : ¬3∣padicValNat 2 n := by
  classical
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' single
  obtain ⟨hp,bal⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨by decide,hzn,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at bal
  exact fun hh => impossible hp ha hh he bal

end NineteenClosure

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ padicValNat 2 n →
    ¬ 13 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ padicValNat 2 n →
    13 ∣ n → 1663 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → ¬ 3 ∣ padicValNat 2 n →
    13 ∣ n → 3301 ∣ n → 2887 ∣ n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n h single e32 h20 h28 h4
  obtain ⟨h19n,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' single
  have epos := (show Nat.Prime 19 by decide).factorization_pos_of_dvd h.2.ne' h19n
  have e8 : 8 ≤ n.factorization 19 := by omega
  have e4 : 4 ∣ n.factorization 19 := by omega
  have h3 := NineteenClosure.three_not_dvd_exponent h single h4 (by omega)
  by_cases h13 : 13 ∣ n
  · rcases NineteenChoices.exact_divisors h single h4 h3 e4 e8 h13 with hp | hp
    · exact le_trans (hB n h single e32 h20 h28 h4 h3 h13 hp.1) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h2887 := Nineteen3301.dvd2887 h single h4 h3 e8 hp.1
      exact le_trans (hC n h single e32 h20 h28 h4 h3 h13 hp.1 h2887) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (hA n h single e32 h20 h28 h4 h3 h13) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R3
