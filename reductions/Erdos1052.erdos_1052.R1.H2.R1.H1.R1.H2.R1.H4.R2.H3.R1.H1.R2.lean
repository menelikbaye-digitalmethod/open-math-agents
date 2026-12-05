import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-! Reduction of the registered good-core branch of Erdős 1052.
The 7 and 31 bound has a separate proof. The binary core-exponent sieves
use successor multiplicities and the registered hypothesis on the prime
divisors of the core shift. The large core-19 seed factors for indices
256 and 512 also occur in the merged H4.R1.H4.R1.H2.R1.H1.R3 reduction. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem divisor_residue {k m : ℕ} (odd : ¬2 ∣ m) (hm : m ∣ k)
    (good : ∀ q : ℕ, q.Prime → q≠2 → q ∣ k → q%3=1) : m%3=1 := by
  induction m using Nat.recOnMul with
  | zero => exact False.elim (odd (dvd_zero _))
  | one => decide
  | prime p hp => exact good p hp (fun h => odd (h ▸ dvd_rfl)) hm
  | mul a b ha hb =>
    have da : a ∣ a*b := dvd_mul_right _ _
    have db : b ∣ a*b := dvd_mul_left _ _
    rw [Nat.mul_mod, ha (fun h => odd (h.trans da)) (da.trans hm),
      hb (fun h => odd (h.trans db)) (db.trans hm)]

private theorem bad_index {z e q d : ℕ} (good : ∀ p : ℕ, p.Prime → p≠2 → p ∣ 1+z^e → p%3=1)
    (odd : ¬2 ∣ q) (bad : q%3≠1) (div : q ∣ 1+z^d) : e%(2*d)≠d :=
  fun h => bad (divisor_residue odd (div.trans (one_add_pow_dvd_of_odd_mul h)) good)

private theorem shift {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈n.primeFactors) :
    1+p^n.factorization p ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

private theorem force {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p∈n.primeFactors)
    (hq : q.Prime) (h2 : 2<q) (hd : q ∣ 1+p^n.factorization p) : q∈n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp (hd.trans (shift hn hp))).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) h2),hn.2.ne'⟩

private theorem budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {P : Finset ℕ} (sub : P ⊆ n.primeFactors) (r : ℕ) :
    ∑ p ∈ P, (1+p^n.factorization p).factorization r ≤ (2:ℕ).factorization r+n.factorization r := by
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization r := sum_le_sum_of_subset sub
    _ = (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization r :=
      (Nat.factorization_prod_apply (fun _ _ => by omega)).symm
    _ = _ := by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,Nat.factorization_mul (by decide) hn.2.ne']; rfl

private theorem square {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hq : q.Prime) (h2 : 2<q) (unit : n.factorization q≤1)
    (div : q^2 ∣ 1+p^n.factorization p) : False := by
  have b := budget hn (Finset.singleton_subset_iff.mpr hp) q
  rw [sum_singleton,Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) h2)] at b
  have h := (hq.pow_dvd_iff_le_factorization (by omega : 1+p^n.factorization p≠0)).mp div
  omega

private theorem collide {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors) (ne : p≠r)
    (hq : q.Prime) (h2 : 2<q) (unit : n.factorization q≤1)
    (dp : q ∣ 1+p^n.factorization p) (dr : q ∣ 1+r^n.factorization r) : False := by
  have b := budget hn (Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)) q
  rw [sum_pair ne,Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) h2)] at b
  have a := hq.factorization_pos_of_dvd (by omega : 1+p^n.factorization p≠0) dp
  have c := hq.factorization_pos_of_dvd (by omega : 1+r^n.factorization r≠0) dr
  omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem sieve11 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=11)
    (good : ∀ q : ℕ, q.Prime → q≠2 → q ∣ 1+11^n.factorization 11 → q%3=1) :
    Even (n.factorization 11) ∧ n.factorization 11%16≠8 ∧ n.factorization 11%32≠16 ∧ n.factorization 11%64≠32 ∧ n.factorization 11%65536≠32768 := by
  have d1 : n.factorization 11 % 2 ≠ 1 := by
    exact bad_index (q:=3) (d:=1) good (by decide) (by decide) (by decide)
  have d8 : n.factorization 11 % 16 ≠ 8 := by
    exact bad_index (q:=17) (d:=8) good (by decide) (by decide) (by decide)
  have d16 : n.factorization 11 % 32 ≠ 16 := by
    exact bad_index (q:=51329) (d:=16) good (by decide) (by decide) (by decide)
  have d32 : n.factorization 11 % 64 ≠ 32 := by
    exact bad_index (q:=257) (d:=32) good (by decide) (by decide) (by decide)
  have d32768 : n.factorization 11 % 65536 ≠ 32768 := by
    exact bad_index (q:=65537) (d:=32768) good (by decide) (by decide) (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char)
  exact ⟨Nat.even_iff.mpr (by omega),d8,d16,d32,d32768⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem sieve17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=17)
    (good : ∀ q : ℕ, q.Prime → q≠2 → q ∣ 1+17^n.factorization 17 → q%3=1) :
    256 ∣ n.factorization 17 ∧ n.factorization 17%16384≠8192 := by
  obtain ⟨zd,thin⟩ := simple_of_unique_repeated hn.2.ne' unique
  have zm := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),zd,hn.2.ne'⟩
  have unit (q : ℕ) (pr : q.Prime) (q2 : q≠2) (qz : q≠17) : n.factorization q ≤ 1 := by
    by_contra! h
    exact qz ((unique q).mp ⟨pr,q2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have d1 : n.factorization 17 % 2 ≠ 1 := by
    exact bad_index (q:=3) (d:=1) good (by decide) (by decide) (by decide)
  have d2 : n.factorization 17 % 4 ≠ 2 := by
    exact bad_index (q:=5) (d:=2) good (by decide) (by decide) (by decide)
  have d4 : n.factorization 17 % 8 ≠ 4 := by
    intro hd
    have m41761 := force hn zm (by norm_num : Nat.Prime 41761) (by decide)
      ((show 41761 ∣ 1+17^4 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=4) hd))
    have m157 := force hn m41761 (by norm_num : Nat.Prime 157) (by decide) (by rw [thin _ m41761 (by decide) (by decide),pow_one]; decide)
    have m79 := force hn m157 (by norm_num : Nat.Prime 79) (by decide) (by rw [thin _ m157 (by decide) (by decide),pow_one]; decide)
    have m19 := force hn m41761 (by norm_num : Nat.Prime 19) (by decide) (by rw [thin _ m41761 (by decide) (by decide),pow_one]; decide)
    exact collide hn m79 m19 (by decide) (by norm_num : Nat.Prime 5) (by decide) (unit 5 (by norm_num) (by decide) (by decide)) (by rw [thin _ m79 (by decide) (by decide),pow_one]; decide) (by rw [thin _ m19 (by decide) (by decide),pow_one]; decide)
  have d8 : n.factorization 17 % 16 ≠ 8 := by
    intro hd
    have m18913 := force hn zm (by norm_num : Nat.Prime 18913) (by decide)
      ((show 18913 ∣ 1+17^8 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=8) hd))
    exact square hn m18913 (by norm_num : Nat.Prime 7) (by decide) (unit 7 (by norm_num) (by decide) (by decide)) (by rw [thin _ m18913 (by decide) (by decide),pow_one]; decide)
  have d16 : n.factorization 17 % 32 ≠ 16 := by
    exact bad_index (q:=257) (d:=16) good (by decide) (by decide) (by decide)
  have d32 : n.factorization 17 % 64 ≠ 32 := by
    exact bad_index (q:=1409) (d:=32) good (by decide) (by decide) (by decide)
  have d64 : n.factorization 17 % 128 ≠ 64 := by
    exact bad_index (q:=138497) (d:=64) good (by decide) (by decide) (by decide)
  have d128 : n.factorization 17 % 256 ≠ 128 := by
    exact bad_index (q:=3329) (d:=128) good (by decide) (by decide) (by decide)
  have d8192 : n.factorization 17 % 16384 ≠ 8192 := by
    exact bad_index (q:=65537) (d:=8192) good (by decide) (by decide) (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char)
  refine ⟨?_,d8192⟩
  have b2 : 2 ∣ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=1) (one_dvd _) d1
  have b4 : 4 ∣ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=2) b2 d2
  have b8 : 8 ∣ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=4) b4 d4
  have b16 : 16 ∣ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=8) b8 d8
  have b32 : 32 ∣ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=16) b16 d16
  have b64 : 64 ∣ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=32) b32 d32
  have b128 : 128 ∣ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=64) b64 d64
  have b256 : 256 ∣ n.factorization 17 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=128) b128 d128
  exact b256

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem sieve19 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=19)
    (good : ∀ q : ℕ, q.Prime → q≠2 → q ∣ 1+19^n.factorization 19 → q%3=1) :
    4096 ∣ n.factorization 19 ∧ n.factorization 19%32768≠16384 := by
  obtain ⟨zd,thin⟩ := simple_of_unique_repeated hn.2.ne' unique
  have zm := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),zd,hn.2.ne'⟩
  have unit (q : ℕ) (pr : q.Prime) (q2 : q≠2) (qz : q≠19) : n.factorization q ≤ 1 := by
    by_contra! h
    exact qz ((unique q).mp ⟨pr,q2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  have d1 : n.factorization 19 % 2 ≠ 1 := by
    exact bad_index (q:=5) (d:=1) good (by decide) (by decide) (by decide)
  have d2 : n.factorization 19 % 4 ≠ 2 := by
    intro hd
    have m181 := force hn zm (by norm_num : Nat.Prime 181) (by decide)
      ((show 181 ∣ 1+19^2 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=2) hd))
    have m13 := force hn m181 (by norm_num : Nat.Prime 13) (by decide) (by rw [thin _ m181 (by decide) (by decide),pow_one]; decide)
    exact collide hn m13 m181 (by decide) (by norm_num : Nat.Prime 7) (by decide) (unit 7 (by norm_num) (by decide) (by decide)) (by rw [thin _ m13 (by decide) (by decide),pow_one]; decide) (by rw [thin _ m181 (by decide) (by decide),pow_one]; decide)
  have d4 : n.factorization 19 % 8 ≠ 4 := by
    exact bad_index (q:=17) (d:=4) good (by decide) (by decide) (by decide)
  have d8 : n.factorization 19 % 16 ≠ 8 := by
    intro hd
    have m563377 := force hn zm (by norm_num : Nat.Prime 563377) (by decide)
      ((show 563377 ∣ 1+19^8 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=8) hd))
    have m2789 := force hn m563377 (by norm_num : Nat.Prime 2789) (by decide) (by rw [thin _ m563377 (by decide) (by decide),pow_one]; decide)
    exact square hn m2789 (by norm_num : Nat.Prime 3) (by decide) (unit 3 (by norm_num) (by decide) (by decide)) (by rw [thin _ m2789 (by decide) (by decide),pow_one]; decide)
  have d16 : n.factorization 19 % 32 ≠ 16 := by
    intro hd
    have m97 := force hn zm (by norm_num : Nat.Prime 97) (by decide)
      ((show 97 ∣ 1+19^16 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=16) hd))
    exact square hn m97 (by norm_num : Nat.Prime 7) (by decide) (unit 7 (by norm_num) (by decide) (by decide)) (by rw [thin _ m97 (by decide) (by decide),pow_one]; decide)
  have d32 : n.factorization 19 % 64 ≠ 32 := by
    intro hd
    have m151681 := force hn zm (by norm_num : Nat.Prime 151681) (by decide)
      ((show 151681 ∣ 1+19^32 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=32) hd))
    have m149 := force hn m151681 (by norm_num : Nat.Prime 149) (by decide) (by rw [thin _ m151681 (by decide) (by decide),pow_one]; decide)
    exact square hn m149 (by norm_num : Nat.Prime 5) (by decide) (unit 5 (by norm_num) (by decide) (by decide)) (by rw [thin _ m149 (by decide) (by decide),pow_one]; decide)
  have d64 : n.factorization 19 % 128 ≠ 64 := by
    intro hd
    have m36097 := force hn zm (by norm_num : Nat.Prime 36097) (by decide)
      ((show 36097 ∣ 1+19^64 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=64) hd))
    have m18049 := force hn m36097 (by norm_num : Nat.Prime 18049) (by decide) (by rw [thin _ m36097 (by decide) (by decide),pow_one]; decide)
    exact square hn m18049 (by norm_num : Nat.Prime 5) (by decide) (unit 5 (by norm_num) (by decide) (by decide)) (by rw [thin _ m18049 (by decide) (by decide),pow_one]; decide)
  have d128 : n.factorization 19 % 256 ≠ 128 := by
    exact bad_index (q:=257) (d:=128) good (by decide) (by decide) (by decide)
  have d256 : n.factorization 19 % 512 ≠ 256 := by
    intro hd
    have m23258113 := force hn zm (by norm_num : Nat.Prime 23258113) (by decide)
      ((show 23258113 ∣ 1+19^256 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=256) hd))
    have m587 := force hn m23258113 (by norm_num : Nat.Prime 587) (by decide) (by rw [thin _ m23258113 (by decide) (by decide),pow_one]; decide)
    exact square hn m587 (by norm_num : Nat.Prime 7) (by decide) (unit 7 (by norm_num) (by decide) (by decide)) (by rw [thin _ m587 (by decide) (by decide),pow_one]; decide)
  have d512 : n.factorization 19 % 1024 ≠ 512 := by
    exact bad_index (q:=2191178753) (d:=512) good (by decide) (by decide) (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char)
  have d1024 : n.factorization 19 % 2048 ≠ 1024 := by
    intro hd
    have m786433 := force hn zm (by norm_num : Nat.Prime 786433) (by decide)
      ((show 786433 ∣ 1+19^1024 by decide).trans (one_add_pow_dvd_of_odd_mul (e0:=1024) hd))
    have m35747 := force hn m786433 (by norm_num : Nat.Prime 35747) (by decide) (by rw [thin _ m786433 (by decide) (by decide),pow_one]; decide)
    exact square hn m35747 (by norm_num : Nat.Prime 3) (by decide) (unit 3 (by norm_num) (by decide) (by decide)) (by rw [thin _ m35747 (by decide) (by decide),pow_one]; decide)
  have d2048 : n.factorization 19 % 4096 ≠ 2048 := by
    exact bad_index (q:=286721) (d:=2048) good (by decide) (by decide) (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char)
  have d16384 : n.factorization 19 % 32768 ≠ 16384 := by
    exact bad_index (q:=65537) (d:=16384) good (by decide) (by decide) (by apply (ZMod.natCast_eq_zero_iff _ _).mp; push_cast; reduce_mod_char)
  refine ⟨?_,d16384⟩
  have b2 : 2 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=1) (one_dvd _) d1
  have b4 : 4 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=2) b2 d2
  have b8 : 8 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=4) b4 d4
  have b16 : 16 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=8) b8 d8
  have b32 : 32 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=16) b16 d16
  have b64 : 64 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=32) b32 d32
  have b128 : 128 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=64) b64 d64
  have b256 : 256 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=128) b128 d128
  have b512 : 512 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=256) b256 d256
  have b1024 : 1024 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=512) b512 d512
  have b2048 : 2048 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=1024) b1024 d1024
  have b4096 : 4096 ∣ n.factorization 19 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.double_dvd (d:=2048) b2048 d2048
  exact b4096

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7,31} : Finset ℕ),
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) → padicValNat 2 n ≤ 31

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11, 17, 19} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + z ^ n.factorization z → q % 3 = 1) →
    (z = 11 → Even (n.factorization z) ∧ n.factorization z % 16 ≠ 8 ∧
      n.factorization z % 32 ≠ 16 ∧ n.factorization z % 64 ≠ 32 ∧ n.factorization z % 65536 ≠ 32768) →
    (z = 17 → 256 ∣ n.factorization z ∧ n.factorization z % 16384 ≠ 8192) →
    (z = 19 → 4096 ∣ n.factorization z ∧ n.factorization z % 32768 ≠ 16384) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.H1 := by
  rintro h731 ⟨A,hA⟩
  refine ⟨max 31 A,?_⟩
  intro n hn z mem unique he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hr good
  by_cases pair : z=7 ∨ z=31
  · exact (h731 n hn z (by simpa using pair) unique).trans (le_max_left _ _)
  have rest : z∈({11,17,19}:Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢
    rcases mem with h|h|h|h|h
    · exact (pair (Or.inl h)).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (pair (Or.inr h)).elim
  exact (hA n hn z rest unique he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hr good
    (fun h => by subst z; exact sieve11 hn unique good)
    (fun h => by subst z; exact sieve17 hn unique good)
    (fun h => by subst z; exact sieve19 hn unique good)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R2
