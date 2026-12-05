import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

/-!
Split the two repeated-prime branches. Successor trees give extra
binary residue vetoes and stronger divisibility of the core exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/- Transfer divisibility at odd-multiple powers to the unitary balance. -/



private theorem prime_no_two {p : ℕ} (hp : p.Prime) (hp2 : p≠2) : ¬p∣2 :=
  fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2

private theorem simple_exp {n z q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (hq : q∈n.primeFactors) (hq2 : q≠2) (hqz : q≠z) :
    n.factorization q=1 := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hL := (hp.dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors hq)
  by_contra! hNot
  have hDvd := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2≤n.factorization q)
  exact hqz ((hRep q).mp ⟨hp,hq2,hDvd⟩)

private theorem prime_mem_of_two_mul {n p : ℕ} (hn : 0<n)
    (hp : p.Prime) (hp2 : p≠2) (hP : p∣2*n) : p∈n.primeFactors :=
  hp.mem_primeFactors ((hp.dvd_mul.mp hP).resolve_left (prime_no_two hp hp2)) hn.ne'

private theorem source_dvd_balance {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q∈n.primeFactors) (hDiv : p∣1+q^n.factorization q) : p∣2*n := by
  have hAll := hDiv.trans (dvd_prod_of_mem (fun r => 1+r^n.factorization r) hq)
  rwa [prod_eq_two_mul hn] at hAll

private theorem source_of_residue {n s d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : s.Prime) (hd : 0<d) (hRes : n.factorization s%(2*d)=d) (hSeed : p∣s^d+1) :
    p∣2*n := by
  let e := n.factorization s
  have hE : e%(2*d)=d := hRes
  have he : 1≤e := hd.trans_le (hE ▸ Nat.mod_le e (2*d))
  have hMem : s∈n.primeFactors :=
    hs.mem_primeFactors ((hs.dvd_iff_one_le_factorization hn.2.ne').mpr he) hn.2.ne'
  apply source_dvd_balance hn hMem
  have hExp : e=d*(2*(e/(2*d))+1) := by
    have hDecomp := Nat.mod_add_div e (2*d)
    rw [hE] at hDecomp
    calc e = d+(2*d)*(e/(2*d)) := hDecomp.symm
         _ = _ := by ring
  have hOdd : Odd (2*(e/(2*d))+1) := ⟨_,rfl⟩
  change p∣1+s^e
  rw [hExp,add_comm,pow_mul]
  exact hSeed.trans (by
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := s^d) (y := 1))

theorem prime_of_residue {n s d p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : s.Prime) (hd : 0<d) (hRes : n.factorization s%(2*d)=d)
    (hp : p.Prime) (hp2 : p≠2) (hSeed : p∣s^d+1) :
    p∈n.primeFactors :=
  prime_mem_of_two_mul hn.2 hp hp2 (source_of_residue hn hs hd hRes hSeed)

theorem prime_of_successor {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ r : ℕ, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (hq : q∈n.primeFactors) (hq2 : q≠2) (hqz : q≠z)
    (hp : p.Prime) (hp2 : p≠2) (hSeed : p∣q+1) :
    p∈n.primeFactors := by
  apply prime_mem_of_two_mul hn.2 hp hp2
  apply source_dvd_balance hn hq
  simpa [simple_exp hn hRep hq hq2 hqz,add_comm] using hSeed

private theorem square_impossible {n z p : ℕ}
    (hRep : ∀ r : ℕ, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (hp : p.Prime) (hp2 : p≠2) (hpz : p≠z) (hSq : p^2∣2*n) : False := by
  have hC := (hp.coprime_iff_not_dvd.mpr (prime_no_two hp hp2)).pow_left 2
  exact hpz ((hRep p).mp ⟨hp,hp2,hC.dvd_of_dvd_mul_left hSq⟩)

theorem residue_square_conflict {n z s p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ r : ℕ, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (hs : s.Prime) (hd : 0<d) (hRes : n.factorization s%(2*d)=d)
    (hp : p.Prime) (hp2 : p≠2) (hpz : p≠z) (hSeed : p^2∣s^d+1) : False :=
  square_impossible hRep hp hp2 hpz (source_of_residue hn hs hd hRes hSeed)

theorem successor_square_conflict {n z q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ r : ℕ, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (hq : q∈n.primeFactors) (hq2 : q≠2) (hqz : q≠z)
    (hp : p.Prime) (hp2 : p≠2) (hpz : p≠z) (hSeed : p^2∣q+1) : False := by
  apply square_impossible hRep hp hp2 hpz
  apply source_dvd_balance hn hq
  simpa [simple_exp hn hRep hq hq2 hqz,add_comm] using hSeed

theorem two_successor_conflict {n z q r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ s : ℕ, s.Prime ∧ s≠2 ∧ s^2∣n ↔ s=z)
    (hq : q∈n.primeFactors) (hr : r∈n.primeFactors)
    (hq2 : q≠2) (hqz : q≠z) (hr2 : r≠2) (hrz : r≠z) (hne : q≠r)
    (hp : p.Prime) (hp2 : p≠2) (hpz : p≠z) (hQ : p∣q+1) (hR : p∣r+1) : False := by
  let G (s : ℕ) := 1+s^n.factorization s
  have hQ' : p∣G q := by simpa [G,simple_exp hn hRep hq hq2 hqz,add_comm] using hQ
  have hR' : p∣G r := by simpa [G,simple_exp hn hRep hr hr2 hrz,add_comm] using hR
  have hErase := hR'.trans (dvd_prod_of_mem G (mem_erase.mpr ⟨hne.symm,hr⟩))
  have hSq : p^2∣∏ s ∈ n.primeFactors, G s := by
    rw [←prod_erase_mul n.primeFactors G hq,pow_two]
    exact Nat.mul_dvd_mul hErase hQ'
  change p^2∣∏ s ∈ n.primeFactors, (1+s^n.factorization s) at hSq
  rw [prod_eq_two_mul hn] at hSq
  exact square_impossible hRep hp hp2 hpz hSq

/- Explicit successor and square certificates for the two repeated-prime branches. -/



private theorem dvd_of_negative_power {r b d : ℕ} (h : (b:ZMod r)^d = -1) :
    r∣b^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [h]

theorem core_17_2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    n.factorization 17 % 4 ≠ 2 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_29 : (29:ℕ)∣17^2+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_29 := prime_of_residue (d := 2) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (29:ℕ).Prime) (by decide) seed_29
  exact two_successor_conflict hn hRep source_5 source_29 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_17_4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    n.factorization 17 % 8 ≠ 4 := by
  intro hRes
  have seed_41761 : (41761:ℕ)∣17^4+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_41761 := prime_of_residue (d := 4) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (41761:ℕ).Prime) (by decide) seed_41761
  have source_19 := prime_of_successor hn hRep source_41761 (by decide) (by decide)
    (by norm_num : (19:ℕ).Prime) (by decide) (by decide)
  have source_157 := prime_of_successor hn hRep source_41761 (by decide) (by decide)
    (by norm_num : (157:ℕ).Prime) (by decide) (by decide)
  have source_79 := prime_of_successor hn hRep source_157 (by decide) (by decide)
    (by norm_num : (79:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_19 source_79 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (5:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_17_8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    n.factorization 17 % 16 ≠ 8 := by
  intro hRes
  have seed_18913 : (18913:ℕ)∣17^8+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_18913 := prime_of_residue (d := 8) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (18913:ℕ).Prime) (by decide) seed_18913
  exact successor_square_conflict hn hRep source_18913 (by decide) (by decide)
    (by norm_num : (7:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_17_16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    n.factorization 17 % 32 ≠ 16 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_257 : (257:ℕ)∣17^16+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_257 := prime_of_residue (d := 16) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (257:ℕ).Prime) (by decide) seed_257
  exact two_successor_conflict hn hRep source_5 source_257 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_17_32 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    n.factorization 17 % 64 ≠ 32 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_1409 : (1409:ℕ)∣17^32+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_1409 := prime_of_residue (d := 32) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (1409:ℕ).Prime) (by decide) seed_1409
  exact two_successor_conflict hn hRep source_5 source_1409 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_17_64 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    n.factorization 17 % 128 ≠ 64 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_769 : (769:ℕ)∣17^64+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_769 := prime_of_residue (d := 64) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (769:ℕ).Prime) (by decide) seed_769
  have source_11 := prime_of_successor hn hRep source_769 (by decide) (by decide)
    (by norm_num : (11:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_11 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_17_128 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    n.factorization 17 % 256 ≠ 128 := by
  intro hRes
  have seed_3329 : (3329:ℕ)∣17^128+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_3329 := prime_of_residue (d := 128) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (3329:ℕ).Prime) (by decide) seed_3329
  exact successor_square_conflict hn hRep source_3329 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_17_4096 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    n.factorization 17 % 8192 ≠ 4096 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_4169729 : (4169729:ℕ)∣17^4096+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_4169729 := prime_of_residue (d := 4096) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (4169729:ℕ).Prime) (by decide) seed_4169729
  exact two_successor_conflict hn hRep source_5 source_4169729 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_17_8192 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    n.factorization 17 % 16384 ≠ 8192 := by
  intro hRes
  have seed_65537 : (65537:ℕ)∣17^8192+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_65537 := prime_of_residue (d := 8192) hn (by norm_num : (17:ℕ).Prime) (by decide) hRes
    (by norm_num : (65537:ℕ).Prime) (by decide) seed_65537
  exact successor_square_conflict hn hRep source_65537 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_table_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    ∀ d ∈ ({2, 4, 8, 16, 32, 64, 128, 4096, 8192} : Finset ℕ), n.factorization 17 % (2*d) ≠ d := by
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core_17_2 hn hRep hFive
  · exact core_17_4 hn hRep
  · exact core_17_8 hn hRep
  · exact core_17_16 hn hRep hFive
  · exact core_17_32 hn hRep hFive
  · exact core_17_64 hn hRep hFive
  · exact core_17_128 hn hRep
  · exact core_17_4096 hn hRep hFive
  · exact core_17_8192 hn hRep


theorem binary_17_12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    padicValNat 2 n % 24 ≠ 12 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_241 : (241:ℕ)∣2^12+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_241 := prime_of_residue (d := 12) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (241:ℕ).Prime) (by decide) seed_241
  exact successor_square_conflict hn hRep source_241 (by decide) (by decide)
    (by norm_num : (11:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_17_20 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    padicValNat 2 n % 40 ≠ 20 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_61681 : (61681:ℕ)∣2^20+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_61681 := prime_of_residue (d := 20) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (61681:ℕ).Prime) (by decide) seed_61681
  have source_30841 := prime_of_successor hn hRep source_61681 (by decide) (by decide)
    (by norm_num : (30841:ℕ).Prime) (by decide) (by decide)
  have source_2203 := prime_of_successor hn hRep source_30841 (by decide) (by decide)
    (by norm_num : (2203:ℕ).Prime) (by decide) (by decide)
  have source_29 := prime_of_successor hn hRep source_2203 (by decide) (by decide)
    (by norm_num : (29:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_29 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_17_44 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    padicValNat 2 n % 88 ≠ 44 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_353 : (353:ℕ)∣2^44+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_353 := prime_of_residue (d := 44) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (353:ℕ).Prime) (by decide) seed_353
  exact two_successor_conflict hn hRep source_5 source_353 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_17_52 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    padicValNat 2 n % 104 ≠ 52 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_858001 : (858001:ℕ)∣2^52+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_858001 := prime_of_residue (d := 52) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (858001:ℕ).Prime) (by decide) seed_858001
  have source_337 := prime_of_successor hn hRep source_858001 (by decide) (by decide)
    (by norm_num : (337:ℕ).Prime) (by decide) (by decide)
  exact successor_square_conflict hn hRep source_337 (by decide) (by decide)
    (by norm_num : (13:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_17_68 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    padicValNat 2 n % 136 ≠ 68 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_354689 : (354689:ℕ)∣2^68+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_354689 := prime_of_residue (d := 68) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (354689:ℕ).Prime) (by decide) seed_354689
  exact successor_square_conflict hn hRep source_354689 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_17_124 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    padicValNat 2 n % 248 ≠ 124 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_290657 : (290657:ℕ)∣2^124+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_290657 := prime_of_residue (d := 124) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (290657:ℕ).Prime) (by decide) seed_290657
  exact two_successor_conflict hn hRep source_5 source_290657 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_17_196 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    padicValNat 2 n % 392 ≠ 196 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_7057 : (7057:ℕ)∣2^196+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_7057 := prime_of_residue (d := 196) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (7057:ℕ).Prime) (by decide) seed_7057
  have source_3529 := prime_of_successor hn hRep source_7057 (by decide) (by decide)
    (by norm_num : (3529:ℕ).Prime) (by decide) (by decide)
  have source_353 := prime_of_successor hn hRep source_3529 (by decide) (by decide)
    (by norm_num : (353:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_353 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_17_236 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    padicValNat 2 n % 472 ≠ 236 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_1889 : (1889:ℕ)∣2^236+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_1889 := prime_of_residue (d := 236) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (1889:ℕ).Prime) (by decide) seed_1889
  exact successor_square_conflict hn hRep source_1889 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_17_244 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    padicValNat 2 n % 488 ≠ 244 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_977 : (977:ℕ)∣2^244+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_977 := prime_of_residue (d := 244) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (977:ℕ).Prime) (by decide) seed_977
  exact two_successor_conflict hn hRep source_5 source_977 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_17_316 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    padicValNat 2 n % 632 ≠ 316 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_504337 : (504337:ℕ)∣2^316+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_504337 := prime_of_residue (d := 316) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (504337:ℕ).Prime) (by decide) seed_504337
  have source_252169 := prime_of_successor hn hRep source_504337 (by decide) (by decide)
    (by norm_num : (252169:ℕ).Prime) (by decide) (by decide)
  have source_167 := prime_of_successor hn hRep source_252169 (by decide) (by decide)
    (by norm_num : (167:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_167 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_17_332 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    padicValNat 2 n % 664 ≠ 332 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_11953 : (11953:ℕ)∣2^332+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_11953 := prime_of_residue (d := 332) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (11953:ℕ).Prime) (by decide) seed_11953
  have source_43 := prime_of_successor hn hRep source_11953 (by decide) (by decide)
    (by norm_num : (43:ℕ).Prime) (by decide) (by decide)
  have source_11 := prime_of_successor hn hRep source_43 (by decide) (by decide)
    (by norm_num : (11:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_11 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_17_412 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    padicValNat 2 n % 824 ≠ 412 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_454849 : (454849:ℕ)∣2^412+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_454849 := prime_of_residue (d := 412) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (454849:ℕ).Prime) (by decide) seed_454849
  exact successor_square_conflict hn hRep source_454849 (by decide) (by decide)
    (by norm_num : (5:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_17_436 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17):
    padicValNat 2 n % 872 ≠ 436 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_598193 : (598193:ℕ)∣2^436+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_598193 := prime_of_residue (d := 436) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (598193:ℕ).Prime) (by decide) seed_598193
  exact successor_square_conflict hn hRep source_598193 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_17_452 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    padicValNat 2 n % 904 ≠ 452 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_9041 : (9041:ℕ)∣2^452+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_9041 := prime_of_residue (d := 452) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (9041:ℕ).Prime) (by decide) seed_9041
  exact two_successor_conflict hn hRep source_5 source_9041 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_table_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n):
    ∀ d ∈ ({12, 20, 44, 52, 68, 124, 196, 236, 244, 316, 332, 412, 436, 452} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d := by
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact binary_17_12 hn hRep
  · exact binary_17_20 hn hRep hFive
  · exact binary_17_44 hn hRep hFive
  · exact binary_17_52 hn hRep
  · exact binary_17_68 hn hRep
  · exact binary_17_124 hn hRep hFive
  · exact binary_17_196 hn hRep hFive
  · exact binary_17_236 hn hRep
  · exact binary_17_244 hn hRep hFive
  · exact binary_17_316 hn hRep hFive
  · exact binary_17_332 hn hRep hFive
  · exact binary_17_412 hn hRep
  · exact binary_17_436 hn hRep
  · exact binary_17_452 hn hRep hFive


theorem core_257_2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    n.factorization 257 % 4 ≠ 2 := by
  intro hRes
  have seed : (25:ℕ)∣257^2+1 := dvd_of_negative_power (by reduce_mod_char)
  exact residue_square_conflict (d := 2) hn hRep (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (5:ℕ).Prime) (by decide) (by decide) seed

theorem core_257_4 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    n.factorization 257 % 8 ≠ 4 := by
  intro hRes
  have seed_17 : (17:ℕ)∣257^4+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_17 := prime_of_residue (d := 4) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (17:ℕ).Prime) (by decide) seed_17
  exact successor_square_conflict hn hRep source_17 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_257_8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    n.factorization 257 % 16 ≠ 8 := by
  intro hRes
  have seed_193 : (193:ℕ)∣257^8+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_193 := prime_of_residue (d := 8) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (193:ℕ).Prime) (by decide) seed_193
  have source_97 := prime_of_successor hn hRep source_193 (by decide) (by decide)
    (by norm_num : (97:ℕ).Prime) (by decide) (by decide)
  exact successor_square_conflict hn hRep source_97 (by decide) (by decide)
    (by norm_num : (7:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_257_16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    n.factorization 257 % 32 ≠ 16 := by
  intro hRes
  have seed_97 : (97:ℕ)∣257^16+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_97 := prime_of_residue (d := 16) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (97:ℕ).Prime) (by decide) seed_97
  exact successor_square_conflict hn hRep source_97 (by decide) (by decide)
    (by norm_num : (7:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_257_32 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    n.factorization 257 % 64 ≠ 32 := by
  intro hRes
  have seed_65537 : (65537:ℕ)∣257^32+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_65537 := prime_of_residue (d := 32) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (65537:ℕ).Prime) (by decide) seed_65537
  exact successor_square_conflict hn hRep source_65537 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_257_64 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    n.factorization 257 % 128 ≠ 64 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_769 : (769:ℕ)∣257^64+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_769 := prime_of_residue (d := 64) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (769:ℕ).Prime) (by decide) seed_769
  have source_11 := prime_of_successor hn hRep source_769 (by decide) (by decide)
    (by norm_num : (11:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_11 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_257_128 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    n.factorization 257 % 256 ≠ 128 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_7681 : (7681:ℕ)∣257^128+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_7681 := prime_of_residue (d := 128) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (7681:ℕ).Prime) (by decide) seed_7681
  have source_23 := prime_of_successor hn hRep source_7681 (by decide) (by decide)
    (by norm_num : (23:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_23 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_257_256 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    n.factorization 257 % 512 ≠ 256 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_25601 : (25601:ℕ)∣257^256+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_25601 := prime_of_residue (d := 256) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (25601:ℕ).Prime) (by decide) seed_25601
  exact two_successor_conflict hn hRep source_5 source_25601 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_257_512 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    n.factorization 257 % 1024 ≠ 512 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_40961 : (40961:ℕ)∣257^512+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_40961 := prime_of_residue (d := 512) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (40961:ℕ).Prime) (by decide) seed_40961
  exact two_successor_conflict hn hRep source_5 source_40961 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_257_2048 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    n.factorization 257 % 4096 ≠ 2048 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_114689 : (114689:ℕ)∣257^2048+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_114689 := prime_of_residue (d := 2048) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (114689:ℕ).Prime) (by decide) seed_114689
  exact two_successor_conflict hn hRep source_5 source_114689 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_257_4096 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    n.factorization 257 % 8192 ≠ 4096 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_319489 : (319489:ℕ)∣257^4096+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_319489 := prime_of_residue (d := 4096) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (319489:ℕ).Prime) (by decide) seed_319489
  have source_743 := prime_of_successor hn hRep source_319489 (by decide) (by decide)
    (by norm_num : (743:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_743 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_257_16384 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    n.factorization 257 % 32768 ≠ 16384 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_163841 : (163841:ℕ)∣257^16384+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_163841 := prime_of_residue (d := 16384) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (163841:ℕ).Prime) (by decide) seed_163841
  exact two_successor_conflict hn hRep source_5 source_163841 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_257_32768 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    n.factorization 257 % 65536 ≠ 32768 := by
  intro hRes
  have seed_11272193 : (11272193:ℕ)∣257^32768+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_11272193 := prime_of_residue (d := 32768) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (11272193:ℕ).Prime) (by decide) seed_11272193
  exact successor_square_conflict hn hRep source_11272193 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_257_65536 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    n.factorization 257 % 131072 ≠ 65536 := by
  intro hRes
  have seed_786433 : (786433:ℕ)∣257^65536+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_786433 := prime_of_residue (d := 65536) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (786433:ℕ).Prime) (by decide) seed_786433
  have source_35747 := prime_of_successor hn hRep source_786433 (by decide) (by decide)
    (by norm_num : (35747:ℕ).Prime) (by decide) (by decide)
  exact successor_square_conflict hn hRep source_35747 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem core_257_262144 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    n.factorization 257 % 524288 ≠ 262144 := by
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_26214401 : (26214401:ℕ)∣257^262144+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_26214401 := prime_of_residue (d := 262144) hn (by norm_num : (257:ℕ).Prime) (by decide) hRes
    (by norm_num : (26214401:ℕ).Prime) (by decide) seed_26214401
  exact two_successor_conflict hn hRep source_5 source_26214401 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem core_table_257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    ∀ d ∈ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 2048, 4096, 16384, 32768, 65536, 262144} : Finset ℕ), n.factorization 257 % (2*d) ≠ d := by
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core_257_2 hn hRep
  · exact core_257_4 hn hRep
  · exact core_257_8 hn hRep
  · exact core_257_16 hn hRep
  · exact core_257_32 hn hRep
  · exact core_257_64 hn hRep hFive
  · exact core_257_128 hn hRep hFive
  · exact core_257_256 hn hRep hFive
  · exact core_257_512 hn hRep hFive
  · exact core_257_2048 hn hRep hFive
  · exact core_257_4096 hn hRep hFive
  · exact core_257_16384 hn hRep hFive
  · exact core_257_32768 hn hRep
  · exact core_257_65536 hn hRep
  · exact core_257_262144 hn hRep hFive


theorem binary_257_24 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    padicValNat 2 n % 48 ≠ 24 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_97 : (97:ℕ)∣2^24+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_97 := prime_of_residue (d := 24) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (97:ℕ).Prime) (by decide) seed_97
  exact successor_square_conflict hn hRep source_97 (by decide) (by decide)
    (by norm_num : (7:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_257_88 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    padicValNat 2 n % 176 ≠ 88 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_229153 : (229153:ℕ)∣2^88+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_229153 := prime_of_residue (d := 88) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (229153:ℕ).Prime) (by decide) seed_229153
  have source_114577 := prime_of_successor hn hRep source_229153 (by decide) (by decide)
    (by norm_num : (114577:ℕ).Prime) (by decide) (by decide)
  have source_971 := prime_of_successor hn hRep source_114577 (by decide) (by decide)
    (by norm_num : (971:ℕ).Prime) (by decide) (by decide)
  exact successor_square_conflict hn hRep source_971 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_257_136 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 272 ≠ 136 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_383521 : (383521:ℕ)∣2^136+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_383521 := prime_of_residue (d := 136) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (383521:ℕ).Prime) (by decide) seed_383521
  have source_113 := prime_of_successor hn hRep source_383521 (by decide) (by decide)
    (by norm_num : (113:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_113 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_152 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 304 ≠ 152 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_27361 : (27361:ℕ)∣2^152+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_27361 := prime_of_residue (d := 152) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (27361:ℕ).Prime) (by decide) seed_27361
  have source_13681 := prime_of_successor hn hRep source_27361 (by decide) (by decide)
    (by norm_num : (13681:ℕ).Prime) (by decide) (by decide)
  have source_6841 := prime_of_successor hn hRep source_13681 (by decide) (by decide)
    (by norm_num : (6841:ℕ).Prime) (by decide) (by decide)
  have source_11 := prime_of_successor hn hRep source_6841 (by decide) (by decide)
    (by norm_num : (11:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_11 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_200 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    padicValNat 2 n % 400 ≠ 200 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_1601 : (1601:ℕ)∣2^200+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_1601 := prime_of_residue (d := 200) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (1601:ℕ).Prime) (by decide) seed_1601
  exact successor_square_conflict hn hRep source_1601 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_257_232 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 464 ≠ 232 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_929 : (929:ℕ)∣2^232+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_929 := prime_of_residue (d := 232) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (929:ℕ).Prime) (by decide) seed_929
  exact two_successor_conflict hn hRep source_5 source_929 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_248 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    padicValNat 2 n % 496 ≠ 248 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_8929 : (8929:ℕ)∣2^248+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_8929 := prime_of_residue (d := 248) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (8929:ℕ).Prime) (by decide) seed_8929
  have source_19 := prime_of_successor hn hRep source_8929 (by decide) (by decide)
    (by norm_num : (19:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_8929 source_19 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (5:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_344 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 688 ≠ 344 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_4129 : (4129:ℕ)∣2^344+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_4129 := prime_of_residue (d := 344) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (4129:ℕ).Prime) (by decide) seed_4129
  have source_59 := prime_of_successor hn hRep source_4129 (by decide) (by decide)
    (by norm_num : (59:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_59 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_424 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 848 ≠ 424 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_1697 : (1697:ℕ)∣2^424+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_1697 := prime_of_residue (d := 424) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (1697:ℕ).Prime) (by decide) seed_1697
  exact two_successor_conflict hn hRep source_5 source_1697 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_520 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 1040 ≠ 520 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_2081 : (2081:ℕ)∣2^520+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_2081 := prime_of_residue (d := 520) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (2081:ℕ).Prime) (by decide) seed_2081
  exact two_successor_conflict hn hRep source_5 source_2081 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_712 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    padicValNat 2 n % 1424 ≠ 712 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_290497 : (290497:ℕ)∣2^712+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_290497 := prime_of_residue (d := 712) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (290497:ℕ).Prime) (by decide) seed_290497
  have source_11173 := prime_of_successor hn hRep source_290497 (by decide) (by decide)
    (by norm_num : (11173:ℕ).Prime) (by decide) (by decide)
  have source_37 := prime_of_successor hn hRep source_11173 (by decide) (by decide)
    (by norm_num : (37:ℕ).Prime) (by decide) (by decide)
  have source_151 := prime_of_successor hn hRep source_11173 (by decide) (by decide)
    (by norm_num : (151:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_37 source_151 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (19:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_776 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 1552 ≠ 776 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_782209 : (782209:ℕ)∣2^776+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_782209 := prime_of_residue (d := 776) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (782209:ℕ).Prime) (by decide) seed_782209
  have source_11 := prime_of_successor hn hRep source_782209 (by decide) (by decide)
    (by norm_num : (11:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_11 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_808 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 1616 ≠ 808 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_203617 : (203617:ℕ)∣2^808+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_203617 := prime_of_residue (d := 808) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (203617:ℕ).Prime) (by decide) seed_203617
  have source_1669 := prime_of_successor hn hRep source_203617 (by decide) (by decide)
    (by norm_num : (1669:ℕ).Prime) (by decide) (by decide)
  have source_167 := prime_of_successor hn hRep source_1669 (by decide) (by decide)
    (by norm_num : (167:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_167 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_824 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 1648 ≠ 824 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_19777 : (19777:ℕ)∣2^824+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_19777 := prime_of_residue (d := 824) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (19777:ℕ).Prime) (by decide) seed_19777
  have source_11 := prime_of_successor hn hRep source_19777 (by decide) (by decide)
    (by norm_num : (11:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_11 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_856 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 1712 ≠ 856 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_1489441 : (1489441:ℕ)∣2^856+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_1489441 := prime_of_residue (d := 856) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (1489441:ℕ).Prime) (by decide) seed_1489441
  have source_744721 := prime_of_successor hn hRep source_1489441 (by decide) (by decide)
    (by norm_num : (744721:ℕ).Prime) (by decide) (by decide)
  have source_11 := prime_of_successor hn hRep source_744721 (by decide) (by decide)
    (by norm_num : (11:ℕ).Prime) (by decide) (by decide)
  exact two_successor_conflict hn hRep source_5 source_11 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_257_904 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257):
    padicValNat 2 n % 1808 ≠ 904 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have seed_3617 : (3617:ℕ)∣2^904+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_3617 := prime_of_residue (d := 904) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (3617:ℕ).Prime) (by decide) seed_3617
  exact successor_square_conflict hn hRep source_3617 (by decide) (by decide)
    (by norm_num : (3:ℕ).Prime) (by decide) (by decide) (by decide)

theorem binary_257_920 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    padicValNat 2 n % 1840 ≠ 920 := by
  rw [←Nat.factorization_def n Nat.prime_two]
  intro hRes
  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'
  have seed_18401 : (18401:ℕ)∣2^920+1 := dvd_of_negative_power (by reduce_mod_char)
  have source_18401 := prime_of_residue (d := 920) hn (by norm_num : (2:ℕ).Prime) (by decide) hRes
    (by norm_num : (18401:ℕ).Prime) (by decide) seed_18401
  exact two_successor_conflict hn hRep source_5 source_18401 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num : (3:ℕ).Prime)
    (by decide) (by decide) (by decide) (by decide)

theorem binary_table_257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n):
    ∀ d ∈ ({24, 88, 136, 152, 200, 232, 248, 344, 424, 520, 712, 776, 808, 824, 856, 904, 920} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d := by
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact binary_257_24 hn hRep
  · exact binary_257_88 hn hRep
  · exact binary_257_136 hn hRep hFive
  · exact binary_257_152 hn hRep hFive
  · exact binary_257_200 hn hRep
  · exact binary_257_232 hn hRep hFive
  · exact binary_257_248 hn hRep
  · exact binary_257_344 hn hRep hFive
  · exact binary_257_424 hn hRep hFive
  · exact binary_257_520 hn hRep hFive
  · exact binary_257_712 hn hRep
  · exact binary_257_776 hn hRep hFive
  · exact binary_257_808 hn hRep hFive
  · exact binary_257_824 hn hRep hFive
  · exact binary_257_856 hn hRep hFive
  · exact binary_257_904 hn hRep
  · exact binary_257_920 hn hRep hFive

/- Extract simultaneous divisibility and binary-exponent conditions. -/


private theorem even_of_no_three {z e : ℕ} (hz : (z:ZMod 3) = -1)
    (h : ¬3∣1+z^e) : Even e := by
  by_contra he
  have hOdd := Nat.not_even_iff_odd.mp he
  apply h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [hz,hOdd.neg_one_pow]

private theorem doubling_divisor {e d : ℕ} (h : d∣e) (hVeto : e%(2*d)≠d) :
    2*d∣e := by
  obtain ⟨v,hv⟩ := h
  have hvEven : 2∣v := by
    by_contra hBad
    rw [Nat.dvd_iff_mod_eq_zero] at hBad
    have hvMod : v%2=1 := by omega
    apply hVeto
    rw [hv,Nat.mul_comm 2 d,Nat.mul_mod_mul_left,hvMod]
    simp
  obtain ⟨w,hw⟩ := hvEven
  exact ⟨w,by rw [hv,hw]; ring⟩

theorem core_divisible_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hFive : 5∣n)
    (hNoThree : ¬3∣1+17^n.factorization 17) : 256∣n.factorization 17 := by
  have h2 := even_iff_two_dvd.mp (even_of_no_three (by reduce_mod_char : (17:ZMod 3)=-1) hNoThree)
  have h4 := doubling_divisor h2 (core_17_2 hn hRep hFive)
  have h8 := doubling_divisor h4 (core_17_4 hn hRep)
  have h16 := doubling_divisor h8 (core_17_8 hn hRep)
  have h32 := doubling_divisor h16 (core_17_16 hn hRep hFive)
  have h64 := doubling_divisor h32 (core_17_32 hn hRep hFive)
  have h128 := doubling_divisor h64 (core_17_64 hn hRep hFive)
  exact doubling_divisor h128 (core_17_128 hn hRep)

theorem core_divisible_257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (hFive : 5∣n)
    (hNoThree : ¬3∣1+257^n.factorization 257) : 1024∣n.factorization 257 := by
  have h2 := even_iff_two_dvd.mp (even_of_no_three (by reduce_mod_char : (257:ZMod 3)=-1) hNoThree)
  have h4 := doubling_divisor h2 (core_257_2 hn hRep)
  have h8 := doubling_divisor h4 (core_257_4 hn hRep)
  have h16 := doubling_divisor h8 (core_257_8 hn hRep)
  have h32 := doubling_divisor h16 (core_257_16 hn hRep)
  have h64 := doubling_divisor h32 (core_257_32 hn hRep)
  have h128 := doubling_divisor h64 (core_257_64 hn hRep hFive)
  have h256 := doubling_divisor h128 (core_257_128 hn hRep hFive)
  have h512 := doubling_divisor h256 (core_257_256 hn hRep hFive)
  exact doubling_divisor h512 (core_257_512 hn hRep hFive)

theorem binary_no_three_17 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17)
    (ha : padicValNat 2 n%8=4) : ¬3∣padicValNat 2 n := by
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  exact binary_17_12 hn hRep (by omega)

theorem binary_no_three_257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (ha : padicValNat 2 n%16=8) : ¬3∣padicValNat 2 n := by
  intro h
  rw [Nat.dvd_iff_mod_eq_zero] at h
  exact binary_257_24 hn hRep (by omega)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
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
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    (padicValNat 2 n % 8 = 4 ∧ z = 17) →
    (∀ d ∈ ({76, 116, 164, 268, 284, 56, 296, 536} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    256∣n.factorization z → ¬3∣padicValNat 2 n →
    (∀ d ∈ ({4096, 8192} : Finset ℕ), n.factorization z % (2*d) ≠ d) →
    (∀ d ∈ ({12, 20, 44, 52, 68, 124, 196, 236, 244, 316, 332, 412, 436, 452} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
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
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    (padicValNat 2 n % 16 = 8 ∧ z = 257) →
    (∀ d ∈ ({76, 116, 164, 268, 284, 56, 296, 536} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    1024∣n.factorization z → ¬3∣padicValNat 2 n →
    (∀ d ∈ ({2048, 4096, 16384, 32768, 65536, 262144} : Finset ℕ), n.factorization z % (2*d) ≠ d) →
    (∀ d ∈ ({24, 88, 136, 152, 200, 232, 248, 344, 424, 520, 712, 776, 808, 824, 856, 904, 920} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn z hz h7 hUpper hRep hOdd hExp7 h6 h10 h14 hMod3 h20 h28
    h8 h16 h4096 hDyadic hFive hNoThree hBranch hOld
  rcases hBranch with ⟨ha,rfl⟩ | ⟨ha,rfl⟩
  · have hHigh : ({4096, 8192} : Finset ℕ) ⊆ ({2, 4, 8, 16, 32, 64, 128, 4096, 8192} : Finset ℕ) := by decide
    exact (hA n hn 17 hz h7 hUpper hRep hOdd hExp7 h6 h10 h14 hMod3 h20 h28
      h8 h16 h4096 hDyadic hFive hNoThree ⟨ha,rfl⟩ hOld
      (core_divisible_17 hn hRep hFive hNoThree) (binary_no_three_17 hn hRep ha)
      (fun d hd => core_table_17 hn hRep hFive d (hHigh hd))
      (binary_table_17 hn hRep hFive)).trans (le_max_left _ _)
  · have hHigh : ({2048, 4096, 16384, 32768, 65536, 262144} : Finset ℕ) ⊆ ({2, 4, 8, 16, 32, 64, 128, 256, 512, 2048, 4096, 16384, 32768, 65536, 262144} : Finset ℕ) := by decide
    exact (hB n hn 257 hz h7 hUpper hRep hOdd hExp7 h6 h10 h14 hMod3 h20 h28
      h8 h16 h4096 hDyadic hFive hNoThree ⟨ha,rfl⟩ hOld
      (core_divisible_257 hn hRep hFive hNoThree) (binary_no_three_257 hn hRep ha)
      (fun d hd => core_table_257 hn hRep hFive d (hHigh hd))
      (binary_table_257 hn hRep hFive)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H2_R1
