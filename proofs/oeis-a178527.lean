import OMAStatements.S_oeis_a178527
import Mathlib

/-!
At `x = 607` the four counting functions in OEIS A178527, Conjecture (2),
give `C(x) = 27`, `A(x) = 29`, `c(x) = 7`, and `π(x) = 111`. The
counting certificate checks disjoint intervals and then adds their totals.
Source: https://oeis.org/A178527.
-/

open OMA.S_oeis_a178527

private theorem filter_range_split (P : ℕ → Prop) [DecidablePred P]
    (i j : ℕ) (h : i ≤ j) :
    ((Finset.range j).filter P).card =
      ((Finset.range i).filter P).card + ((Finset.Ico i j).filter P).card := by
  have hs : Finset.range j = Finset.range i ∪ Finset.Ico i j := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hs, Finset.filter_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro a h₁ h₂
  have hm := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
  have hm' := (Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1).1
  omega


private def testPrime (n : ℕ) : Prop :=
  2 ≤ n ∧
  (n ≤ 2 ∨ n % 2 ≠ 0) ∧ (n ≤ 3 ∨ n % 3 ≠ 0) ∧
  (n ≤ 5 ∨ n % 5 ≠ 0) ∧ (n ≤ 7 ∨ n % 7 ≠ 0) ∧
  (n ≤ 11 ∨ n % 11 ≠ 0) ∧ (n ≤ 13 ∨ n % 13 ≠ 0) ∧
  (n ≤ 17 ∨ n % 17 ≠ 0) ∧ (n ≤ 19 ∨ n % 19 ≠ 0) ∧
  (n ≤ 23 ∨ n % 23 ≠ 0)

private instance (n : ℕ) : Decidable (testPrime n) := by
  unfold testPrime
  infer_instance

private def testPair (n : ℕ) : Prop := testPrime n ∧ testPrime (n+4)

private instance (n : ℕ) : Decidable (testPair n) := by
  unfold testPair
  infer_instance

private theorem prime_iff_test (n : ℕ) (hn : n ≤ 611) :
    n.Prime ↔ testPrime n := by
  constructor
  · intro hp
    have ht (d : ℕ) (hd : 2 ≤ d) : n ≤ d ∨ n % d ≠ 0 := by
      by_cases h : n % d = 0
      · left
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with q | q
        · omega
        · omega
      · exact Or.inr h
    exact ⟨hp.two_le, ht 2 (by decide), ht 3 (by decide), ht 5 (by decide),
      ht 7 (by decide), ht 11 (by decide), ht 13 (by decide),
      ht 17 (by decide), ht 19 (by decide), ht 23 (by decide)⟩
  · intro ht
    by_contra! h
    have h2 := ht.1
    let d := n.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hd2 := hd.two_le
    have hdd : d ∣ n := Nat.minFac_dvd n
    have hsq : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) h
    have hd24 : d ≤ 24 := by
      by_contra! hh
      have hh' : 25^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hdl : d < n := by
      apply lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdd)
      intro he
      exact h (he ▸ hd)
    have hm := Nat.mod_eq_zero_of_dvd hdd
    have hdlist : d=2 ∨ d=3 ∨ d=5 ∨ d=7 ∨ d=11 ∨ d=13 ∨ d=17 ∨ d=19 ∨ d=23 := by
      interval_cases d <;> first | decide | exact absurd hd (by decide)
    rcases ht with ⟨_,h2,h3,h5,h7,h11,h13,h17,h19,h23⟩
    rcases hdlist with hval | hval | hval | hval | hval | hval | hval | hval | hval <;>
      rw [hval] at hm hdl <;> omega

private theorem countPrime_eq_test : count Nat.Prime 607 = count testPrime 607 := by
  unfold count
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  exact prime_iff_test p (by have := Finset.mem_range.mp hp; omega)

private theorem countPair_eq_test : count ordinaryPair 603 = count testPair 603 := by
  unfold count
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  have h := Finset.mem_range.mp hp
  exact and_congr (prime_iff_test p (by omega)) (prime_iff_test (p+4) (by omega))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime0 :
    ((Finset.Ico 0 32).filter testPrime).card = 11 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime32 :
    ((Finset.Ico 32 64).filter testPrime).card = 7 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime64 :
    ((Finset.Ico 64 96).filter testPrime).card = 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime96 :
    ((Finset.Ico 96 128).filter testPrime).card = 7 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime128 :
    ((Finset.Ico 128 160).filter testPrime).card = 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime160 :
    ((Finset.Ico 160 192).filter testPrime).card = 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime192 :
    ((Finset.Ico 192 224).filter testPrime).card = 5 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime224 :
    ((Finset.Ico 224 256).filter testPrime).card = 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime256 :
    ((Finset.Ico 256 288).filter testPrime).card = 7 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime288 :
    ((Finset.Ico 288 320).filter testPrime).card = 5 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime320 :
    ((Finset.Ico 320 352).filter testPrime).card = 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime352 :
    ((Finset.Ico 352 384).filter testPrime).card = 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime384 :
    ((Finset.Ico 384 416).filter testPrime).card = 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime416 :
    ((Finset.Ico 416 448).filter testPrime).card = 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime448 :
    ((Finset.Ico 448 480).filter testPrime).card = 6 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime480 :
    ((Finset.Ico 480 512).filter testPrime).card = 5 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime512 :
    ((Finset.Ico 512 544).filter testPrime).card = 3 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime544 :
    ((Finset.Ico 544 576).filter testPrime).card = 5 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPrime576 :
    ((Finset.Ico 576 608).filter testPrime).card = 6 := by
  decide +kernel

private theorem countPrime : count Nat.Prime 607 = 111 := by
  rw [countPrime_eq_test]
  change ((Finset.range 608).filter testPrime).card = 111
  rw [filter_range_split testPrime 576 608 (by decide), blockPrime576]
  rw [filter_range_split testPrime 544 576 (by decide), blockPrime544]
  rw [filter_range_split testPrime 512 544 (by decide), blockPrime512]
  rw [filter_range_split testPrime 480 512 (by decide), blockPrime480]
  rw [filter_range_split testPrime 448 480 (by decide), blockPrime448]
  rw [filter_range_split testPrime 416 448 (by decide), blockPrime416]
  rw [filter_range_split testPrime 384 416 (by decide), blockPrime384]
  rw [filter_range_split testPrime 352 384 (by decide), blockPrime352]
  rw [filter_range_split testPrime 320 352 (by decide), blockPrime320]
  rw [filter_range_split testPrime 288 320 (by decide), blockPrime288]
  rw [filter_range_split testPrime 256 288 (by decide), blockPrime256]
  rw [filter_range_split testPrime 224 256 (by decide), blockPrime224]
  rw [filter_range_split testPrime 192 224 (by decide), blockPrime192]
  rw [filter_range_split testPrime 160 192 (by decide), blockPrime160]
  rw [filter_range_split testPrime 128 160 (by decide), blockPrime128]
  rw [filter_range_split testPrime 96 128 (by decide), blockPrime96]
  rw [filter_range_split testPrime 64 96 (by decide), blockPrime64]
  rw [filter_range_split testPrime 32 64 (by decide), blockPrime32]
  rw [filter_range_split testPrime 0 32 (by decide), blockPrime0]
  norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair0 :
    ((Finset.Ico 0 32).filter testPair).card = 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair32 :
    ((Finset.Ico 32 64).filter testPair).card = 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair64 :
    ((Finset.Ico 64 96).filter testPair).card = 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair96 :
    ((Finset.Ico 96 128).filter testPair).card = 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair128 :
    ((Finset.Ico 128 160).filter testPair).card = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair160 :
    ((Finset.Ico 160 192).filter testPair).card = 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair192 :
    ((Finset.Ico 192 224).filter testPair).card = 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair224 :
    ((Finset.Ico 224 256).filter testPair).card = 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair256 :
    ((Finset.Ico 256 288).filter testPair).card = 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair288 :
    ((Finset.Ico 288 320).filter testPair).card = 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair320 :
    ((Finset.Ico 320 352).filter testPair).card = 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair352 :
    ((Finset.Ico 352 384).filter testPair).card = 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair384 :
    ((Finset.Ico 384 416).filter testPair).card = 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair416 :
    ((Finset.Ico 416 448).filter testPair).card = 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair448 :
    ((Finset.Ico 448 480).filter testPair).card = 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair480 :
    ((Finset.Ico 480 512).filter testPair).card = 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair512 :
    ((Finset.Ico 512 544).filter testPair).card = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair544 :
    ((Finset.Ico 544 576).filter testPair).card = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem blockPair576 :
    ((Finset.Ico 576 604).filter testPair).card = 0 := by
  decide +kernel

private theorem countPair : count ordinaryPair 603 = 27 := by
  rw [countPair_eq_test]
  change ((Finset.range 604).filter testPair).card = 27
  rw [filter_range_split testPair 576 604 (by decide), blockPair576]
  rw [filter_range_split testPair 544 576 (by decide), blockPair544]
  rw [filter_range_split testPair 512 544 (by decide), blockPair512]
  rw [filter_range_split testPair 480 512 (by decide), blockPair480]
  rw [filter_range_split testPair 448 480 (by decide), blockPair448]
  rw [filter_range_split testPair 416 448 (by decide), blockPair416]
  rw [filter_range_split testPair 384 416 (by decide), blockPair384]
  rw [filter_range_split testPair 352 384 (by decide), blockPair352]
  rw [filter_range_split testPair 320 352 (by decide), blockPair320]
  rw [filter_range_split testPair 288 320 (by decide), blockPair288]
  rw [filter_range_split testPair 256 288 (by decide), blockPair256]
  rw [filter_range_split testPair 224 256 (by decide), blockPair224]
  rw [filter_range_split testPair 192 224 (by decide), blockPair192]
  rw [filter_range_split testPair 160 192 (by decide), blockPair160]
  rw [filter_range_split testPair 128 160 (by decide), blockPair128]
  rw [filter_range_split testPair 96 128 (by decide), blockPair96]
  rw [filter_range_split testPair 64 96 (by decide), blockPair64]
  rw [filter_range_split testPair 32 64 (by decide), blockPair32]
  rw [filter_range_split testPair 0 32 (by decide), blockPair0]
  norm_num

private theorem primeFactors_prod (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) :
    ps.prod.primeFactors = ps.toFinset := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have pp := hp p (by simp)
    have hs : ∀ q ∈ ps, q.Prime := fun q hq => hp q (by simp [hq])
    have hne : ps.prod ≠ 0 := List.prod_ne_zero (fun hz => (hs 0 hz).ne_zero rfl)
    rw [List.prod_cons, Nat.primeFactors_mul pp.ne_zero hne, pp.primeFactors, ih hs]
    simp

private theorem factor_count (m k : ℕ) (ps : List ℕ) (hm : ps.prod = m)
    (hp : ∀ p ∈ ps, p.Prime) (hk : ps.toFinset.card = k) :
    m.primeFactors.card = k := by
  rw [← hm, primeFactors_prod ps hp, hk]

private def supported : Finset ℕ := {103, 107, 163, 167, 193, 197, 229, 233, 257, 271, 283, 313, 317, 347, 359, 383, 397, 401, 431, 433, 457, 463, 467, 523, 557, 563, 587, 593, 607}

private def excluded : Finset ℕ := {3, 7, 13, 19, 37, 43, 67, 79, 97, 109, 127, 223, 277, 307, 349, 379, 439, 457, 487, 499}

private theorem factors1 : (1 : ℕ).primeFactors.card = 0 := by
  exact factor_count 1 0 []
    (by decide) (by decide +kernel) (by decide)

private theorem factors5 : (5 : ℕ).primeFactors.card = 1 := by
  exact factor_count 5 1 [5]
    (by decide) (by decide +kernel) (by decide)

private theorem factors9 : (9 : ℕ).primeFactors.card = 1 := by
  exact factor_count 9 1 [3, 3]
    (by decide) (by decide +kernel) (by decide)

private theorem factors11 : (11 : ℕ).primeFactors.card = 1 := by
  exact factor_count 11 1 [11]
    (by decide) (by decide +kernel) (by decide)

private theorem factors15 : (15 : ℕ).primeFactors.card = 2 := by
  exact factor_count 15 2 [3, 5]
    (by decide) (by decide +kernel) (by decide)

private theorem factors17 : (17 : ℕ).primeFactors.card = 1 := by
  exact factor_count 17 1 [17]
    (by decide) (by decide +kernel) (by decide)

private theorem factors21 : (21 : ℕ).primeFactors.card = 2 := by
  exact factor_count 21 2 [3, 7]
    (by decide) (by decide +kernel) (by decide)

private theorem factors35 : (35 : ℕ).primeFactors.card = 2 := by
  exact factor_count 35 2 [5, 7]
    (by decide) (by decide +kernel) (by decide)

private theorem factors39 : (39 : ℕ).primeFactors.card = 2 := by
  exact factor_count 39 2 [3, 13]
    (by decide) (by decide +kernel) (by decide)

private theorem factors41 : (41 : ℕ).primeFactors.card = 1 := by
  exact factor_count 41 1 [41]
    (by decide) (by decide +kernel) (by decide)

private theorem factors45 : (45 : ℕ).primeFactors.card = 2 := by
  exact factor_count 45 2 [3, 3, 5]
    (by decide) (by decide +kernel) (by decide)

private theorem factors65 : (65 : ℕ).primeFactors.card = 2 := by
  exact factor_count 65 2 [5, 13]
    (by decide) (by decide +kernel) (by decide)

private theorem factors69 : (69 : ℕ).primeFactors.card = 2 := by
  exact factor_count 69 2 [3, 23]
    (by decide) (by decide +kernel) (by decide)

private theorem factors77 : (77 : ℕ).primeFactors.card = 2 := by
  exact factor_count 77 2 [7, 11]
    (by decide) (by decide +kernel) (by decide)

private theorem factors81 : (81 : ℕ).primeFactors.card = 1 := by
  exact factor_count 81 1 [3, 3, 3, 3]
    (by decide) (by decide +kernel) (by decide)

private theorem factors95 : (95 : ℕ).primeFactors.card = 2 := by
  exact factor_count 95 2 [5, 19]
    (by decide) (by decide +kernel) (by decide)

private theorem factors99 : (99 : ℕ).primeFactors.card = 2 := by
  exact factor_count 99 2 [3, 3, 11]
    (by decide) (by decide +kernel) (by decide)

private theorem factors105 : (105 : ℕ).primeFactors.card = 3 := by
  exact factor_count 105 3 [3, 5, 7]
    (by decide) (by decide +kernel) (by decide)

private theorem factors107 : (107 : ℕ).primeFactors.card = 1 := by
  exact factor_count 107 1 [107]
    (by decide) (by decide +kernel) (by decide)

private theorem factors111 : (111 : ℕ).primeFactors.card = 2 := by
  exact factor_count 111 2 [3, 37]
    (by decide) (by decide +kernel) (by decide)

private theorem factors125 : (125 : ℕ).primeFactors.card = 1 := by
  exact factor_count 125 1 [5, 5, 5]
    (by decide) (by decide +kernel) (by decide)

private theorem factors129 : (129 : ℕ).primeFactors.card = 2 := by
  exact factor_count 129 2 [3, 43]
    (by decide) (by decide +kernel) (by decide)

private theorem factors165 : (165 : ℕ).primeFactors.card = 3 := by
  exact factor_count 165 3 [3, 5, 11]
    (by decide) (by decide +kernel) (by decide)

private theorem factors195 : (195 : ℕ).primeFactors.card = 3 := by
  exact factor_count 195 3 [3, 5, 13]
    (by decide) (by decide +kernel) (by decide)

private theorem factors221 : (221 : ℕ).primeFactors.card = 2 := by
  exact factor_count 221 2 [13, 17]
    (by decide) (by decide +kernel) (by decide)

private theorem factors225 : (225 : ℕ).primeFactors.card = 2 := by
  exact factor_count 225 2 [3, 3, 5, 5]
    (by decide) (by decide +kernel) (by decide)

private theorem factors231 : (231 : ℕ).primeFactors.card = 3 := by
  exact factor_count 231 3 [3, 7, 11]
    (by decide) (by decide +kernel) (by decide)

private theorem factors255 : (255 : ℕ).primeFactors.card = 3 := by
  exact factor_count 255 3 [3, 5, 17]
    (by decide) (by decide +kernel) (by decide)

private theorem factors273 : (273 : ℕ).primeFactors.card = 3 := by
  exact factor_count 273 3 [3, 7, 13]
    (by decide) (by decide +kernel) (by decide)

private theorem factors275 : (275 : ℕ).primeFactors.card = 2 := by
  exact factor_count 275 2 [5, 5, 11]
    (by decide) (by decide +kernel) (by decide)

private theorem factors279 : (279 : ℕ).primeFactors.card = 2 := by
  exact factor_count 279 2 [3, 3, 31]
    (by decide) (by decide +kernel) (by decide)

private theorem factors285 : (285 : ℕ).primeFactors.card = 3 := by
  exact factor_count 285 3 [3, 5, 19]
    (by decide) (by decide +kernel) (by decide)

private theorem factors305 : (305 : ℕ).primeFactors.card = 2 := by
  exact factor_count 305 2 [5, 61]
    (by decide) (by decide +kernel) (by decide)

private theorem factors309 : (309 : ℕ).primeFactors.card = 2 := by
  exact factor_count 309 2 [3, 103]
    (by decide) (by decide +kernel) (by decide)

private theorem factors315 : (315 : ℕ).primeFactors.card = 3 := by
  exact factor_count 315 3 [3, 3, 5, 7]
    (by decide) (by decide +kernel) (by decide)

private theorem factors345 : (345 : ℕ).primeFactors.card = 3 := by
  exact factor_count 345 3 [3, 5, 23]
    (by decide) (by decide +kernel) (by decide)

private theorem factors347 : (347 : ℕ).primeFactors.card = 1 := by
  exact factor_count 347 1 [347]
    (by decide) (by decide +kernel) (by decide)

private theorem factors351 : (351 : ℕ).primeFactors.card = 2 := by
  exact factor_count 351 2 [3, 3, 3, 13]
    (by decide) (by decide +kernel) (by decide)

private theorem factors357 : (357 : ℕ).primeFactors.card = 3 := by
  exact factor_count 357 3 [3, 7, 17]
    (by decide) (by decide +kernel) (by decide)

private theorem factors377 : (377 : ℕ).primeFactors.card = 2 := by
  exact factor_count 377 2 [13, 29]
    (by decide) (by decide +kernel) (by decide)

private theorem factors381 : (381 : ℕ).primeFactors.card = 2 := by
  exact factor_count 381 2 [3, 127]
    (by decide) (by decide +kernel) (by decide)

private theorem factors385 : (385 : ℕ).primeFactors.card = 3 := by
  exact factor_count 385 3 [5, 7, 11]
    (by decide) (by decide +kernel) (by decide)

private theorem factors399 : (399 : ℕ).primeFactors.card = 3 := by
  exact factor_count 399 3 [3, 7, 19]
    (by decide) (by decide +kernel) (by decide)

private theorem factors429 : (429 : ℕ).primeFactors.card = 3 := by
  exact factor_count 429 3 [3, 11, 13]
    (by decide) (by decide +kernel) (by decide)

private theorem factors435 : (435 : ℕ).primeFactors.card = 3 := by
  exact factor_count 435 3 [3, 5, 29]
    (by decide) (by decide +kernel) (by decide)

private theorem factors437 : (437 : ℕ).primeFactors.card = 2 := by
  exact factor_count 437 2 [19, 23]
    (by decide) (by decide +kernel) (by decide)

private theorem factors441 : (441 : ℕ).primeFactors.card = 2 := by
  exact factor_count 441 2 [3, 3, 7, 7]
    (by decide) (by decide +kernel) (by decide)

private theorem factors455 : (455 : ℕ).primeFactors.card = 3 := by
  exact factor_count 455 3 [5, 7, 13]
    (by decide) (by decide +kernel) (by decide)

private theorem factors459 : (459 : ℕ).primeFactors.card = 2 := by
  exact factor_count 459 2 [3, 3, 3, 17]
    (by decide) (by decide +kernel) (by decide)

private theorem factors463 : (463 : ℕ).primeFactors.card = 1 := by
  exact factor_count 463 1 [463]
    (by decide) (by decide +kernel) (by decide)

private theorem factors465 : (465 : ℕ).primeFactors.card = 3 := by
  exact factor_count 465 3 [3, 5, 31]
    (by decide) (by decide +kernel) (by decide)

private theorem factors485 : (485 : ℕ).primeFactors.card = 2 := by
  exact factor_count 485 2 [5, 97]
    (by decide) (by decide +kernel) (by decide)

private theorem factors489 : (489 : ℕ).primeFactors.card = 2 := by
  exact factor_count 489 2 [3, 163]
    (by decide) (by decide +kernel) (by decide)

private theorem factors497 : (497 : ℕ).primeFactors.card = 2 := by
  exact factor_count 497 2 [7, 71]
    (by decide) (by decide +kernel) (by decide)

private theorem factors501 : (501 : ℕ).primeFactors.card = 2 := by
  exact factor_count 501 2 [3, 167]
    (by decide) (by decide +kernel) (by decide)

private theorem factors525 : (525 : ℕ).primeFactors.card = 3 := by
  exact factor_count 525 3 [3, 5, 5, 7]
    (by decide) (by decide +kernel) (by decide)

private theorem factors555 : (555 : ℕ).primeFactors.card = 3 := by
  exact factor_count 555 3 [3, 5, 37]
    (by decide) (by decide +kernel) (by decide)

private theorem factors561 : (561 : ℕ).primeFactors.card = 3 := by
  exact factor_count 561 3 [3, 11, 17]
    (by decide) (by decide +kernel) (by decide)

private theorem factors585 : (585 : ℕ).primeFactors.card = 3 := by
  exact factor_count 585 3 [3, 3, 5, 13]
    (by decide) (by decide +kernel) (by decide)

private theorem factors595 : (595 : ℕ).primeFactors.card = 3 := by
  exact factor_count 595 3 [5, 7, 17]
    (by decide) (by decide +kernel) (by decide)

private theorem factors609 : (609 : ℕ).primeFactors.card = 3 := by
  exact factor_count 609 3 [3, 7, 29]
    (by decide) (by decide +kernel) (by decide)

private theorem supported_spec (p : ℕ) (hp : p ∈ supported) :
    p < 608 ∧ inSequence p := by
  simp only [supported, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (105 : ℕ).primeFactors.card
    rw [factors105]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (105 : ℕ).primeFactors.card
    rw [factors105]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (165 : ℕ).primeFactors.card
    rw [factors165]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (165 : ℕ).primeFactors.card
    rw [factors165]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (195 : ℕ).primeFactors.card
    rw [factors195]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (195 : ℕ).primeFactors.card
    rw [factors195]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (231 : ℕ).primeFactors.card
    rw [factors231]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (231 : ℕ).primeFactors.card
    rw [factors231]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (255 : ℕ).primeFactors.card
    rw [factors255]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (273 : ℕ).primeFactors.card
    rw [factors273]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (285 : ℕ).primeFactors.card
    rw [factors285]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (315 : ℕ).primeFactors.card
    rw [factors315]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (315 : ℕ).primeFactors.card
    rw [factors315]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (345 : ℕ).primeFactors.card
    rw [factors345]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (357 : ℕ).primeFactors.card
    rw [factors357]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (385 : ℕ).primeFactors.card
    rw [factors385]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (399 : ℕ).primeFactors.card
    rw [factors399]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (399 : ℕ).primeFactors.card
    rw [factors399]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (429 : ℕ).primeFactors.card
    rw [factors429]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (435 : ℕ).primeFactors.card
    rw [factors435]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (455 : ℕ).primeFactors.card
    rw [factors455]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (465 : ℕ).primeFactors.card
    rw [factors465]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (465 : ℕ).primeFactors.card
    rw [factors465]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (525 : ℕ).primeFactors.card
    rw [factors525]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (555 : ℕ).primeFactors.card
    rw [factors555]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (561 : ℕ).primeFactors.card
    rw [factors561]
    decide
  · refine ⟨by decide, by norm_num, Or.inl ?_⟩
    change 2 < (585 : ℕ).primeFactors.card
    rw [factors585]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (595 : ℕ).primeFactors.card
    rw [factors595]
    decide
  · refine ⟨by decide, by norm_num, Or.inr ?_⟩
    change 2 < (609 : ℕ).primeFactors.card
    rw [factors609]
    decide

private theorem excluded_spec (p : ℕ) (hp : p ∈ excluded) :
    p < 604 ∧ ordinaryPair p ∧ ¬ sequencePair p := by
  simp only [excluded, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (1 : ℕ).primeFactors.card ∨ 2 < (5 : ℕ).primeFactors.card at hf
    rw [factors1, factors5] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (5 : ℕ).primeFactors.card ∨ 2 < (9 : ℕ).primeFactors.card at hf
    rw [factors5, factors9] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (11 : ℕ).primeFactors.card ∨ 2 < (15 : ℕ).primeFactors.card at hf
    rw [factors11, factors15] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (17 : ℕ).primeFactors.card ∨ 2 < (21 : ℕ).primeFactors.card at hf
    rw [factors17, factors21] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (35 : ℕ).primeFactors.card ∨ 2 < (39 : ℕ).primeFactors.card at hf
    rw [factors35, factors39] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (41 : ℕ).primeFactors.card ∨ 2 < (45 : ℕ).primeFactors.card at hf
    rw [factors41, factors45] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (65 : ℕ).primeFactors.card ∨ 2 < (69 : ℕ).primeFactors.card at hf
    rw [factors65, factors69] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (77 : ℕ).primeFactors.card ∨ 2 < (81 : ℕ).primeFactors.card at hf
    rw [factors77, factors81] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (95 : ℕ).primeFactors.card ∨ 2 < (99 : ℕ).primeFactors.card at hf
    rw [factors95, factors99] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (107 : ℕ).primeFactors.card ∨ 2 < (111 : ℕ).primeFactors.card at hf
    rw [factors107, factors111] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (125 : ℕ).primeFactors.card ∨ 2 < (129 : ℕ).primeFactors.card at hf
    rw [factors125, factors129] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (221 : ℕ).primeFactors.card ∨ 2 < (225 : ℕ).primeFactors.card at hf
    rw [factors221, factors225] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (275 : ℕ).primeFactors.card ∨ 2 < (279 : ℕ).primeFactors.card at hf
    rw [factors275, factors279] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (305 : ℕ).primeFactors.card ∨ 2 < (309 : ℕ).primeFactors.card at hf
    rw [factors305, factors309] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (347 : ℕ).primeFactors.card ∨ 2 < (351 : ℕ).primeFactors.card at hf
    rw [factors347, factors351] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (377 : ℕ).primeFactors.card ∨ 2 < (381 : ℕ).primeFactors.card at hf
    rw [factors377, factors381] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (437 : ℕ).primeFactors.card ∨ 2 < (441 : ℕ).primeFactors.card at hf
    rw [factors437, factors441] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.2.2
    change 2 < (459 : ℕ).primeFactors.card ∨ 2 < (463 : ℕ).primeFactors.card at hf
    rw [factors459, factors463] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (485 : ℕ).primeFactors.card ∨ 2 < (489 : ℕ).primeFactors.card at hf
    rw [factors485, factors489] at hf
    omega
  · refine ⟨by decide, by norm_num [ordinaryPair], fun h => ?_⟩
    have hf := h.1.2
    change 2 < (497 : ℕ).primeFactors.card ∨ 2 < (501 : ℕ).primeFactors.card at hf
    rw [factors497, factors501] at hf
    omega

private theorem countIn_lower : 29 ≤ count inSequence 607 := by
  have hc : supported.card = 29 := by decide
  rw [← hc]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hbound, hmem⟩ := supported_spec p hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbound,hmem⟩

private theorem countBoth_upper : count sequencePair 603 ≤ 7 := by
  let matched := (Finset.range 604).filter sequencePair
  have hc : excluded.card = 20 := by decide
  have hd : Disjoint matched excluded := Finset.disjoint_left.mpr (by
    intro p hp hbad
    exact (excluded_spec p hbad).2.2 (Finset.mem_filter.mp hp).2)
  have hsub : matched ∪ excluded ⊆ (Finset.range 604).filter ordinaryPair := by
    intro p hp
    rcases Finset.mem_union.mp hp with hgood | hbad
    · obtain ⟨hbound,hp,hq⟩ := Finset.mem_filter.mp hgood
      exact Finset.mem_filter.mpr ⟨hbound,hp.1,hq.1⟩
    · obtain ⟨hbound, hp, _⟩ := excluded_spec p hbad
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbound,hp⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hc] at hcard
  change count sequencePair 603 + 20 ≤ count ordinaryPair 603 at hcard
  rw [countPair] at hcard
  omega

set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178527.main) := by
  intro h
  have hx := h 607 (by decide)
  norm_num only [Nat.reduceSub] at hx
  rw [countPair,countPrime] at hx
  linarith only [hx,countIn_lower,countBoth_upper]

