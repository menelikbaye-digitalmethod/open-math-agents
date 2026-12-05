import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
In the above-one-million supplier branch for 126943, a certified modular sieve
rules out further divisors of the binary exponent divided by eight. The
quotient certificate at 257 follows the sibling argument in PR #45904.

The large supplier's shift either has no further ordinary prime factor, or
has another simple prime factor in the tabulated range or above it. The first
case has the exact form `2^i * 257^j * 126943` with odd `i+j`. In the last
case twice the product of the two ordinary children exceeds 253 billion.
This is a different split from Katsurado's 8191 supplier reduction in #78192.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private abbrev smallTable : List ℕ :=
  [2,3,5,7,19,31,223,257,607,3967,4111,7933,8191,8221,16381,16447,19423,
    32887,37633,63463,63487,126943,131071,155383,253951,262111,263071,263167,
    507901,524221,524287,528391,602143]

private abbrev Ordinary (q : ℕ) : Prop := q.Prime ∧ q ≠ 2 ∧ q ≠ 257

private structure Support (n : ℕ) : Prop where
  seed : ∀ {q}, Ordinary q → q ∣ 2 ^ padicValNat 2 n + 1 → q ∣ n
  child : ∀ {p q}, Ordinary p → Ordinary q → q ∣ n → p ∣ q + 1 → p ∣ n
  unique : ∀ {p q s}, Ordinary p → Ordinary q → Ordinary s → q ∣ n → s ∣ n →
    p ∣ q + 1 → p ∣ s + 1 → q = s
  noSquare : ∀ {p q}, Ordinary p → Ordinary q → q ∣ n → ¬ p * p ∣ q + 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257) : Support n := by
  let P := (n.primeFactors.erase 2).filter fun p => p ∉ ({257} : Finset ℕ)
  obtain ⟨dz, hs⟩ := simple_of_unique_repeated hn.2.ne' hu
  have pp : Nat.Prime 257 := by norm_num
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨pp, dz, hn.2.ne'⟩)
    (by decide) hs
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hcore : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) := by
    intro c hc hd
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc pp).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨child, seed, unique, _, _, noSquare, _⟩ := facts hP hcore E
  have toP {q : ℕ} (hq : Ordinary q) (hqDvd : q ∣ n) : q ∈ P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hq.2.1, Nat.mem_primeFactors.mpr ⟨hq.1, hqDvd, hn.2.ne'⟩⟩,
      fun h => hq.2.2 (mem_singleton.mp h)⟩
  have fromP {q : ℕ} (hq : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hq).1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq hd
    exact fromP (seed q hq.1 hq.2.1 (by simpa using hq.2.2) hd)
  · intro p q hp hq hqn hd
    exact fromP (child p hp.1 hp.2.1 (by simpa using hp.2.2) q (toP hq hqn) hd)
  · intro p q s hp hq hs hqn hsn hd hds
    exact unique p hp.1 hp.2.1 (by simpa using hp.2.2) q (toP hq hqn) s (toP hs hsn) hd hds
  · intro p q hp hq hqn
    exact noSquare p hp.1 hp.2.1 (by simpa using hp.2.2) q (toP hq hqn)

private abbrev direct : List (ℕ × ℕ) :=
  [(257,(2 ^ (8*257) + 1) / 257^2),(547,1452833),(607,16180193),(719,26321153),
   (821,1287329),(857,3647393),
   (887,20635169),(1151,16611233),(1213,28374497),(1223,2152481),(1237,8035553),
   (1289,15014273),(1319,7892897),(1471,6590081),(1523,5897057)]

private abbrev missing : List (ℕ × ℕ × ℕ) :=
  [(179,6925153,17),(787,22741153,1109),(877,14565217,43),(1013,3792673,181)]

private abbrev occupied : List (ℕ × ℕ × ℕ × ℕ) :=
  [(271,24403009,5,19),(281,330590881,31,3967),
   (971,13329889,5,19),(1229,3539521,7,223)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem directChecked : direct.all (fun ⟨s,q⟩ =>
    decide (0 < q ∧ q % 3 = 2 ∧ ¬ 2 ∣ q ∧ ¬ 257 ∣ q ∧ q ∣ 2 ^ (8*s) + 1)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem missingChecked : missing.all (fun ⟨s,q,p⟩ =>
    decide (q ∣ 2 ^ (8*s) + 1 ∧ p ∣ q + 1 ∧
      p ≤ 1000000 ∧ p ∉ smallTable)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem occupiedChecked : occupied.all (fun ⟨s,q,p,b⟩ =>
    decide (q ∣ 2 ^ (8*s) + 1 ∧ p ∣ q + 1 ∧
      p ∣ b + 1 ∧ q ≠ b ∧ (b = 19 ∨ b = 223 ∨ b = 3967))) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem missingPrimes (w : ℕ × ℕ × ℕ) (h : w ∈ missing) :
    Ordinary w.2.1 ∧ Ordinary w.2.2 := by
  simp only [missing,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [Ordinary]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem occupiedPrimes (w : ℕ × ℕ × ℕ × ℕ) (h : w ∈ occupied) :
    Ordinary w.2.1 ∧ Ordinary w.2.2.1 ∧ Ordinary w.2.2.2 := by
  simp only [occupied,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> norm_num [Ordinary]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclude {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (hm : padicValNat 2 n % 16 = 8) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (h3967 : 3967 ∣ n)
    (sm : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 → q ∈ smallTable)
    (roots : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2 ^ padicValNat 2 n + 1 →
      1000000 < q)
    (hs : s ∈ direct.map Prod.fst ∨ s ∈ missing.map Prod.fst ∨
      s ∈ occupied.map Prod.fst ∨ s = 641) : ¬ s ∣ padicValNat 2 n / 8 := by
  have rules := support hn hu
  rcases hs with hs | hs | hs | rfl
  · obtain ⟨⟨u,q⟩, hpair, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hp, hres, h₂, hz, hd⟩ :=
      of_decide_eq_true (List.all_eq_true.mp directChecked (u,q) hpair)
    exact Val257Obstructions.bad_factor (Val257Obstructions.rules hn hu h5 sm roots)
      hm hp hres h₂ hz hd
  · obtain ⟨⟨u,q,p⟩, hpair, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hq, hp⟩ := missingPrimes (u,q,p) hpair
    obtain ⟨hseed, hchild, hsmall, hmissing⟩ :=
      of_decide_eq_true (List.all_eq_true.mp missingChecked (u,q,p) hpair)
    intro hd
    have qn := rules.seed hq (hseed.trans (Val257Obstructions.odd_lift hm hd))
    exact hmissing (sm p hp.1 (rules.child hp hq qn hchild) hsmall)
  · obtain ⟨⟨u,q,p,b⟩, hpair, rfl⟩ := List.mem_map.mp hs
    obtain ⟨hq, hp, hb⟩ := occupiedPrimes (u,q,p,b) hpair
    obtain ⟨hseed, hchild, howned, hne, hbase⟩ :=
      of_decide_eq_true (List.all_eq_true.mp occupiedChecked (u,q,p,b) hpair)
    intro hd
    have qn := rules.seed hq (hseed.trans (Val257Obstructions.odd_lift hm hd))
    have bn : b ∣ n := by rcases hbase with rfl | rfl | rfl; exacts [h19,h223,h3967]
    exact hne (rules.unique hp hq hb qn bn hchild howned)
  · intro hd
    have q := rules.seed (q := 2522977) (by norm_num [Ordinary])
      ((by decide +kernel : 2522977 ∣ 2 ^ (8*641) + 1).trans (Val257Obstructions.odd_lift hm hd))
    have p : 1261489 ∣ n := rules.child (by norm_num [Ordinary]) (by norm_num [Ordinary]) q (by decide)
    exact (by decide : 1261489 ≠ 19)
      (rules.unique (p := 5) (by decide) (by norm_num [Ordinary]) (by decide) p h19 (by decide) (by decide))


private theorem two_dvd_shift {r : ℕ} (h : Odd r) : 2 ∣ r + 1 := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1, by rw [hk]; ring⟩

private theorem residue_three {r : ℕ} (h0 : ¬ 3 ∣ r) (h1 : ¬ 3 ∣ r+1) :
    (r+1)%3 = 2 := by omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem supplier_split {n r : ℕ} (rules : Support n) (hr : r.Prime) (hrn : r ∣ n)
    (hlarge : 1000000 < r) (h126 : 126943 ∣ r + 1) (h5 : 5 ∣ n) :
    (∃ i j : ℕ, 1 ≤ i ∧ Odd (i + j) ∧ r + 1 = 2 ^ i * 257 ^ j * 126943) ∨
    (∃ s : ℕ, Ordinary s ∧ s ≠ 126943 ∧ s ∣ n ∧ s ∣ r + 1) := by
  have hOrd : Ordinary r := ⟨hr, ne_of_gt ((by norm_num : 2 ≤ 1000000).trans_lt hlarge),
    ne_of_gt ((by norm_num : 257 ≤ 1000000).trans_lt hlarge)⟩
  by_cases extra : ∃ s : ℕ, Ordinary s ∧ s ≠ 126943 ∧ s ∣ r + 1
  · obtain ⟨s, hs, hsne, hsd⟩ := extra
    exact Or.inr ⟨s, hs, hsne, rules.child hs hOrd hrn hsd, hsd⟩
  left
  let i := (r + 1).factorization 2
  let j := (r + 1).factorization 257
  have hodd := hr.odd_of_ne_two hOrd.2.1
  have hi : 1 ≤ i := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp
    (two_dvd_shift hodd)
  have h126p : Ordinary 126943 := by norm_num [Ordinary]
  have h1 : (r + 1).factorization 126943 = 1 := by
    have hlow := (h126p.1.dvd_iff_one_le_factorization (Nat.succ_ne_zero r)).mp h126
    have hhigh := rules.noSquare h126p hOrd hrn
    rw [← pow_two, h126p.1.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)] at hhigh
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hhigh)) hlow
  have hsubset : (r+1).primeFactors ⊆ ({2,257,126943} : Finset ℕ) := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    simp only [mem_insert,mem_singleton]
    by_contra! h
    exact extra ⟨p, ⟨hp',h.1,h.2.1⟩,h.2.2,pd⟩
  have hprod : (∏ p ∈ ({2,257,126943} : Finset ℕ), p ^ (r+1).factorization p) = r+1 := by
    calc
      _ = ∏ p ∈ (r+1).primeFactors, p ^ (r+1).factorization p := by
        symm
        apply Finset.prod_subset hsubset
        intro p _ hnot
        have h0 : (r+1).factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hnot
        simp [h0]
      _ = r+1 := (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero r)).symm
  have hshift : r + 1 = 2 ^ i * 257 ^ j * 126943 := by
    have h2mem : 2 ∉ ({257,126943}:Finset ℕ) := by decide
    have h257mem : 257 ∉ ({126943}:Finset ℕ) := by decide
    rw [Finset.prod_insert h2mem, Finset.prod_insert h257mem, Finset.prod_singleton,
      h1, pow_one, ← mul_assoc] at hprod
    exact hprod.symm
  have hndvd : ¬ 3 ∣ r := by
    intro d
    exact (ne_of_gt ((by norm_num : 3 ≤ 1000000).trans_lt hlarge))
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp d).symm
  have hnnext : ¬ 3 ∣ r+1 := by
    intro d
    exact (ne_of_gt ((by norm_num : 5 ≤ 1000000).trans_lt hlarge))
      (rules.unique (p := 3) (s := 5) (by decide) hOrd (by decide) hrn h5 d (by decide))
  have hm : r+1 ≡ 2 ^ (i+j) [MOD 3] := by
    rw [hshift, pow_add]
    simpa only [mul_assoc, mul_one] using (Nat.ModEq.refl (2^i)).mul (((by decide : 257 ≡ 2 [MOD 3]).pow j).mul
      (by decide : 126943 ≡ 1 [MOD 3]))
  have oddSum : Odd (i+j) := by
    rcases Nat.even_or_odd (i+j) with ⟨u,hu⟩ | h
    · have hpow : 2 ^ (i+j) ≡ 1 [MOD 3] := by
        rw [hu, ← two_mul, pow_mul]
        simpa using (by decide : 2^2 ≡ 1 [MOD 3]).pow u
      have hbad := hm.trans hpow
      simp only [Nat.ModEq] at hbad
      rw [residue_three hndvd hnnext] at hbad
      exact ((by decide : ¬ (2 : ℕ) = 1%3) hbad).elim
    · exact h
  exact ⟨i,j,hi,oddSum,hshift⟩


theorem two_large_children_lower_bound {r s : ℕ} (hr : r.Prime)
    (hrLarge : 1000000 < r) (hs : s.Prime) (hsLarge : 1000000 < s)
    (h126 : 126943 ∣ r + 1) (hds : s ∣ r+1) : 253886000000 < r := by
  have h126p : Nat.Prime 126943 := by norm_num
  have h2 := two_dvd_shift
    (hr.odd_of_ne_two (ne_of_gt ((by norm_num : 2 ≤ 1000000).trans_lt hrLarge)))
  have hcop := (Nat.coprime_primes h126p hs).mpr
    (ne_of_lt ((by norm_num : 126943 ≤ 1000000).trans_lt hsLarge))
  have hd := hcop.mul_dvd_of_dvd_of_dvd h126 hds
  have hc : (2 : ℕ).Coprime (126943 * s) :=
    (by decide : (2 : ℕ).Coprime 126943).mul_right
      ((Nat.coprime_primes Nat.prime_two hs).mpr
        (ne_of_lt ((by norm_num : 2 ≤ 1000000).trans_lt hsLarge)))
  have hle := Nat.le_of_dvd (Nat.succ_pos r) (hc.mul_dvd_of_dvd_of_dvd h2 hd)
  rw [← mul_assoc] at hle
  have hs' := Nat.mul_le_mul_left (2*126943) (Nat.succ_le_iff.mpr hsLarge)
  have hge := hs'.trans hle
  exact Nat.lt_of_succ_le (Nat.le_of_succ_le_succ
    ((by norm_num : 253886000000+2 ≤ 2*126943*1000001).trans hge))

private abbrev excludedDivisors : List ℕ :=
  [179,257,271,281,547,607,641,719,787,821,857,877,887,971,1013,1151,
    1213,1223,1229,1237,1289,1319,1471,1523]

private theorem excludedDivisorsCovered : excludedDivisors.all (fun s =>
    decide (s ∈ direct.map Prod.fst ∨ s ∈ missing.map Prod.fst ∨
      s ∈ occupied.map Prod.fst ∨ s = 641)) = true := by decide +kernel

/-- The prime supplier's shift contains only 2, 257, and 126943. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s ∈ ([179,257,271,281,547,607,641,719,787,821,857,877,887,971,1013,1151,
    1213,1223,1229,1237,1289,1319,1471,1523] : List ℕ), ¬s ∣ padicValNat 2 n / 8) →
  126943 ∣ n →
  (∃ r i j : ℕ, r.Prime ∧ r ∣ n ∧ 1000000 < r ∧ 1 ≤ i ∧ Odd (i+j) ∧
    r+1 = 2 ^ i * 257 ^ j * 126943) → padicValNat 2 n ≤ A

/-- The supplier's shift has a further ordinary prime in the known finite table. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s ∈ ([179,257,271,281,547,607,641,719,787,821,857,877,887,971,1013,1151,
    1213,1223,1229,1237,1289,1319,1471,1523] : List ℕ), ¬s ∣ padicValNat 2 n / 8) →
  126943 ∣ n →
  (∃ r s : ℕ, r.Prime ∧ r ∣ n ∧ 1000000 < r ∧ 126943 ∣ r+1 ∧
    s.Prime ∧ s ≠ 2 ∧ s ≠ 257 ∧ s ≠ 126943 ∧ s ∣ n ∧ s ∣ r+1 ∧
    s ∈ ([2,3,5,7,19,31,223,257,607,3967,4111,7933,8191,8221,16381,16447,19423,
      32887,37633,63463,63487,126943,131071,155383,253951,262111,263071,263167,
      507901,524221,524287,528391,602143] : List ℕ)) →
  padicValNat 2 n ≤ A

/-- A second large child forces an especially large prime supplier. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s ∈ ([179,257,271,281,547,607,641,719,787,821,857,877,887,971,1013,1151,
    1213,1223,1229,1237,1289,1319,1471,1523] : List ℕ), ¬s ∣ padicValNat 2 n / 8) →
  126943 ∣ n →
  (∃ r s : ℕ, r.Prime ∧ r ∣ n ∧ 253886000000 < r ∧ 126943 ∣ r+1 ∧
    s.Prime ∧ s ≠ 2 ∧ s ≠ 257 ∧ 1000000 < s ∧ s ∣ n ∧ s ∣ r+1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hu he hclasses hm hlo h5 h19 h7 h31 h223 h607 h3967 h4111 hsm
    hroot hsmall hprevious h126943 hs
  have hnew : ∀ s ∈ excludedDivisors, ¬s ∣ padicValNat 2 n / 8 := by
    intro s hs
    exact exclude hn hu hm h5 h19 h223 h3967 hsm
      (fun q hq h2 hz hd => hroot q hq h2 hz (Or.inl hd))
      (of_decide_eq_true (List.all_eq_true.mp excludedDivisorsCovered s hs))
  obtain ⟨r, hr, hrn, hrLarge, h126⟩ := hs
  rcases supplier_split (support hn hu) hr hrn hrLarge h126 h5 with hs | hs
  · obtain ⟨i,j,hi,hodd,hshift⟩ := hs
    exact (hA n hn hu he hclasses hm hlo h5 h19 h7 h31 h223 h607 h3967 h4111 hsm
      hroot hsmall hprevious hnew h126943 ⟨r,i,j,hr,hrn,hrLarge,hi,hodd,hshift⟩).trans
      (le_max_left _ _)
  · obtain ⟨s, hOrd, hne, hsn, hsd⟩ := hs
    by_cases hsSmall : s ≤ 1000000
    · exact (hB n hn hu he hclasses hm hlo h5 h19 h7 h31 h223 h607 h3967 h4111 hsm
        hroot hsmall hprevious hnew h126943
        ⟨r,s,hr,hrn,hrLarge,h126,hOrd.1,hOrd.2.1,hOrd.2.2,hne,hsn,hsd,hsm s hOrd.1 hsn hsSmall⟩).trans
        ((le_max_left B C).trans (le_max_right _ _))
    · have hsLarge : 1000000 < s := lt_of_not_ge hsSmall
      have hveryLarge := two_large_children_lower_bound hr hrLarge hOrd.1 hsLarge h126 hsd
      exact (hC n hn hu he hclasses hm hlo h5 h19 h7 h31 h223 h607 h3967 h4111 hsm
        hroot hsmall hprevious hnew h126943
        ⟨r,s,hr,hrn,hveryLarge,h126,hOrd.1,hOrd.2.1,hOrd.2.2,hsLarge,hsn,hsd⟩).trans
        ((le_max_right B C).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2
