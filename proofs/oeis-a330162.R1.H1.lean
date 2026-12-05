import OMAReductions.R_oeis_a330162_R1
import Mathlib

/-!
Use Euler's criterion to find the least splitting prime. From the second block of
length 1680 onward, every term lies in one of 96 residue classes modulo 1680.
-/

open OMA.S_oeis_a330162

private def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
   313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523]

private def splitTest (d p : ℕ) : Bool :=
  if p == 2 then d % 8 == 7
  else (p - d % p) ^ (p / 2) % p == 1

private def fundTest (d : ℕ) : Bool :=
  (d % 4 == 3 && decide (Squarefree d)) ||
    (d % 4 == 0 && ((d / 4) % 4 == 1 || (d / 4) % 4 == 2) && decide (Squarefree (d / 4)))

private def termTest (d : ℕ) : Bool :=
  if d < 1154009 then
    match primes.find? (splitTest d) with
    | none => false
    | some p => decide (4 * p ^ 2 < d) && decide (d < 4 * p ^ 3) && fundTest d
  else false

private def residueTest (r : ℕ) : Bool :=
  (r % 4 == 3 || (r % 16 == 4 || r % 16 == 8)) &&
    !splitTest r 2 && !splitTest r 3 && !splitTest r 5 && !splitTest r 7

private def residues : List ℕ :=
  [43, 67, 72, 88, 100, 120, 123, 147, 148, 163, 168, 228, 232, 235, 267, 280,
   312, 315, 340, 372, 387, 403, 408, 420, 427, 435, 483, 520, 532, 547, 555, 568,
   595, 603, 627, 648, 660, 667, 708, 715, 723, 760, 763, 772, 792, 795, 820, 835,
   840, 868, 883, 900, 907, 952, 963, 987, 1003, 1012, 1075, 1080, 1092, 1107, 1108, 1128,
   1155, 1192, 1227, 1240, 1243, 1267, 1275, 1288, 1320, 1323, 1332, 1348, 1380,
   1387, 1395, 1428, 1432, 1435, 1443, 1467, 1492, 1507, 1512, 1528, 1540, 1555,
   1563, 1572, 1603, 1635, 1668, 1675]

private def blockCount (k : ℕ) : ℕ :=
  (if k = 0 then List.range 1680 else residues).countP (fun r => termTest (1680 * k + r))

private def countBlocks (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockCount start + countBlocks (start + 1) n

-- The bounded prime-list certificate follows proofs/GoldbachConjecture.goldbach.R2.H1.lean.
set_option maxHeartbeats 0 in
private lemma primes_eq : primes = (List.range 538).filter (fun p => decide p.Prime) := by
  decide +kernel

private lemma mem_primes {p : ℕ} : p ∈ primes ↔ p < 538 ∧ p.Prime := by
  simp only [primes_eq, List.mem_filter, List.mem_range, decide_eq_true_eq]

private lemma primes_sorted : primes.Pairwise (· < ·) := by
  rw [primes_eq]
  exact List.pairwise_lt_range.filter _

private lemma splitTest_spec {d p : ℕ} (hp : p.Prime) :
    splitTest d p = true ↔ Splits (-(d : ℤ)) p := by
  by_cases h : p = 2
  · subst p
    simp only [splitTest, beq_self_eq_true, if_true, beq_iff_eq, Splits]
    omega
  · have : Fact p.Prime := ⟨hp⟩
    let a : ℤ := -(d : ℤ)
    have hcast : ((p - d % p : ℕ) : ZMod p) = (a : ZMod p) := by
      rw [Nat.cast_sub (Nat.mod_lt d hp.pos).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
      simp [a]
    have hpow : (((p - d % p) ^ (p / 2) : ℕ) : ZMod p) =
        (legendreSym p a : ZMod p) := by
      rw [Nat.cast_pow, hcast, legendreSym.eq_pow]
    simp only [splitTest, beq_iff_eq, if_neg h, Splits]
    change (p - d % p) ^ (p / 2) % p = 1 ↔ jacobiSym a p = 1
    rw [← jacobiSym.legendreSym.to_jacobiSym p a]
    calc
      _ ↔ (((p - d % p) ^ (p / 2) : ℕ) : ZMod p) = 1 := by
        simpa [Nat.mod_eq_of_lt hp.one_lt] using
          (ZMod.natCast_eq_natCast_iff' ((p - d % p) ^ (p / 2)) 1 p).symm
      _ ↔ legendreSym p a = 1 := by
        rw [hpow]
        refine ⟨fun he => ?_, fun he => by simp [he]⟩
        by_cases hz : (a : ZMod p) = 0
        · have hz' := (legendreSym.eq_zero_iff p a).mpr hz
          simp [hz'] at he
        · rcases legendreSym.eq_one_or_neg_one p hz with h1 | hneg
          · exact h1
          · have hn : (-1 : ZMod p) ≠ 1 :=
              Ring.neg_one_ne_one_of_char_ne_two (by simpa only [ZMod.ringChar_zmod_n] using h)
            exact (hn (by simpa [hneg] using he)).elim

private lemma fundTest_spec (d : ℕ) : fundTest d = true ↔ IsFundNeg d := by
  simp [fundTest, IsFundNeg, and_assoc]

private lemma find?_eq_some_least {xs : List ℕ} (hxs : xs.Pairwise (· < ·))
    (f : ℕ → Bool) (p : ℕ) :
    xs.find? f = some p ↔ p ∈ xs ∧ f p = true ∧ ∀ q ∈ xs, q < p → f q = false := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hp, as, bs, he, hnone⟩
    refine ⟨List.mem_iff_append.mpr ⟨as, bs, he⟩, hp, ?_⟩
    intro q hq hlt
    rw [he, List.mem_append, List.mem_cons] at hq
    rcases hq with hqa | hqp | hqb
    · simpa using hnone q hqa
    · omega
    · rw [he, List.pairwise_append] at hxs
      have hqp := (List.pairwise_cons.mp hxs.2.1).1 q hqb
      omega
  · rintro ⟨hp, hf, hnone⟩
    obtain ⟨as, bs, rfl⟩ := List.mem_iff_append.mp hp
    refine ⟨hf, as, bs, rfl, ?_⟩
    intro q hqa
    have hqp : q < p := hxs.rel_of_mem_append hqa (by simp)
    simp [hnone q (List.mem_append.mpr (Or.inl hqa)) hqp]

private abbrev termCondition (d : ℕ) : Prop :=
  IsFundNeg d ∧ ∃ p ∈ Finset.Icc 2 (d.sqrt / 2),
    p.Prime ∧ Splits (-(d : ℤ)) p ∧
      (∀ q ∈ Finset.range p, q.Prime → ¬ Splits (-(d : ℤ)) q) ∧
      4 * p ^ 2 < d ∧ d < 4 * p ^ 3

private lemma termTest_spec (d : ℕ) :
    termTest d = true ↔ d < 1154009 ∧ termCondition d := by
  by_cases hd : d < 1154009
  · simp only [termTest, hd, if_true, true_and]
    have hsqrt : d.sqrt < 1075 := Nat.sqrt_lt.mpr (by omega)
    have hbound : d.sqrt / 2 < 538 := by omega
    constructor
    · cases hfind : primes.find? (splitTest d) with
      | none => simp
      | some p =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, fundTest_spec, and_imp]
        intro hlo hhi hf
        obtain ⟨hpm, hps, hleast⟩ :=
          (find?_eq_some_least primes_sorted (splitTest d) p).mp hfind
        have hp := (mem_primes.mp hpm).2
        have hpUpper : p ≤ d.sqrt / 2 := by
          have : 2 * p ≤ d.sqrt := Nat.le_sqrt.mpr (by nlinarith)
          omega
        refine ⟨hf, p, Finset.mem_Icc.mpr ⟨hp.two_le, hpUpper⟩, hp,
          (splitTest_spec hp).mp hps, ?_, hlo, hhi⟩
        intro q hq hqp hqs
        have hlt := Finset.mem_range.mp hq
        have hqm := mem_primes.mpr ⟨hlt.trans (mem_primes.mp hpm).1, hqp⟩
        exact (Bool.eq_false_iff.mp (hleast q hqm hlt)) ((splitTest_spec hqp).mpr hqs)
    · rintro ⟨hf, p, hpI, hp, hps, hleast, hlo, hhi⟩
      have hpUpper := (Finset.mem_Icc.mp hpI).2
      have hpm := mem_primes.mpr ⟨hpUpper.trans_lt hbound, hp⟩
      have hfind : primes.find? (splitTest d) = some p := by
        refine (find?_eq_some_least primes_sorted (splitTest d) p).mpr
          ⟨hpm, (splitTest_spec hp).mpr hps, ?_⟩
        intro q hqm hlt
        have hqp := (mem_primes.mp hqm).2
        exact Bool.eq_false_iff.mpr fun hqs =>
          hleast q (Finset.mem_range.mpr hlt) hqp ((splitTest_spec hqp).mp hqs)
      simp [hfind, hlo, hhi, (fundTest_spec d).mpr hf]
  · simp [termTest, hd]

private lemma residueTest_period (k r : ℕ) :
    residueTest (1680 * k + r) = residueTest r := by
  have mod_eq (p : ℕ) (hp : p ∣ 1680) : (1680 * k + r) % p = r % p := by
    obtain ⟨m, hm⟩ := hp
    rw [hm, Nat.mul_assoc, Nat.add_comm (p * (m * k)) r, Nat.add_mul_mod_self_left]
  simp [residueTest, splitTest, mod_eq 4 (by decide), mod_eq 16 (by decide),
    mod_eq 8 (by decide), mod_eq 3 (by decide), mod_eq 5 (by decide), mod_eq 7 (by decide)]

-- A least splitting prime at most seven gives d < 4 * 7 ^ 3.
private lemma residue_of_term {d : ℕ} (hd : 1680 ≤ d) (ht : termTest d = true) :
    residueTest d = true := by
  obtain ⟨_, hf, p, _, _, _, hleast, _, hi⟩ := (termTest_spec d).mp ht
  have hp7 : 7 < p := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have skip (q : ℕ) (hq : q ≤ 7) (hprime : q.Prime) : splitTest d q = false :=
    Bool.eq_false_iff.mpr fun h =>
      hleast q (Finset.mem_range.mpr (hq.trans_lt hp7)) hprime ((splitTest_spec hprime).mp h)
  have hc : d % 4 = 3 ∨ d % 16 = 4 ∨ d % 16 = 8 := by
    rcases hf with ⟨h, _⟩ | ⟨h, h', _⟩
    · exact Or.inl h
    · omega
  simp [residueTest, hc, skip 2 (by decide) (by decide), skip 3 (by decide) (by decide),
    skip 5 (by decide) (by decide), skip 7 (by decide) (by decide)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma residues_eq : residues = (List.range 1680).filter residueTest := by
  decide +kernel

private lemma blockCount_spec (k : ℕ) :
    blockCount k = (List.range' (1680 * k) 1680).countP termTest := by
  rw [List.range'_eq_map_range, List.countP_map]
  by_cases hk : k = 0
  · simp [blockCount, hk, Function.comp_def]
  · rw [blockCount, if_neg hk, residues_eq, List.countP_filter]
    apply List.countP_congr
    intro r _
    change (termTest (1680 * k + r) && residueTest r) = true ↔ termTest (1680 * k + r) = true
    rw [Bool.and_eq_true]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rw [← residueTest_period k r]
    exact residue_of_term (by omega) h

private lemma countBlocks_spec (start n : ℕ) :
    countBlocks start n = (List.range' (1680 * start) (1680 * n)).countP termTest := by
  induction n generalizing start with
  | zero => simp [countBlocks]
  | succ n ih =>
    rw [countBlocks, blockCount_spec, ih, ← List.countP_append]
    rw [show 1680 * (start + 1) = 1680 * start + 1 * 1680 by omega,
        show 1680 * (n + 1) = 1680 + 1680 * n by omega, List.range'_append]

private lemma countBlocks_add (start n m : ℕ) :
    countBlocks start (n + m) = countBlocks start n + countBlocks (start + n) m := by
  induction n generalizing start with
  | zero => simp [countBlocks]
  | succ n ih =>
    simp only [Nat.succ_add, countBlocks, ih, Nat.add_assoc]
    rfl

private lemma countBlocks_join (start n m : ℕ) {a b : ℕ}
    (ha : countBlocks start n = a) (hb : countBlocks (start + n) m = b) :
    countBlocks start (n + m) = a + b :=
  (countBlocks_add start n m).trans (congrArg₂ Nat.add ha hb)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_0 : countBlocks 0 64 = 696 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_64 : countBlocks 64 64 = 68 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_128 : countBlocks 128 64 = 22 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_192 : countBlocks 192 64 = 9 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_256 : countBlocks 256 64 = 2 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_320 : countBlocks 320 64 = 5 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_384 : countBlocks 384 64 = 4 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_448 : countBlocks 448 64 = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_512 : countBlocks 512 64 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_576 : countBlocks 576 64 = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma count_640 : countBlocks 640 47 = 2 := by decide +kernel

private lemma count_certificate : countBlocks 0 687 = 810 := by
  have total :=
    countBlocks_join 0 64 623 count_0 <|
    countBlocks_join 64 64 559 count_64 <|
    countBlocks_join 128 64 495 count_128 <|
    countBlocks_join 192 64 431 count_192 <|
    countBlocks_join 256 64 367 count_256 <|
    countBlocks_join 320 64 303 count_320 <|
    countBlocks_join 384 64 239 count_384 <|
    countBlocks_join 448 64 175 count_448 <|
    countBlocks_join 512 64 111 count_512 <|
    countBlocks_join 576 64 47 count_576 count_640
  exact total

private lemma endpoint_certificate : termTest 1154008 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a330162_R1.H1 := by
  classical
  let terms := (Finset.range 1154009).filter termCondition
  change terms.card = 810 ∧ 1154008 ∈ terms
  have term_mem (d : ℕ) : d ∈ terms ↔ termTest d = true := by
    simp only [terms, Finset.mem_filter, Finset.mem_range, termTest_spec]
  have hterms :
      terms = (Finset.range (1680 * 687)).filter (fun d => termTest d = true) := by
    ext d
    rw [term_mem, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => ⟨?_, h⟩, And.right⟩
    have := ((termTest_spec d).mp h).1
    omega
  refine ⟨?_, (term_mem 1154008).mpr endpoint_certificate⟩
  calc
    terms.card = ((Finset.range (1680 * 687)).filter (fun d => termTest d = true)).card :=
      congrArg Finset.card hterms
    _ = ((List.range (1680 * 687)).toFinset.filter (fun d => termTest d = true)).card := by
      rw [List.toFinset_range]
    _ = (List.range (1680 * 687)).countP (fun d => decide (termTest d = true)) :=
      List.Nodup.card_eq_countP List.nodup_range
    _ = (List.range (1680 * 687)).countP termTest :=
      List.countP_congr fun _ _ => by simp
    _ = (List.range' 0 (1680 * 687)).countP termTest :=
      congrArg (List.countP termTest) List.range_eq_range'
    _ = countBlocks 0 687 := (countBlocks_spec 0 687).symm
    _ = 810 := count_certificate
