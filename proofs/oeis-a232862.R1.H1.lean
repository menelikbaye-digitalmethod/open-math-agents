import OMAReductions.R_oeis_a232862_R1

-- Step H1 of reduction oeis-a232862.R1 (reductions/oeis-a232862.R1.lean)
-- Credit: @julianibarz

private def primePrefix (b : ℕ) : List ℕ :=
  (List.range b).filter (fun p => decide p.Prime)

private theorem primePrefix_getElem (b i : ℕ) (hi : i < (primePrefix b).length) :
    Nat.nth Nat.Prime i = (primePrefix b)[i] := by
  let ps := primePrefix b
  let p := ps[i]
  have hp_mem : p ∈ ps := List.getElem_mem hi
  have hmem (q : ℕ) : q ∈ ps ↔ q < b ∧ q.Prime := by
    simp [ps, primePrefix]
  have hp := (hmem p).mp hp_mem
  have hlt := List.pairwise_iff_getElem.mp
    ((List.pairwise_lt_range (n := b)).filter (fun q => decide q.Prime))
  let pre := ps.take i
  have hpre : (Finset.range p).filter Nat.Prime = pre.toFinset := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, pre,
      List.mem_take_iff_getElem]
    constructor
    · rintro ⟨hqp, hq⟩
      have hqb := hqp.trans hp.1
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp ((hmem q).mpr ⟨hqb, hq⟩)
      have hji : j < i := by
        rcases lt_trichotomy j i with h | rfl | h
        · exact h
        · exact (hqp.ne heq.symm).elim
        · have hpq : p < q := heq ▸ hlt i j hi hj h
          exact (hqp.asymm hpq).elim
      exact ⟨j, lt_min hji hj, heq⟩
    · rintro ⟨j, hj, rfl⟩
      have hj' := lt_of_lt_of_le hj (min_le_right _ _)
      exact ⟨hlt j i hj' hi (lt_of_lt_of_le hj (min_le_left _ _)),
        ((hmem _).mp (List.getElem_mem hj')).2⟩
  have hn : pre.Nodup := (List.nodup_range.filter _).sublist (List.take_sublist i ps)
  have hc : Nat.count Nat.Prime p = i := by
    rw [Nat.count_eq_card_filter_range, hpre, List.toFinset_card_of_nodup hn]
    exact List.length_take.trans (min_eq_left (Nat.le_of_lt hi))
  calc
    Nat.nth Nat.Prime i = Nat.nth Nat.Prime (Nat.count Nat.Prime p) := congrArg _ hc.symm
    _ = p := Nat.nth_count hp.2

-- For a composite number in this range, its least prime factor is at most 47.
private def primeTest (p : ℕ) : Bool :=
  if p ≤ 47 then decide p.Prime else p.gcd 258623241511168180642964355153611979969197632389120000000000 == 1

private theorem primeTest_spec {p : ℕ} (hp : p < 2252) :
    primeTest p = true ↔ p.Prime := by
  unfold primeTest
  split_ifs with hsmall
  · simp
  · have hfac : Nat.factorial 47 = 258623241511168180642964355153611979969197632389120000000000 := by rfl
    rw [← hfac, beq_iff_eq]
    constructor
    · intro hg
      by_contra hnp
      have hf := Nat.minFac_prime (n := p) (by omega)
      have hs := Nat.minFac_sq_le_self (n := p) (by omega) hnp
      have hb : p.minFac ≤ 47 := by
        by_contra! h
        have hm := Nat.mul_le_mul h h
        rw [pow_two] at hs
        omega
      have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos p) hb)
      rw [hg] at hd
      exact hf.not_dvd_one hd
    · intro h
      exact h.coprime_factorial_of_lt (by omega)

private def primeBlock0 : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
  47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
  109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

set_option maxRecDepth 6000 in
private theorem primeBlock0_correct :
    (List.range' 0 256).filter primeTest = primeBlock0 := by
  rfl

private def primeBlock1 : List ℕ := [
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
  431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
  509]

set_option maxRecDepth 6000 in
private theorem primeBlock1_correct :
    (List.range' 256 256).filter primeTest = primeBlock1 := by
  rfl

private def primeBlock2 : List ℕ := [
  521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
  613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691,
  701, 709, 719, 727, 733, 739, 743, 751, 757, 761]

set_option maxRecDepth 6000 in
private theorem primeBlock2_correct :
    (List.range' 512 256).filter primeTest = primeBlock2 := by
  rfl

private def primeBlock3 : List ℕ := [
  769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859,
  863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967,
  971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]

set_option maxRecDepth 6000 in
private theorem primeBlock3_correct :
    (List.range' 768 256).filter primeTest = primeBlock3 := by
  rfl

private def primeBlock4 : List ℕ := [
  1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109,
  1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
  1229, 1231, 1237, 1249, 1259, 1277, 1279]

set_option maxRecDepth 6000 in
private theorem primeBlock4_correct :
    (List.range' 1024 256).filter primeTest = primeBlock4 := by
  rfl

private def primeBlock5 : List ℕ := [
  1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381,
  1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483,
  1487, 1489, 1493, 1499, 1511, 1523, 1531]

set_option maxRecDepth 6000 in
private theorem primeBlock5_correct :
    (List.range' 1280 256).filter primeTest = primeBlock5 := by
  rfl

private def primeBlock6 : List ℕ := [
  1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
  1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
  1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789]

set_option maxRecDepth 6000 in
private theorem primeBlock6_correct :
    (List.range' 1536 256).filter primeTest = primeBlock6 := by
  rfl

private def primeBlock7 : List ℕ := [
  1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907,
  1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017,
  2027, 2029, 2039]

set_option maxRecDepth 6000 in
private theorem primeBlock7_correct :
    (List.range' 1792 256).filter primeTest = primeBlock7 := by
  rfl

private def primeBlock8 : List ℕ := [
  2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141,
  2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251]

set_option maxRecDepth 6000 in
private theorem primeBlock8_correct :
    (List.range' 2048 204).filter primeTest = primeBlock8 := by
  rfl

private def primes : List ℕ :=
  primeBlock0 ++ primeBlock1 ++ primeBlock2 ++ primeBlock3 ++ primeBlock4 ++ primeBlock5 ++ primeBlock6 ++ primeBlock7 ++ primeBlock8

private theorem primes_correct : primePrefix 2252 = primes := by
  have htest : primePrefix 2252 = (List.range 2252).filter primeTest := by
    apply List.filter_congr
    intro p hp
    exact Bool.eq_iff_iff.mpr (by simpa using (primeTest_spec (List.mem_range.mp hp)).symm)
  rw [htest, List.range_eq_range']
  rw [← List.range'_append_1 (s := 0) (m := 256) (n := 1996)]
  rw [← List.range'_append_1 (s := 256) (m := 256) (n := 1740)]
  rw [← List.range'_append_1 (s := 512) (m := 256) (n := 1484)]
  rw [← List.range'_append_1 (s := 768) (m := 256) (n := 1228)]
  rw [← List.range'_append_1 (s := 1024) (m := 256) (n := 972)]
  rw [← List.range'_append_1 (s := 1280) (m := 256) (n := 716)]
  rw [← List.range'_append_1 (s := 1536) (m := 256) (n := 460)]
  rw [← List.range'_append_1 (s := 1792) (m := 256) (n := 204)]
  rw [show (1792 + 256 : ℕ) = 2048 from rfl]
  simp only [List.filter_append, primeBlock0_correct, primeBlock1_correct, primeBlock2_correct,
    primeBlock3_correct, primeBlock4_correct, primeBlock5_correct, primeBlock6_correct,
    primeBlock7_correct, primeBlock8_correct, primes, List.append_assoc]

private def residue (n : ℕ) (pi : ℕ × ℕ) : ℕ :=
  (pi.1 - (pi.2 + 1)) % n

private def residueMask (n : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | pi :: rest => 2 ^ residue n pi ||| residueMask n rest

private theorem residueMask_spec (n r : ℕ) (ps : List (ℕ × ℕ)) :
    (residueMask n ps).testBit r = true ↔ ∃ pi ∈ ps, residue n pi = r := by
  induction ps with
  | nil => simp [residueMask]
  | cons p ps ih => simp [residueMask, Nat.testBit_or, Nat.testBit_two_pow, ih]

private def covers (n : ℕ) (ps : List ℕ) : Bool :=
  let mask := residueMask n (ps.take ((n ^ 2 + 6) / 2)).zipIdx
  mask == 2 ^ n - 1

private theorem covers_correct {n r : ℕ} {ps : List ℕ} (hr : r < n)
    (h : covers n ps = true) :
    ∃ pi ∈ (ps.take ((n ^ 2 + 6) / 2)).zipIdx, residue n pi = r := by
  have eq : residueMask n (ps.take ((n ^ 2 + 6) / 2)).zipIdx = 2 ^ n - 1 :=
    beq_iff_eq.mp h
  apply (residueMask_spec _ _ _).mp
  rw [eq, Nat.testBit_two_pow_sub_one, decide_eq_true hr]

set_option maxRecDepth 12000 in
private theorem covers_all : (List.range' 1 60).all (fun n => covers n primes) = true := by
  rfl

theorem OMA.solution : OMA.R_oeis_a232862_R1.H1 := by
  intro n hn hn60 r hr
  have hm : n ∈ List.range' 1 60 :=
    List.mem_range'_1.mpr ⟨by omega, by omega⟩
  have hcover := List.all_eq_true.mp covers_all n hm
  obtain ⟨⟨p, i⟩, hmem, hresidue⟩ := covers_correct hr hcover
  obtain ⟨_, hi, hp⟩ := List.mem_zipIdx hmem
  simp only [Nat.zero_add, Nat.sub_zero] at hi hp
  rw [List.length_take] at hi
  have hi' := lt_of_lt_of_le hi (min_le_right _ _)
  have hbound := lt_of_lt_of_le hi (min_le_left _ _)
  have hnth : Nat.nth Nat.Prime i = primes[i] := by
    have h := primePrefix_getElem 2252 i
    rw [primes_correct] at h
    exact h hi'
  have hprime : Nat.nth Nat.Prime i = p := by
    rw [hnth]
    simpa only [List.getElem_take] using hp.symm
  refine ⟨i + 1, by omega, by omega, ?_⟩
  simpa only [residue, Nat.add_sub_cancel, hprime] using hresidue
