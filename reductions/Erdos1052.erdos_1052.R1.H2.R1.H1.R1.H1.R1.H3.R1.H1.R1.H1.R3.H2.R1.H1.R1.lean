import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R3.H2.R1.H1
-- Credit: @Nutcasey

/-!
# Successor obstructions for ternary exponent layers above 800

For each listed layer `d`, the phase `e % (2*d) = d` forces the roots shown in the certificate
into `3^e+1`. The balance makes these primes and their odd successor factors simple. A
certificate uses a repeated prime in one successor, a collision between two successors, or
an overlap between a successor and the ternary seed. Each contradiction persists throughout
the phase. The residual counts are split by parity of the ternary exponent, where the seed
contains respectively one or two powers of two.

Paths in the table run backwards from a supplier to its seed prime. A missing second path
records a squared successor prime. An empty second path records a collision with the seed
itself. All primality, divisibility and adjacency checks are verified by Lean.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

private theorem odd_multiple_seed {d e : ℕ} (phase : e % (2*d) = d) :
    3^d+1 ∣ 3^e+1 := by
  have eq : e = d*(2*(e/(2*d))+1) := by
    calc
      e = (2*d)*(e/(2*d))+e%(2*d) := (Nat.div_add_mod _ _).symm
      _ = _ := by rw [phase]; ring
  have odd : Odd (2*(e/(2*d))+1) := ⟨e/(2*d), rfl⟩
  have div := Odd.nat_add_dvd_pow_add_pow (3^d) 1 odd
  rwa [one_pow, ← pow_mul, ← eq] at div

private theorem trail_mem {P : Finset ℕ}
    (child : ∀ q : ℕ, q.Prime → 3 < q → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    {l : List ℕ} (first : l.getLastD 0 ∈ P)
    (primes : ∀ p ∈ l, p.Prime ∧ 3 < p)
    (edges : ∀ w ∈ l.zip l.tail, w.1 ∣ w.2+1) : l.headD 0 ∈ P := by
  induction l with
  | nil => exact first
  | cons p rest ih =>
    cases rest with
    | nil => exact first
    | cons q more =>
      have hp := primes p (by simp)
      have step : p ∣ q+1 := edges (p,q) (by simp)
      have hq : q ∈ P := ih
        (by simpa using first)
        (fun x hx => primes x (List.mem_cons_of_mem _ hx))
        (fun w hw => edges w (by simpa using Or.inr hw : w ∈ (p,q) :: (q :: more).zip more))
      exact child p hp.1 hp.2 q hq step

private theorem trace_seed {d e : ℕ} {P : Finset ℕ}
    (child : ∀ q : ℕ, q.Prime → 3 < q → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (root : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 3^e+1 → q ∈ P)
    (phase : e % (2*d) = d) {l : List ℕ}
    (last : (l.getLastD 0).Prime ∧ 3 < l.getLastD 0 ∧ l.getLastD 0 ∣ 3^d+1)
    (primes : l.all (fun p => decide (p.Prime ∧ 3<p)) = true)
    (edges : (l.zip l.tail).all (fun w => decide (w.1 ∣ w.2+1)) = true) :
    l.headD 0 ∈ P :=
  trail_mem child (root _ last.1 last.2.1 (last.2.2.trans (odd_multiple_seed phase)))
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp primes p hp))
    (fun w hw => of_decide_eq_true (List.all_eq_true.mp edges w hw))

private theorem no_layer {d e r : ℕ} {P : Finset ℕ}
    (child : ∀ q : ℕ, q.Prime → 3 < q → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (root : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 3^e+1 → q ∈ P)
    (square : ∀ q : ℕ, q.Prime → 3 < q → ∀ p ∈ P, ¬ q^2 ∣ p+1)
    (unique : ∀ q : ℕ, q.Prime → 3 < q → ∀ p ∈ P, ∀ p' ∈ P,
      q ∣ p+1 → q ∣ p'+1 → p = p')
    (disjoint : ∀ q : ℕ, q.Prime → 3 < q → q ∣ 3^e+1 → ∀ p ∈ P, ¬ q ∣ p+1)
    {l : List ℕ} {other : Option (List ℕ)}
    (check :
      (decide ((l.getLastD 0).Prime ∧ 3 < l.getLastD 0 ∧ l.getLastD 0 ∣ 3^d+1) &&
        l.all (fun p => decide (p.Prime ∧ 3<p)) &&
        (l.zip l.tail).all (fun w => decide (w.1 ∣ w.2+1)) &&
        decide (r.Prime ∧ 3<r) &&
        (match other with
        | none => decide (r^2 ∣ l.headD 0+1)
        | some [] => decide (r ∣ 3^d+1 ∧ r ∣ l.headD 0+1)
        | some (p :: tail) =>
          let t := p :: tail
          decide ((t.getLastD 0).Prime ∧ 3<t.getLastD 0 ∧ t.getLastD 0 ∣ 3^d+1) &&
            t.all (fun s => decide (s.Prime ∧ 3<s)) &&
            (t.zip t.tail).all (fun w => decide (w.1 ∣ w.2+1)) &&
            decide (l.headD 0 ≠ p ∧ r ∣ l.headD 0+1 ∧ r ∣ p+1))) = true) :
    e % (2*d) ≠ d := by
  intro phase
  simp only [Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨hl, hp⟩, he⟩, hr⟩, ht⟩ := check
  have lm := trace_seed child root phase (of_decide_eq_true hl) hp he
  obtain ⟨rp, rl⟩ : r.Prime ∧ 3<r := of_decide_eq_true hr
  rcases other with _ | t
  · exact square r rp rl _ lm (of_decide_eq_true ht)
  · cases t with
    | nil =>
      obtain ⟨s, h⟩ : r ∣ 3^d+1 ∧ r ∣ l.headD 0+1 := of_decide_eq_true ht
      exact disjoint r rp rl (s.trans (odd_multiple_seed phase)) _ lm h
    | cons p tail =>
      dsimp only at ht
      simp only [Bool.and_eq_true] at ht
      obtain ⟨⟨⟨hq, htP⟩, htE⟩, hc⟩ := ht
      have tm := trace_seed child root phase (l:=p::tail) (of_decide_eq_true hq) htP htE
      obtain ⟨hn, ha, hb⟩ : l.headD 0 ≠ p ∧ r ∣ l.headD 0+1 ∧ r ∣ p+1 := of_decide_eq_true hc
      exact hn (unique r rp rl _ lm p tm ha hb)

private theorem table_sound {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p))
    (rows : List (ℕ × ℕ × List ℕ × Option (List ℕ)))
    (verified : (rows.all fun (d, r, l, other) =>
      (decide ((l.getLastD 0).Prime ∧ 3 < l.getLastD 0 ∧ l.getLastD 0 ∣ 3^d+1) &&
              l.all (fun p => decide (p.Prime ∧ 3<p)) &&
              (l.zip l.tail).all (fun w => decide (w.1 ∣ w.2+1)) &&
              decide (r.Prime ∧ 3<r) &&
              (match other with
              | none => decide (r^2 ∣ l.headD 0+1)
              | some [] => decide (r ∣ 3^d+1 ∧ r ∣ l.headD 0+1)
              | some (p :: tail) =>
                let t := p :: tail
                decide ((t.getLastD 0).Prime ∧ 3<t.getLastD 0 ∧ t.getLastD 0 ∣ 3^d+1) &&
                  t.all (fun s => decide (s.Prime ∧ 3<s)) &&
                  (t.zip t.tail).all (fun w => decide (w.1 ∣ w.2+1)) &&
                  decide (l.headD 0 ≠ p ∧ r ∣ l.headD 0+1 ∧ r ∣ p+1)))) = true) :
    ∀ d ∈ rows.map (fun row => row.1), e % (2*d) ≠ d := by
  have kernel (p : ℕ) (pp : p.Prime) (h : p ∣ 3^e) : p ∈ ({3} : Finset ℕ) :=
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow h))
  have input : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(primes p hp).1, by have h := (primes p hp).2; omega⟩
  obtain ⟨child, _, unique, _, _, square, root, disjoint⟩ := facts input kernel balance
  intro d hd
  obtain ⟨⟨d, r, l, other⟩, hm, rfl⟩ := List.mem_map.mp hd
  have out {p : ℕ} (h : 3 < p) : p ∉ ({3} : Finset ℕ) := by simp; omega
  exact no_layer
    (fun p hp hl => child p hp (by omega) (out hl))
    (fun p hp hl => root p hp (by omega) (out hl))
    (fun p hp hl q hq => by simpa only [pow_two] using square p hp (by omega) (out hl) q hq)
    (fun p hp hl => unique p hp (by omega) (out hl))
    (fun p hp hl => disjoint p hp (by omega) (out hl))
    (List.all_eq_true.mp verified _ hm)

private theorem numeric_seed {q d : ℕ} (h : (3 : ZMod q)^d+1 = 0) : q ∣ 3^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  exact h
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_1 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [802, 808, 810, 818, 828, 834, 840, 846, 852, 854, 858, 860], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(802, 13, [182857], none),
      (808, 11, [145441], none),
      (810, 7, [97, 1163, 4651, 288361], none),
      (818, 7, [13, 1637], some [1637]),
      (828, 5, [829, 1657, 3313], some [89, 92737]),
      (834, 277, [153457], none),
      (840, 41, [3361], none),
      (846, 7, [587, 2347, 145513], none),
      (852, 7, [13, 10711, 149953], some [149953]),
      (854, 5, [19, 1709], some [1709]),
      (858, 17, [101, 3433], some [3433]),
      (860, 7, [41, 1721], some [1721])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_2 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [864, 866, 868, 888, 894, 898, 902, 930, 932, 934, 942, 946], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(864, 19, [331777], some [3457]),
      (866, 17, [1733], none),
      (868, 11, [263, 895777], some [131, 895777]),
      (888, 73, [10657], none),
      (894, 5, [29, 10729], some [10729]),
      (898, 11, [109, 353813], some [4091, 73637]),
      (902, 5, [919, 211369, 1268213], some [211369, 1268213]),
      (930, 5, [1069, 2137, 4273, 316201], some [19, 37, 316201]),
      (932, 7, [3527, 359753], none),
      (934, 13, [2027, 190537], none),
      (942, 5, [29, 3769, 7537], some [3769, 7537]),
      (946, 5, [69959, 2938277], some [3209, 327317])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_3 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [954, 960, 974, 978, 984, 988, 998, 1006, 1008, 1014, 1024, 1026], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(954, 5, [769, 50753, 304517, 3045169], some [3045169]),
      (960, 7, [41, 495361], some [495361]),
      (974, 5, [1949], none),
      (978, 5, [139, 489001], some [59, 50857]),
      (984, 37, [82657, 165313], some [5623, 78721]),
      (988, 5, [149, 10429, 187721], none),
      (998, 7, [251, 83833], some [167, 83833]),
      (1006, 5, [3709, 734381], some [2955629]),
      (1008, 5, [19, 37, 73, 241921], some [829, 1657, 241921]),
      (1014, 5, [1429, 3638233], some [19, 3638233]),
      (1024, 5, [29, 521, 59393], some [19, 59393]),
      (1026, 13, [28729], none)]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_4 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1028, 1030, 1034, 1048, 1056, 1064, 1080, 1084, 1088, 1106, 1118, 1120], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1028, 5, [1489, 8933, 518113], some [29, 518113]),
      (1030, 5, [149, 47381], none),
      (1034, 23, [49633], some [2069]),
      (1048, 7, [83, 331, 12577], some [23057]),
      (1056, 5, [1669, 684289], some [684289]),
      (1064, 7, [293, 40433], none),
      (1080, 5, [149, 8641], none),
      (1084, 5, [208129], some [153929]),
      (1088, 5, [19, 198017], some [28289]),
      (1106, 7, [419, 7541, 165901, 331801, 663601], some [41, 2213]),
      (1118, 5, [6709, 13417, 26833], some [179, 136397]),
      (1120, 5, [19, 37, 73, 78401], some [179, 78401])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_5 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1134, 1136, 1146, 1150, 1162, 1180, 1182, 1188, 1190, 1202, 1206, 1208], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1134, 7, [41, 983, 752977], some [307, 613, 45361]),
      (1136, 5, [19, 379, 2273], some [379, 2273]),
      (1146, 11, [1759, 151273], some [43, 151273]),
      (1150, 5, [389, 3889, 241117, 1446701], some [3889, 241117, 1446701]),
      (1162, 5, [149, 11621], none),
      (1180, 7, [83, 22907, 2886281], some [2886281]),
      (1182, 7, [18913], none),
      (1188, 5, [3559249], none),
      (1190, 5, [199, 397, 2381], none),
      (1202, 5, [229, 457, 461569], some [461569]),
      (1206, 5, [59, 82009], some [82009]),
      (1208, 7, [96137, 384547, 2307281], none)]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_6 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1212, 1222, 1224, 1228, 1234, 1236, 1238, 1240, 1262, 1264, 1274, 1282], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1212, 5, [1338049], none),
      (1222, 7, [41, 491, 43207, 86413, 1209781, 2419561], some [1209781, 2419561]),
      (1224, 5, [19, 37, 663409, 1326817], some [663409, 1326817]),
      (1228, 5, [79, 27017], some [19, 27017]),
      (1234, 5, [829249], none),
      (1236, 5, [11059, 420241], some [19, 420241]),
      (1238, 5, [19, 607, 1213, 240173], some [59, 2477]),
      (1240, 5, [379, 4547, 27281], some [3169, 57041]),
      (1262, 7, [484609], none),
      (1264, 61, [487, 224993], some [1741793]),
      (1274, 5, [2549], none),
      (1282, 7, [1553, 382037], some [41, 382037])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_7 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1284, 1286, 1300, 1302, 1304, 1308, 1314, 1336, 1346, 1350, 1352, 1358], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1284, 5, [3636289], some [3584929]),
      (1286, 11, [24551, 540121], some [540121]),
      (1300, 5, [269, 15601], some [29, 15601]),
      (1302, 5, [449, 26041], none),
      (1304, 5, [15649], none),
      (1308, 5, [829, 1657, 9941, 99409, 198817], some [99409, 198817]),
      (1314, 5, [9199, 18397, 36793], none),
      (1336, 5, [4409, 44089, 88177, 176353], some [44089, 88177, 176353]),
      (1346, 5, [449, 2693], none),
      (1350, 7, [97, 193, 1543, 21601], none),
      (1352, 5, [100049], none),
      (1358, 5, [4889, 48889], some [48889])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_8 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1364, 1368, 1370, 1372, 1376, 1386, 1388, 1396, 1408, 1410, 1412, 1418], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1364, 7, [13, 2729], some [2729]),
      (1368, 5, [5009, 651169], some [651169]),
      (1370, 5, [229, 457, 2741], some [59, 347981]),
      (1372, 5, [29, 14731, 559777], some [19, 559777]),
      (1376, 17, [113933, 1139329], some [2753]),
      (1386, 7, [97, 128621, 1286209], none),
      (1388, 7, [8329, 16657], none),
      (1396, 5, [199, 184273], none),
      (1408, 13, [337, 123341, 1233409], none),
      (1410, 7, [2769241], some [5641]),
      (1412, 5, [14779, 443369], some [443369]),
      (1418, 11, [43, 2837], some [2837])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_9 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1422, 1426, 1452, 1454, 1458, 1468, 1470, 1472, 1478, 1484, 1494, 1514], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1422, 5, [569, 5689], some [5689]),
      (1426, 7, [13, 5953, 750077], some [750077]),
      (1452, 5, [34849, 69697], none),
      (1454, 7, [97, 2909], none),
      (1458, 7, [1931, 1154737], some [13, 1154737]),
      (1468, 7, [13, 155609], some [155609]),
      (1470, 11, [241, 29401], none),
      (1472, 7, [214913], none),
      (1478, 5, [3449, 20693], none),
      (1484, 11, [35617], some [2969]),
      (1494, 7, [223, 29881], some [139, 11953]),
      (1514, 53, [893261], none)]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_10 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1520, 1522, 1526, 1530, 1544, 1550, 1566, 1604, 1606, 1610, 1622, 1628], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1520, 13, [3041], none),
      (1522, 5, [51749], none),
      (1526, 11, [241, 9157, 18313], none),
      (1530, 6121, [12241], some []),
      (1544, 13, [4211, 92641], some [103, 3089]),
      (1550, 5, [19, 379, 757, 65101, 130201], some [379, 757, 65101, 130201]),
      (1566, 7, [3373, 87697, 175393], some [13, 87697, 175393]),
      (1604, 5, [692929], some [3209]),
      (1606, 13, [103, 2677, 16061], some [2677, 16061]),
      (1610, 7, [97, 1163, 946681, 1893361], none),
      (1622, 5, [379, 757, 22709], some [22709]),
      (1628, 7, [13, 181, 3257], some [181, 3257])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_11 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1634, 1638, 1640, 1656, 1658, 1664, 1684, 1692, 1694, 1696, 1702, 1706], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1634, 5, [149, 98041], none),
      (1638, 5, [29, 3426697], some [1402129, 2804257]),
      (1640, 5, [269, 101681], some [89, 22961]),
      (1656, 5, [13249, 26497], none),
      (1658, 7, [467557, 935113], none),
      (1664, 5, [19, 37, 3329], some [3329]),
      (1684, 5, [37049], none),
      (1692, 5, [412849], none),
      (1694, 5, [918149], none),
      (1696, 11, [43, 30529, 61057], some [263, 264577]),
      (1702, 11, [43, 2837, 17021], some [2837, 17021]),
      (1706, 5, [19, 569, 3413], some [569, 3413])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem even_layers_12 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1708, 1720, 1724, 1730, 1736, 1740, 1746, 1770, 1778, 1790, 1796], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1708, 11, [9679, 58073], none),
      (1720, 19, [58481], none),
      (1724, 5, [3449], none),
      (1730, 17, [577, 3461], none),
      (1736, 5, [291649], none),
      (1740, 59, [6961], none),
      (1746, 19, [113, 77743, 2954233], some [2954233]),
      (1770, 17, [577, 3823201], none),
      (1778, 13, [170689], none),
      (1790, 5, [199, 3581], none),
      (1796, 5, [599, 3593], none)]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

private theorem even_layers {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [802, 808, 810, 818, 828, 834, 840, 846, 852, 854, 858, 860, 864, 866, 868, 888, 894, 898, 902,
      930, 932, 934, 942, 946, 954, 960, 974, 978, 984, 988, 998, 1006, 1008, 1014, 1024, 1026, 1028,
      1030, 1034, 1048, 1056, 1064, 1080, 1084, 1088, 1106, 1118, 1120, 1134, 1136, 1146, 1150, 1162,
      1180, 1182, 1188, 1190, 1202, 1206, 1208, 1212, 1222, 1224, 1228, 1234, 1236, 1238, 1240, 1262,
      1264, 1274, 1282, 1284, 1286, 1300, 1302, 1304, 1308, 1314, 1336, 1346, 1350, 1352, 1358, 1364,
      1368, 1370, 1372, 1376, 1386, 1388, 1396, 1408, 1410, 1412, 1418, 1422, 1426, 1452, 1454, 1458,
      1468, 1470, 1472, 1478, 1484, 1494, 1514, 1520, 1522, 1526, 1530, 1544, 1550, 1566, 1604, 1606,
      1610, 1622, 1628, 1634, 1638, 1640, 1656, 1658, 1664, 1684, 1692, 1694, 1696, 1702, 1706, 1708,
      1720, 1724, 1730, 1736, 1740, 1746, 1770, 1778, 1790, 1796], e % (2*d) ≠ d := by
  change ∀ d ∈ ([802, 808, 810, 818, 828, 834, 840, 846, 852, 854, 858, 860]
      ++ [864, 866, 868, 888, 894, 898, 902, 930, 932, 934, 942, 946]
      ++ [954, 960, 974, 978, 984, 988, 998, 1006, 1008, 1014, 1024, 1026]
      ++ [1028, 1030, 1034, 1048, 1056, 1064, 1080, 1084, 1088, 1106, 1118, 1120]
      ++ [1134, 1136, 1146, 1150, 1162, 1180, 1182, 1188, 1190, 1202, 1206, 1208]
      ++ [1212, 1222, 1224, 1228, 1234, 1236, 1238, 1240, 1262, 1264, 1274, 1282]
      ++ [1284, 1286, 1300, 1302, 1304, 1308, 1314, 1336, 1346, 1350, 1352, 1358]
      ++ [1364, 1368, 1370, 1372, 1376, 1386, 1388, 1396, 1408, 1410, 1412, 1418]
      ++ [1422, 1426, 1452, 1454, 1458, 1468, 1470, 1472, 1478, 1484, 1494, 1514]
      ++ [1520, 1522, 1526, 1530, 1544, 1550, 1566, 1604, 1606, 1610, 1622, 1628]
      ++ [1634, 1638, 1640, 1656, 1658, 1664, 1684, 1692, 1694, 1696, 1702, 1706]
      ++ [1708, 1720, 1724, 1730, 1736, 1740, 1746, 1770, 1778, 1790, 1796]), e % (2*d) ≠ d
  intro d hd
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_12 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_11 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_10 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_9 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_8 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_7 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_6 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_5 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_4 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_3 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact even_layers_2 primes balance d hit
  exact even_layers_1 primes balance d hd

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_1 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [807, 809, 813, 817, 829, 831, 833, 835, 843, 849, 861, 863], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(807, 5, [199, 1193, 54877], none),
      (809, 5, [859, 305803], some [89, 305803]),
      (813, 5, [89, 2230873], some [29269, 58537]),
      (817, 5, [19, 569, 63727], some [569, 63727]),
      (829, 5, [9949], none),
      (831, 7, [8861, 1630423], some [13, 1663]),
      (833, 11, [23627, 519793], some [519793]),
      (835, 5, [19, 1778551], some [179, 5011]),
      (843, 5, [19, 151, 20233], some [5059]),
      (849, 5, [1699], none),
      (861, 5, [454609], some [49939]),
      (863, 5, [548869], some [5179])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_2 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [867, 869, 873, 879, 881, 883, 885, 887, 889, 891, 897, 903], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(867, 11, [461, 494191], some [2795209]),
      (869, 5, [149, 10429], none),
      (873, 7, [19207], none),
      (879, 7, [2297707], none),
      (881, 5, [782329], some [121579]),
      (883, 7, [22637, 498013], none),
      (885, 5, [19249, 153991], none),
      (887, 11, [5323], none),
      (889, 5, [517399], none),
      (891, 7, [97, 193, 106921], none),
      (897, 5, [359, 2153, 12917, 129169], some [129169]),
      (903, 7, [139, 3613], some [13, 3613])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_3 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [909, 911, 915, 919, 925, 927, 931, 935, 937, 939, 961, 963], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(909, 7, [293, 301789], none),
      (911, 23, [32797], none),
      (915, 7, [4283, 402601], some [7321]),
      (919, 5, [1003549], none),
      (925, 7, [251, 16063, 1670551], some [13, 1670551]),
      (927, 3709, [7417], some []),
      (931, 7, [4297, 111721], some [13, 111721]),
      (935, 7, [22441], none),
      (937, 19, [37, 5623], some [5623]),
      (939, 11, [43, 6277, 12553, 477013], some [2683, 37561]),
      (961, 5, [199, 1193, 69193], none),
      (963, 7, [616321], none)]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_4 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [965, 967, 969, 973, 977, 979, 981, 993, 995, 999, 1003, 1013], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(965, 7, [13, 181, 5791], some [181, 5791]),
      (967, 5, [149, 2383, 133447], none),
      (969, 7, [139, 277, 3877], some [3877]),
      (973, 5, [19, 37, 73, 5839], some [5839]),
      (977, 5, [1319, 29017, 580339], some [580339]),
      (979, 5, [19, 227, 4993, 99859], some [99859]),
      (981, 7, [13, 5641, 45127], some [5641, 45127]),
      (993, 7, [1609, 3217, 38603, 617647], some [1987]),
      (995, 7, [97, 193, 2393971], none),
      (999, 5, [1999], none),
      (1003, 7, [1021, 14293, 114343], some [14293, 114343]),
      (1013, 5, [19, 6079], some [6079])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_5 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1017, 1045, 1047, 1055, 1061, 1065, 1077, 1081, 1095, 1105, 1107, 1125], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1017, 5, [3229, 258319], some [258319]),
      (1045, 7, [6271], none),
      (1047, 13, [7591, 60727], some [77479]),
      (1055, 7, [83, 94951], some [13, 94951]),
      (1061, 7, [2687, 59113, 827581], some [827581]),
      (1065, 5, [359, 63901], some [89, 63901]),
      (1077, 7, [318793], none),
      (1081, 5, [499, 12973], none),
      (1095, 15331, [30661], some []),
      (1105, 7, [5683, 79561], none),
      (1107, 5, [439, 50923], some [29, 50923]),
      (1125, 7, [97, 11251], none)]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_6 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1129, 1131, 1137, 1139, 1141, 1143, 1145, 1149, 1151, 1155, 1161, 1171], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1129, 5, [499, 27943, 223543], none),
      (1131, 5, [499, 33931], none),
      (1137, 5, [4549], none),
      (1139, 5, [19, 1367, 13669], some [13669]),
      (1141, 5, [19, 5167, 3265543], some [79, 3265543]),
      (1143, 41, [3361, 141161, 564643], none),
      (1145, 19, [113, 677, 1209121], some [1209121]),
      (1149, 11, [4597], none),
      (1151, 7, [13, 1637, 88397, 883969], some [1637, 88397, 883969]),
      (1155, 17, [2311], none),
      (1161, 5, [29, 401707], some [3352969]),
      (1171, 7, [251, 7027], some [7027])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_7 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1173, 1191, 1197, 1203, 1205, 1209, 1211, 1215, 1217, 1219, 1227, 1233], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1173, 7, [587, 2347], none),
      (1191, 5, [92899], none),
      (1197, 5, [479, 4789], some [4789]),
      (1203, 19, [7219], none),
      (1205, 11, [578401], some [101221]),
      (1209, 23, [16927], none),
      (1211, 13, [14533], none),
      (1215, 7, [83, 289171], some [13, 289171]),
      (1217, 7, [251, 1752481], some [138739]),
      (1219, 5, [19, 14629], some [14629]),
      (1227, 13, [337, 95707], none),
      (1233, 7, [97, 193, 44389], none)]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_8 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1239, 1251, 1253, 1261, 1271, 1277, 1279, 1283, 1291, 1295, 1297, 1299], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1239, 5, [11399, 113989], none),
      (1251, 5, [185149], none),
      (1253, 5, [19, 113, 481153], some [2129, 481153]),
      (1261, 5, [22699], none),
      (1271, 7, [83, 1014259], some [13, 1014259]),
      (1277, 5, [30649], none),
      (1279, 5, [79, 53719], some [53719]),
      (1283, 5, [585049], none),
      (1291, 5, [19, 113, 3896239], some [3896239]),
      (1295, 5, [409, 15541], some [19, 15541]),
      (1297, 7, [97, 193, 1543, 178987], none),
      (1299, 7, [41, 49363], some [49363])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_9 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1311, 1317, 1325, 1327, 1329, 1333, 1347, 1353, 1363, 1367, 1371, 1373], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1311, 5, [76039], some [36709]),
      (1317, 7, [12347, 197551], none),
      (1325, 5, [199, 318001], none),
      (1327, 7, [13, 181, 7963], some [181, 7963]),
      (1329, 5, [19, 2659], some [2659]),
      (1333, 5, [419, 7541, 527869], some [527869]),
      (1347, 5, [19, 37, 1382023], some [29, 1382023]),
      (1353, 5, [21649], none),
      (1363, 5, [19, 151, 1954543], some [809, 1954543]),
      (1367, 13, [123031], none),
      (1371, 17, [20807, 707437], none),
      (1373, 7, [13, 103, 4943, 49429], some [16477])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_10 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1375, 1377, 1389, 1395, 1401, 1405, 1407, 1413, 1415, 1419, 1421, 1425], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1375, 19, [7219, 57751], none),
      (1377, 5, [29, 173, 691, 3425977], some [19, 37, 3425977]),
      (1389, 5, [1683469], some [72229]),
      (1395, 5, [349, 2791, 5581], none),
      (1401, 11, [241, 2235997], none),
      (1405, 7, [251, 3011, 12043, 168601, 337201], some [168601, 337201]),
      (1407, 5, [1759, 14071], some [104119]),
      (1413, 11, [43, 257, 5653], some [5653]),
      (1415, 5, [7489, 3429961], some [229, 3429961]),
      (1419, 5, [59, 613009], some [613009]),
      (1421, 7, [41, 8527], some [13, 8527]),
      (1425, 17, [38861, 932663, 3730651], some [67, 74101, 148201])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_11 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1445, 1451, 1461, 1473, 1481, 1491, 1503, 1513, 1515, 1517, 1521, 1525], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1445, 37, [52021], none),
      (1451, 7, [13, 311, 8707], some [8707]),
      (1461, 5, [420769], some [11689]),
      (1473, 11, [67759], none),
      (1481, 5, [89, 1244041], some [29, 1244041]),
      (1491, 5, [139, 32803], some [59, 32803]),
      (1503, 7, [167, 2003, 248371, 1986967, 3973933], some [307, 144289]),
      (1513, 5, [19, 37, 73, 1459, 46687, 653617], some [1459, 46687, 653617]),
      (1515, 7, [139, 3399661], some [3399661]),
      (1517, 5, [19, 569, 9103], some [569, 9103]),
      (1521, 7, [83, 10457, 167311], some [10457, 167311]),
      (1525, 5, [1619, 16189, 32377, 841801], some [16189, 32377, 841801])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_12 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1529, 1541, 1545, 1557, 1573, 1577, 1581, 1593, 1595, 1599, 1603, 1609], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1529, 23, [827, 2265979], some [137, 2265979]),
      (1541, 5, [89, 166429], some [166429]),
      (1545, 17, [80341, 160681], none),
      (1557, 5, [89, 6229], some [6229]),
      (1573, 5, [59, 9439], some [9439]),
      (1577, 11, [94621], none),
      (1581, 7, [13, 230827], some [3163]),
      (1593, 11, [241, 318601, 637201], none),
      (1595, 5, [89, 1601, 851731], some [19, 851731]),
      (1599, 5, [1999, 15991], none),
      (1603, 5, [19, 37, 9619], some [9619]),
      (1609, 5, [19, 30893, 308929], some [308929])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_13 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1611, 1617, 1621, 1629, 1643, 1647, 1653, 1655, 1665, 1667, 1677, 1683], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1611, 5, [592849], none),
      (1617, 5, [19, 37, 73, 7883, 126127], some [22639]),
      (1621, 5, [1459, 29179], some [29179]),
      (1629, 7, [13033], none),
      (1643, 5, [29, 9859], some [9859]),
      (1647, 5, [199, 3027187], none),
      (1653, 5, [26449], none),
      (1655, 13, [139021, 278041], some [9931]),
      (1665, 7, [3331], none),
      (1667, 7, [643, 90019], some [90019]),
      (1677, 5, [3169, 19013, 3042079], some [3042079]),
      (1683, 5, [139, 124543], some [19, 104347])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_14 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1685, 1693, 1709, 1711, 1715, 1719, 1725, 1731, 1733, 1737, 1739, 1757], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1685, 17, [577, 465061], none),
      (1693, 13, [1091, 1797967], some [103, 1797967]),
      (1709, 5, [3199249], none),
      (1711, 10267, [20533], some []),
      (1715, 7, [293, 1636111], none),
      (1719, 7, [41257], none),
      (1725, 5, [1049, 155251, 310501], none),
      (1731, 7, [433, 3463], some [252727]),
      (1733, 5, [10399], none),
      (1737, 17, [14177, 1928071], some [1928071]),
      (1739, 5, [1116439], some [281719]),
      (1757, 5, [599, 52711], none)]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem odd_layers_15 {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [1773, 1783, 1785], e % (2*d) ≠ d := by
  exact table_sound primes balance
    [(1773, 7, [41, 159571], some [159571]),
      (1783, 13, [103, 823, 21397, 42793], some [21397, 42793]),
      (1785, 19, [37, 14281], some [3571])]
    (by
      norm_num [List.all, List.getLastD, List.headD, List.tail, List.zip]
      repeat' apply And.intro
      all_goals
        apply numeric_seed
        reduce_mod_char)

private theorem odd_layers {a e : ℕ} {P : Finset ℕ}
    (primes : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (balance : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ d ∈ [807, 809, 813, 817, 829, 831, 833, 835, 843, 849, 861, 863, 867, 869, 873, 879, 881, 883, 885,
      887, 889, 891, 897, 903, 909, 911, 915, 919, 925, 927, 931, 935, 937, 939, 961, 963, 965, 967, 969,
      973, 977, 979, 981, 993, 995, 999, 1003, 1013, 1017, 1045, 1047, 1055, 1061, 1065, 1077, 1081,
      1095, 1105, 1107, 1125, 1129, 1131, 1137, 1139, 1141, 1143, 1145, 1149, 1151, 1155, 1161, 1171,
      1173, 1191, 1197, 1203, 1205, 1209, 1211, 1215, 1217, 1219, 1227, 1233, 1239, 1251, 1253, 1261,
      1271, 1277, 1279, 1283, 1291, 1295, 1297, 1299, 1311, 1317, 1325, 1327, 1329, 1333, 1347, 1353,
      1363, 1367, 1371, 1373, 1375, 1377, 1389, 1395, 1401, 1405, 1407, 1413, 1415, 1419, 1421, 1425,
      1445, 1451, 1461, 1473, 1481, 1491, 1503, 1513, 1515, 1517, 1521, 1525, 1529, 1541, 1545, 1557,
      1573, 1577, 1581, 1593, 1595, 1599, 1603, 1609, 1611, 1617, 1621, 1629, 1643, 1647, 1653, 1655,
      1665, 1667, 1677, 1683, 1685, 1693, 1709, 1711, 1715, 1719, 1725, 1731, 1733, 1737, 1739, 1757,
      1773, 1783, 1785], e % (2*d) ≠ d := by
  change ∀ d ∈ ([807, 809, 813, 817, 829, 831, 833, 835, 843, 849, 861, 863]
      ++ [867, 869, 873, 879, 881, 883, 885, 887, 889, 891, 897, 903]
      ++ [909, 911, 915, 919, 925, 927, 931, 935, 937, 939, 961, 963]
      ++ [965, 967, 969, 973, 977, 979, 981, 993, 995, 999, 1003, 1013]
      ++ [1017, 1045, 1047, 1055, 1061, 1065, 1077, 1081, 1095, 1105, 1107, 1125]
      ++ [1129, 1131, 1137, 1139, 1141, 1143, 1145, 1149, 1151, 1155, 1161, 1171]
      ++ [1173, 1191, 1197, 1203, 1205, 1209, 1211, 1215, 1217, 1219, 1227, 1233]
      ++ [1239, 1251, 1253, 1261, 1271, 1277, 1279, 1283, 1291, 1295, 1297, 1299]
      ++ [1311, 1317, 1325, 1327, 1329, 1333, 1347, 1353, 1363, 1367, 1371, 1373]
      ++ [1375, 1377, 1389, 1395, 1401, 1405, 1407, 1413, 1415, 1419, 1421, 1425]
      ++ [1445, 1451, 1461, 1473, 1481, 1491, 1503, 1513, 1515, 1517, 1521, 1525]
      ++ [1529, 1541, 1545, 1557, 1573, 1577, 1581, 1593, 1595, 1599, 1603, 1609]
      ++ [1611, 1617, 1621, 1629, 1643, 1647, 1653, 1655, 1665, 1667, 1677, 1683]
      ++ [1685, 1693, 1709, 1711, 1715, 1719, 1725, 1731, 1733, 1737, 1739, 1757]
      ++ [1773, 1783, 1785]), e % (2*d) ≠ d
  intro d hd
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_15 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_14 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_13 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_12 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_11 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_10 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_9 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_8 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_7 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_6 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_5 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_4 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_3 primes balance d hit
  rcases List.mem_append.mp hd with hd | hit
  swap
  · exact odd_layers_2 primes balance d hit
  exact odd_layers_1 primes balance d hd
/-- The residual bound for even ternary exponents. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e → Even e →
    (∀ d ∈ ({502, 508, 512, 514, 524, 526, 538, 542, 548, 554, 556, 562, 566, 586, 596, 604, 614, 622,
      626, 628, 634, 652, 662, 668, 674, 692, 694, 698, 706, 716, 718, 724, 734, 746, 758, 766, 772, 778,
      788, 794, 796} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ d ∈ [802, 808, 810, 818, 828, 834, 840, 846, 852, 854, 858, 860, 864, 866, 868, 888, 894, 898,
      902, 930, 932, 934, 942, 946, 954, 960, 974, 978, 984, 988, 998, 1006, 1008, 1014, 1024, 1026,
      1028, 1030, 1034, 1048, 1056, 1064, 1080, 1084, 1088, 1106, 1118, 1120, 1134, 1136, 1146, 1150,
      1162, 1180, 1182, 1188, 1190, 1202, 1206, 1208, 1212, 1222, 1224, 1228, 1234, 1236, 1238, 1240,
      1262, 1264, 1274, 1282, 1284, 1286, 1300, 1302, 1304, 1308, 1314, 1336, 1346, 1350, 1352, 1358,
      1364, 1368, 1370, 1372, 1376, 1386, 1388, 1396, 1408, 1410, 1412, 1418, 1422, 1426, 1452, 1454,
      1458, 1468, 1470, 1472, 1478, 1484, 1494, 1514, 1520, 1522, 1526, 1530, 1544, 1550, 1566, 1604,
      1606, 1610, 1622, 1628, 1634, 1638, 1640, 1656, 1658, 1664, 1684, 1692, 1694, 1696, 1702, 1706,
      1708, 1720, 1724, 1730, 1736, 1740, 1746, 1770, 1778, 1790, 1796], e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,
      51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,
      94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,
      152,155,157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3^e+1) = Nat.gcd e 2 →
    Nat.gcd a (2^a+1) = (if Odd a then 3^padicValNat 3 a else 1) →
    ∀ P : Finset ℕ, (∀ q ∈ P, Nat.Prime q ∧ 3 < q) →
    (2 ^ a + 1) * (3 ^ e + 1) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ q ∈ P, q) →
    ((3 ^ e + 1).primeFactors.erase 2).card ≤ B

/-- The residual bound for odd ternary exponents. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a e : ℕ, 0 < a → 800 < e → Odd e →
    (∀ d ∈ ({503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 587, 593, 599, 601, 607, 613, 617, 619,
      631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757,
      761, 769, 773, 787, 797} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ d ∈ [807, 809, 813, 817, 829, 831, 833, 835, 843, 849, 861, 863, 867, 869, 873, 879, 881, 883,
      885, 887, 889, 891, 897, 903, 909, 911, 915, 919, 925, 927, 931, 935, 937, 939, 961, 963, 965, 967,
      969, 973, 977, 979, 981, 993, 995, 999, 1003, 1013, 1017, 1045, 1047, 1055, 1061, 1065, 1077, 1081,
      1095, 1105, 1107, 1125, 1129, 1131, 1137, 1139, 1141, 1143, 1145, 1149, 1151, 1155, 1161, 1171,
      1173, 1191, 1197, 1203, 1205, 1209, 1211, 1215, 1217, 1219, 1227, 1233, 1239, 1251, 1253, 1261,
      1271, 1277, 1279, 1283, 1291, 1295, 1297, 1299, 1311, 1317, 1325, 1327, 1329, 1333, 1347, 1353,
      1363, 1367, 1371, 1373, 1375, 1377, 1389, 1395, 1401, 1405, 1407, 1413, 1415, 1419, 1421, 1425,
      1445, 1451, 1461, 1473, 1481, 1491, 1503, 1513, 1515, 1517, 1521, 1525, 1529, 1541, 1545, 1557,
      1573, 1577, 1581, 1593, 1595, 1599, 1603, 1609, 1611, 1617, 1621, 1629, 1643, 1647, 1653, 1655,
      1665, 1667, 1677, 1683, 1685, 1693, 1709, 1711, 1715, 1719, 1725, 1731, 1733, 1737, 1739, 1757,
      1773, 1783, 1785], e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,
      51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,
      94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,
      152,155,157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    Nat.gcd e (3^e+1) = Nat.gcd e 2 →
    Nat.gcd a (2^a+1) = (if Odd a then 3^padicValNat 3 a else 1) →
    ∀ P : Finset ℕ, (∀ q ∈ P, Nat.Prime q ∧ 3 < q) →
    (2 ^ a + 1) * (3 ^ e + 1) * (∏ q ∈ P, (q + 1)) =
      2 ^ (a + 1) * 3 ^ e * (∏ q ∈ P, q) →
    ((3 ^ e + 1).primeFactors.erase 2).card ≤ B
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3_H2_R1.H1 := by
  intro h₁ h₂
  obtain ⟨b₁, evenBound⟩ := h₁
  obtain ⟨b₂, oddBound⟩ := h₂
  refine ⟨max b₁ b₂, ?_⟩
  intro a e ha he oldE oldA gcdE gcdA P primes balance
  rcases Nat.even_or_odd e with evenE | oddE
  · have nested : ({502, 508, 512, 514, 524, 526, 538, 542, 548, 554, 556, 562, 566, 586, 596, 604, 614, 622, 626, 628,
      634, 652, 662, 668, 674, 692, 694, 698, 706, 716, 718, 724, 734, 746, 758, 766, 772, 778, 788, 794,
      796} : Finset ℕ) ⊆
      ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557, 562, 563,
      566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619, 622, 626, 628, 631, 634,
      641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677, 683, 691, 692, 694, 698, 701, 706, 709,
      716, 718, 719, 724, 727, 733, 734, 739, 743, 746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787,
      788, 794, 796, 797} : Finset ℕ) := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have bound := evenBound a e ha he evenE
      (fun d hd => oldE d (nested hd)) (even_layers primes balance) oldA gcdE gcdA P primes balance
    exact bound.trans (le_max_left _ _)
  · have nested : ({503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641,
      643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769,
      773, 787, 797} : Finset ℕ) ⊆
      ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557, 562, 563,
      566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619, 622, 626, 628, 631, 634,
      641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677, 683, 691, 692, 694, 698, 701, 706, 709,
      716, 718, 719, 724, 727, 733, 734, 739, 743, 746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787,
      788, 794, 796, 797} : Finset ℕ) := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have bound := oddBound a e ha he oddE
      (fun d hd => oldE d (nested hd)) (odd_layers primes balance) oldA gcdE gcdA P primes balance
    exact bound.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R3_H2_R1_H1_R1
