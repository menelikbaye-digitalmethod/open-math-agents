import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3
import Mathlib

/-!
This refinement of the sole repeated prime 3 case proves 63 further
odd-multiple exclusions for the exponent of 3. It uses the successor collision
criterion and Pratt certificate machinery of DPS0340's PR #59558.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H4_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3 (kill_of_z3_cert)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one one_add_pow_dvd_of_odd_mul)

private def known0 : List ℕ := []

private theorem checked0 : ∀ p ∈ known0, Nat.Prime p := by simp [known0]

private def primeRows1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2351, 13, [(2, 1), (5, 2), (47, 1)]),
  (3449, 3, [(2, 3), (431, 1)]),
  (3467, 2, [(2, 1), (1733, 1)]),
  (3499, 2, [(2, 1), (3, 1), (11, 1), (53, 1)]),
  (3527, 5, [(2, 1), (41, 1), (43, 1)]),
  (3583, 3, [(2, 1), (3, 2), (199, 1)]),
  (3593, 3, [(2, 3), (449, 1)]),
  (3863, 5, [(2, 1), (1931, 1)]),
  (4073, 3, [(2, 3), (509, 1)]),
  (4441, 21, [(2, 3), (3, 1), (5, 1), (37, 1)]),
  (4703, 5, [(2, 1), (2351, 1)]),
  (4937, 3, [(2, 3), (617, 1)]),
  (5273, 3, [(2, 3), (659, 1)]),
  (5303, 5, [(2, 1), (11, 1), (241, 1)]),
  (5417, 3, [(2, 3), (677, 1)]),
  (6089, 3, [(2, 3), (761, 1)]),
  (6473, 3, [(2, 3), (809, 1)]),
  (6569, 3, [(2, 3), (821, 1)]),
  (7237, 2, [(2, 2), (3, 3), (67, 1)]),
  (7433, 3, [(2, 3), (929, 1)])]

private def known1 : List ℕ := primeRows1.map Prod.fst ++ known0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem checked1 : ∀ p ∈ known1, Nat.Prime p := by
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3.pratt_chunk_all_prime primeRows1 known0 checked0 (by decide +kernel)

private def primeRows2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (7529, 3, [(2, 3), (941, 1)]),
  (7817, 3, [(2, 3), (977, 1)]),
  (8629, 6, [(2, 2), (3, 1), (719, 1)]),
  (8933, 2, [(2, 2), (7, 1), (11, 1), (29, 1)]),
  (10607, 5, [(2, 1), (5303, 1)]),
  (12821, 2, [(2, 2), (5, 1), (641, 1)]),
  (14771, 2, [(2, 1), (5, 1), (7, 1), (211, 1)]),
  (14779, 3, [(2, 1), (3, 2), (821, 1)]),
  (17257, 5, [(2, 3), (3, 1), (719, 1)]),
  (21937, 7, [(2, 4), (3, 1), (457, 1)]),
  (22877, 2, [(2, 2), (7, 1), (19, 1), (43, 1)]),
  (25643, 2, [(2, 1), (12821, 1)]),
  (26921, 13, [(2, 3), (5, 1), (673, 1)]),
  (27017, 5, [(2, 3), (11, 1), (307, 1)]),
  (28219, 3, [(2, 1), (3, 1), (4703, 1)]),
  (28949, 2, [(2, 2), (7237, 1)]),
  (34513, 11, [(2, 4), (3, 1), (719, 1)]),
  (36761, 6, [(2, 3), (5, 1), (919, 1)]),
  (37049, 6, [(2, 3), (11, 1), (421, 1)]),
  (41233, 5, [(2, 4), (3, 1), (859, 1)])]

private def known2 : List ℕ := primeRows2.map Prod.fst ++ known1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem checked2 : ∀ p ∈ known2, Nat.Prime p := by
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3.pratt_chunk_all_prime primeRows2 known1 checked1 (by decide +kernel)

private def primeRows3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (46073, 5, [(2, 3), (13, 1), (443, 1)]),
  (47609, 6, [(2, 3), (11, 1), (541, 1)]),
  (55049, 6, [(2, 3), (7, 1), (983, 1)]),
  (58169, 6, [(2, 3), (11, 1), (661, 1)]),
  (72673, 5, [(2, 5), (3, 1), (757, 1)]),
  (87793, 5, [(2, 4), (3, 1), (31, 1), (59, 1)]),
  (94561, 14, [(2, 5), (3, 1), (5, 1), (197, 1)]),
  (95569, 14, [(2, 4), (3, 1), (11, 1), (181, 1)]),
  (108089, 6, [(2, 3), (59, 1), (229, 1)]),
  (153929, 6, [(2, 3), (71, 1), (271, 1)]),
  (155609, 6, [(2, 3), (53, 1), (367, 1)]),
  (184273, 5, [(2, 4), (3, 1), (11, 1), (349, 1)]),
  (230933, 2, [(2, 2), (13, 1), (4441, 1)]),
  (234089, 6, [(2, 3), (29, 1), (1009, 1)]),
  (252713, 5, [(2, 3), (31, 1), (1019, 1)]),
  (289489, 13, [(2, 4), (3, 1), (37, 1), (163, 1)]),
  (329081, 6, [(2, 3), (5, 1), (19, 1), (433, 1)]),
  (359753, 5, [(2, 3), (193, 1), (233, 1)]),
  (443129, 6, [(2, 3), (7, 1), (41, 1), (193, 1)]),
  (443369, 6, [(2, 3), (157, 1), (353, 1)])]

private def known3 : List ℕ := primeRows3.map Prod.fst ++ known2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem checked3 : ∀ p ∈ known3, Nat.Prime p := by
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3.pratt_chunk_all_prime primeRows3 known2 checked2 (by decide +kernel)

private def primeRows4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (518113, 11, [(2, 5), (3, 2), (7, 1), (257, 1)]),
  (579353, 5, [(2, 3), (139, 1), (521, 1)]),
  (680209, 7, [(2, 4), (3, 1), (37, 1), (383, 1)]),
  (692929, 7, [(2, 6), (3, 3), (401, 1)]),
  (769289, 6, [(2, 3), (13, 2), (569, 1)]),
  (777817, 5, [(2, 3), (3, 3), (13, 1), (277, 1)]),
  (790529, 6, [(2, 12), (193, 1)]),
  (855143, 5, [(2, 1), (239, 1), (1789, 1)]),
  (997057, 7, [(2, 6), (3, 3), (577, 1)]),
  (1188049, 23, [(2, 4), (3, 1), (53, 1), (467, 1)]),
  (1407449, 6, [(2, 3), (7, 1), (41, 1), (613, 1)]),
  (1455697, 10, [(2, 4), (3, 2), (11, 1), (919, 1)]),
  (1512281, 6, [(2, 3), (5, 1), (7, 1), (11, 1), (491, 1)]),
  (1555633, 5, [(2, 4), (3, 3), (13, 1), (277, 1)]),
  (2031937, 5, [(2, 6), (3, 1), (19, 1), (557, 1)]),
  (2426833, 5, [(2, 4), (3, 2), (19, 1), (887, 1)]),
  (2452897, 10, [(2, 5), (3, 3), (17, 1), (167, 1)]),
  (3072473, 5, [(2, 3), (13, 1), (31, 1), (953, 1)]),
  (3486097, 5, [(2, 4), (3, 2), (43, 1), (563, 1)]),
  (4156793, 5, [(2, 3), (503, 1), (1033, 1)])]

private def known4 : List ℕ := primeRows4.map Prod.fst ++ known3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem checked4 : ∀ p ∈ known4, Nat.Prime p := by
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3.pratt_chunk_all_prime primeRows4 known3 checked3 (by decide +kernel)

private def primeRows5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (4451849, 6, [(2, 3), (29, 1), (31, 1), (619, 1)]),
  (5130857, 5, [(2, 3), (179, 1), (3583, 1)]),
  (6935993, 5, [(2, 3), (7, 1), (211, 1), (587, 1)]),
  (7558129, 7, [(2, 4), (3, 2), (73, 1), (719, 1)]),
  (8028193, 5, [(2, 5), (3, 1), (241, 1), (347, 1)]),
  (12866929, 14, [(2, 4), (3, 1), (181, 1), (1481, 1)]),
  (14415113, 5, [(2, 3), (23, 1), (157, 1), (499, 1)]),
  (14505929, 6, [(2, 3), (523, 1), (3467, 1)])]

private def known5 : List ℕ := primeRows5.map Prod.fst ++ known4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem checked5 : ∀ p ∈ known5, Nat.Prime p := by
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3.pratt_chunk_all_prime primeRows5 known4 checked4 (by decide +kernel)

private def checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || known5.contains q) && (q != 2) && (q != 3) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || known5.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || known5.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((1 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))

private def rows1 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (236, 7, [41], [87793]),
  (524, 7, [41], [1049]),
  (556, 7, [41], [579353, 433]),
  (596, 5, [1193, 199], [1193, 199]),
  (652, 5, [289489, 28949], [289489]),
  (668, 7, [41], [2452897]),
  (716, 5, [1433, 239], [5130857, 855143, 37, 19]),
  (724, 5, [95569], [12866929]),
  (772, 7, [41], [443129, 14771, 1231]),
  (788, 7, [41], [94561, 13]),
  (916, 7, [41], [108089, 1201, 601]),
  (932, 7, [41], [359753, 3527]),
  (1028, 5, [518113, 29], [518113, 8933, 1489]),
  (1084, 7, [41], [153929]),
  (1108, 41, [], [1555633, 777817, 22877]),
  (1228, 5, [27017, 19], [27017, 79]),
  (1388, 31, [8028193], [8028193]),
  (1396, 5, [184273, 199], [184273, 199]),
  (1412, 5, [443369, 14779], [443369]),
  (1468, 7, [41], [155609]),
  (1532, 7, [41], [680209, 251]),
  (1604, 7, [41], [692929])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem rows1_ok : rows1.all checkCert = true := by decide +kernel

private def rows2 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (1684, 5, [37049], [37049]),
  (1724, 5, [3449], [3449]),
  (1732, 7, [41], [329081, 13]),
  (1772, 7, [41], [46073]),
  (1796, 5, [3593, 599], [3593, 599]),
  (1828, 7, [41], [21937]),
  (1868, 5, [1188049], [1188049]),
  (1964, 7, [41], [1512281, 307]),
  (1996, 7, [14415113], [14415113]),
  (2012, 7, [41], [4156793, 230933, 3499]),
  (2036, 7, [41], [4073]),
  (2092, 5, [14505929, 19], [14505929]),
  (2164, 23, [47609], [47609]),
  (2228, 7, [41], [2031937, 3863]),
  (2252, 7, [41], [3486097]),
  (2276, 5, [769289, 25643, 2137, 1069], [769289]),
  (2308, 7, [41], [997057, 10607, 13]),
  (2348, 7, [41], [6935993, 13]),
  (2452, 5, [1407449], [1407449]),
  (2468, 7, [41], [4937, 823, 103, 13]),
  (2476, 5, [4451849], [4451849]),
  (2636, 7, [41], [5273, 293])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem rows2_ok : rows2.all checkCert = true := by decide +kernel

private def rows3 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (2644, 7, [41], [58169]),
  (2692, 7, [41], [26921]),
  (2708, 7, [41], [5417]),
  (2876, 5, [34513, 17257, 8629], [7558129]),
  (3028, 7, [41], [72673]),
  (3044, 7, [41], [6089]),
  (3236, 7, [41], [6473, 83]),
  (3284, 5, [6569, 73, 37, 19], [6569]),
  (3436, 7, [41], [41233, 389, 13]),
  (3548, 7, [41], [2426833, 28219, 83]),
  (3676, 31, [36761, 557], [1455697]),
  (3716, 7, [41], [7433]),
  (3764, 7, [41], [7529, 251]),
  (3812, 41, [], [3072473, 1303, 163]),
  (3908, 41, [], [7817, 1303, 163]),
  (3932, 5, [55049], [55049]),
  (4036, 17, [234089], [234089]),
  (4076, 7, [41], [252713]),
  (2048, 13, [790529], [790529, 2027])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem rows3_ok : rows3.all checkCert = true := by decide +kernel

private def certificates : List (ℕ × ℕ × List ℕ × List ℕ) := rows1 ++ rows2 ++ rows3

private theorem all_verified : certificates.all checkCert = true := by
  simp [certificates, List.all_append, rows1_ok, rows2_ok, rows3_ok]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
private theorem cover :
    ([236, 524, 556, 596, 652, 668, 716, 724, 772, 788, 916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796, 1828, 1868, 1964, 1996, 2012, 2036, 2048, 2092, 2164, 2228, 2252, 2276, 2308, 2348, 2452, 2468, 2476, 2636, 2644, 2692, 2708, 2876, 3028, 3044, 3236, 3284, 3436, 3548, 3676, 3716, 3764, 3812, 3908, 3932, 4036, 4076] : List ℕ).all (fun d => certificates.any (fun c => c.1 == d)) = true := by
  decide +kernel

private theorem exclude_classes {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ([236, 524, 556, 596, 652, 668, 716, 724, 772, 788, 916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796, 1828, 1868, 1964, 1996, 2012, 2036, 2048, 2092, 2164, 2228, 2252, 2276, 2308, 2348, 2452, 2468, 2476, 2636, 2644, 2692, 2708, 2876, 3028, 3044, 3236, 3284, 3436, 3548, 3676, 3716, 3764, 3812, 3908, 3932, 4036, 4076] : List ℕ), e % (2 * d) ≠ d := by
  intro d hd residue
  have someCert := List.all_eq_true.mp cover d hd
  simp only [List.any_eq_true, beq_iff_eq] at someCert
  obtain ⟨⟨delta, q, path1, path2⟩, inCerts, eq⟩ := someCert
  dsimp only at eq
  subst d
  have hAB : (1 + 3 ^ delta) * 1 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := by
    simpa only [mul_one] using
      (one_add_pow_dvd_of_odd_mul (z := 3) residue).trans (dvd_mul_left _ _)
  have checked := List.all_eq_true.mp all_verified (delta, q, path1, path2) inCerts
  exact kill_of_z3_cert checked5 hP E hAB checked

private theorem only_three_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    ∀ d ∈ ([236, 524, 556, 596, 652, 668, 716, 724, 772, 788, 916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796, 1828, 1868, 1964, 1996, 2012, 2036, 2048, 2092, 2164, 2228, 2252, 2276, 2308, 2348, 2452, 2468, 2476, 2636, 2644, 2692, 2708, 2876, 3028, 3044, 3236, 3284, 3436, 3548, 3676, 3716, 3764, 3812, 3908, 3932, 4036, 4076] : List ℕ), n.factorization 3 % (2 * d) ≠ d := by
  have h3sq : 3 ^ 2 ∣ n := ((unique 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by decide)).trans h3sq, hn.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r rm r2 r3
    have rp := Nat.prime_of_mem_primeFactors rm
    have positive := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
    have small : ¬ 2 ≤ n.factorization r := fun high =>
      r3 ((unique r).mp ⟨rp, r2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr high⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3 (by decide) simple
  exact exclude_classes hP E

/-- The exponent is four modulo eight. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    4 ∣ n.factorization 3 → 44 ≤ n.factorization 3 → n.factorization 3 ≤ E →
    (n.factorization 3 % 8 = 4 ∧ 41 ∣ 1 + 3 ^ n.factorization 3 ∧ 41 ∣ n ∧ 7 ∣ n ∧
      (∀ d ∈ ({76, 116, 164, 268, 284, 428} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) ∧
      (∀ d ∈ ({6, 10, 12, 14, 15, 16, 17, 20, 22, 24, 25, 26, 33, 34, 35, 37, 38, 41, 46, 55, 56, 57, 59, 62, 63, 65, 68, 69, 74, 76, 77, 81, 82, 83, 86, 94, 95, 97, 107, 113, 116, 117, 118, 122, 131, 133, 134, 142, 143, 146, 149, 152, 155, 157, 159, 166, 178, 192, 194, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) →
    (∀ d ∈ ([236, 524, 556, 596, 652, 668, 716, 724, 772, 788, 916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796, 1828, 1868, 1964, 1996, 2012, 2036, 2092, 2164, 2228, 2252, 2276, 2308, 2348, 2452, 2468, 2476, 2636, 2644, 2692, 2708, 2876, 3028, 3044, 3236, 3284, 3436, 3548, 3676, 3716, 3764, 3812, 3908, 3932, 4036, 4076] : List ℕ), n.factorization 3 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => p % 3 = 1 ∧ ∀ q ∈ P, q % 3 = 2 → ¬ q ∣ p + 1)).card ≤ K

/-- The exponent is a multiple of 64. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    4 ∣ n.factorization 3 → 44 ≤ n.factorization 3 → n.factorization 3 ≤ E →
    (64∣ n.factorization 3 ∧ 64 ≤ n.factorization 3 ∧
      (∀ d ∈ ({256, 320, 1024} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) ∧
      (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) →
    (∀ d ∈ ([2048] : List ℕ), n.factorization 3 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => p % 3 = 1 ∧ ∀ q ∈ P, q % 3 = 2 → ¬ q ∣ p + 1)).card ≤ K

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1900000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3.H4 := by
  intro quarter large E
  obtain ⟨K, hK⟩ := quarter E
  obtain ⟨L, hL⟩ := large E
  refine ⟨max K L, ?_⟩
  intro n hn unique h4 h44 he cases
  have new := only_three_exclusions hn unique
  have inQuarter : (∀ d ∈ ([236, 524, 556, 596, 652, 668, 716, 724, 772, 788, 916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796, 1828, 1868, 1964, 1996, 2012, 2036, 2092, 2164, 2228, 2252, 2276, 2308, 2348, 2452, 2468, 2476, 2636, 2644, 2692, 2708, 2876, 3028, 3044, 3236, 3284, 3436, 3548, 3676, 3716, 3764, 3812, 3908, 3932, 4036, 4076] : List ℕ),
      n.factorization 3 % (2 * d) ≠ d) := by
    exact fun d hd => new d (by
      have hs : ([236, 524, 556, 596, 652, 668, 716, 724, 772, 788, 916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796, 1828, 1868, 1964, 1996, 2012, 2036, 2092, 2164, 2228, 2252, 2276, 2308, 2348, 2452, 2468, 2476, 2636, 2644, 2692, 2708, 2876, 3028, 3044, 3236, 3284, 3436, 3548, 3676, 3716, 3764, 3812, 3908, 3932, 4036, 4076] : List ℕ).all
          (fun x => ([236, 524, 556, 596, 652, 668, 716, 724, 772, 788, 916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796, 1828, 1868, 1964, 1996, 2012, 2036, 2048, 2092, 2164, 2228, 2252, 2276, 2308, 2348, 2452, 2468, 2476, 2636, 2644, 2692, 2708, 2876, 3028, 3044, 3236, 3284, 3436, 3548, 3676, 3716, 3764, 3812, 3908, 3932, 4036, 4076] : List ℕ).contains x) = true :=
        by decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hs d hd))
  have inLarge : (∀ d ∈ ([2048] : List ℕ),
      n.factorization 3 % (2 * d) ≠ d) := by
    exact fun d hd => new d (by
      have hs : ([2048] : List ℕ).all
          (fun x => ([236, 524, 556, 596, 652, 668, 716, 724, 772, 788, 916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796, 1828, 1868, 1964, 1996, 2012, 2036, 2048, 2092, 2164, 2228, 2252, 2276, 2308, 2348, 2452, 2468, 2476, 2636, 2644, 2692, 2708, 2876, 3028, 3044, 3236, 3284, 3436, 3548, 3676, 3716, 3764, 3812, 3908, 3932, 4036, 4076] : List ℕ).contains x) = true :=
        by decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp hs d hd))
  rcases cases with first | second
  · exact (hK n hn unique h4 h44 he first inQuarter).trans (le_max_left K L)
  · exact (hL n hn unique h4 h44 he second inLarge).trans (le_max_right K L)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3_H4_R1
