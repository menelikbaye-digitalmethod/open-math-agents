import OMAReductions.R_oeis_a064114_R1

namespace OMA.R_oeis_a064114_R1_H1_R1
open OMA.S_oeis_a064114

/- For the five-block branch, comparing (q+1)/q at successive lower bounds forces
   the first four blocks to be 3,5,7,d with d in {11,13,17,19}, and the last block
   is below 384. The four finite rows allow composite blocks and contain 95 products.
   The explicit subsets below use actual proper unitary divisors of each product. -/

/-- Factorization step. Obtain five increasing full blocks and the multiplicative sum.
Abundance excludes four or fewer odd blocks by the ratio bound below. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → IsUnitaryAbundant n → n.primeFactors.card ≤ 5 →
    ∃ a b c d e : ℕ, n = a*b*c*d*e ∧
      1 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧
      (∀ q ∈ [a,b,c,d,e], q % 2 = 1) ∧ [a,b,c,d,e].Pairwise Nat.Coprime ∧
      usigma n = (a+1)*(b+1)*(c+1)*(d+1)*(e+1)

/-- For six or more prime factors it suffices to represent the excess. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → IsUnitaryAbundant n → 6 ≤ n.primeFactors.card →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    ∃ s ⊆ (unitaryDivisors n).filter (· < n), ∑ x ∈ s, x = usigma n - 2*n

section

private theorem witness {n : ℕ} (ds : List ℕ) (hn : 0 < n)
    (ok : ds.all (fun x => decide (x < n ∧ n % x = 0 ∧ x.Coprime (n/x))) = true)
    (nd : ds.Nodup) (total : ds.sum = n) : IsUnitaryPseudoperfect n := by
  refine ⟨ds.toFinset, ?_, ?_⟩
  · intro x hx
    have h := List.all_eq_true.mp ok x (List.mem_toFinset.mp hx)
    have good : x < n ∧ n % x = 0 ∧ x.Coprime (n/x) := of_decide_eq_true h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero good.2.1, hn.ne'⟩, good.2.2⟩, good.1⟩
  · simpa using (List.sum_toFinset id nd).trans (by simpa using total)

private theorem case15015 : IsUnitaryPseudoperfect 15015 :=
  witness [1, 5, 165, 455, 715, 1001, 1155, 1365, 2145, 3003, 5005] (by decide) (by decide) (by decide) (by decide)

private theorem case19635 : IsUnitaryPseudoperfect 19635 :=
  witness [1, 17, 561, 595, 935, 1155, 1309, 1785, 2805, 3927, 6545] (by decide) (by decide) (by decide) (by decide)

private theorem case21945 : IsUnitaryPseudoperfect 21945 :=
  witness [1, 3, 19, 133, 627, 665, 1045, 1155, 1463, 1995, 3135, 4389, 7315] (by decide) (by decide) (by decide) (by decide)

private theorem case23205 : IsUnitaryPseudoperfect 23205 :=
  witness [1, 5, 91, 357, 595, 663, 1105, 1365, 1547, 1785, 3315, 4641, 7735] (by decide) (by decide) (by decide) (by decide)

private theorem case25935 : IsUnitaryPseudoperfect 25935 :=
  witness [3, 15, 195, 455, 665, 741, 1235, 1365, 1729, 1995, 3705, 5187, 8645] (by decide) (by decide) (by decide) (by decide)

private theorem case26565 : IsUnitaryPseudoperfect 26565 :=
  witness [1, 11, 35, 385, 759, 805, 1155, 1265, 1771, 2415, 3795, 5313, 8855] (by decide) (by decide) (by decide) (by decide)

private theorem case31395 : IsUnitaryPseudoperfect 31395 :=
  witness [1, 3, 39, 115, 455, 483, 805, 897, 1365, 1495, 2093, 2415, 4485, 6279, 10465] (by decide) (by decide) (by decide) (by decide)

private theorem case33495 : IsUnitaryPseudoperfect 33495 :=
  witness [1, 5, 231, 609, 957, 1015, 1155, 1595, 2233, 3045, 4785, 6699, 11165] (by decide) (by decide) (by decide) (by decide)

private theorem case33915 : IsUnitaryPseudoperfect 33915 :=
  witness [1, 17, 323, 357, 399, 595, 665, 969, 1615, 1785, 1995, 2261, 4845, 6783, 11305] (by decide) (by decide) (by decide) (by decide)

private theorem case35805 : IsUnitaryPseudoperfect 35805 :=
  witness [1, 3, 5, 93, 231, 651, 1023, 1085, 1155, 1705, 2387, 3255, 5115, 7161, 11935] (by decide) (by decide) (by decide) (by decide)

private theorem case39585 : IsUnitaryPseudoperfect 39585 :=
  witness [1, 35, 203, 435, 455, 609, 1015, 1131, 1365, 1885, 2639, 3045, 5655, 7917, 13195] (by decide) (by decide) (by decide) (by decide)

private theorem case41055 : IsUnitaryPseudoperfect 41055 :=
  witness [7, 85, 161, 345, 357, 391, 483, 595, 805, 1173, 1785, 1955, 2415, 2737, 5865, 8211, 13685] (by decide) (by decide) (by decide) (by decide)

private theorem case42315 : IsUnitaryPseudoperfect 42315 :=
  witness [3, 105, 273, 455, 465, 651, 1085, 1209, 1365, 2015, 2821, 3255, 6045, 8463, 14105] (by decide) (by decide) (by decide) (by decide)

private theorem case42735 : IsUnitaryPseudoperfect 42735 :=
  witness [11, 55, 555, 777, 1155, 1221, 1295, 2035, 2849, 3885, 6105, 8547, 14245] (by decide) (by decide) (by decide) (by decide)

private theorem case45885 : IsUnitaryPseudoperfect 45885 :=
  witness [1, 7, 57, 115, 133, 161, 285, 345, 399, 437, 483, 665, 805, 1311, 1995, 2185, 2415, 3059, 6555, 9177, 15295] (by decide) (by decide) (by decide) (by decide)

private theorem case47355 : IsUnitaryPseudoperfect 47355 :=
  witness [33, 165, 615, 861, 1155, 1353, 1435, 2255, 3157, 4305, 6765, 9471, 15785] (by decide) (by decide) (by decide) (by decide)

private theorem case49665 : IsUnitaryPseudoperfect 49665 :=
  witness [33, 231, 645, 903, 1155, 1419, 1505, 2365, 3311, 4515, 7095, 9933, 16555] (by decide) (by decide) (by decide) (by decide)

private theorem case50505 : IsUnitaryPseudoperfect 50505 :=
  witness [1, 13, 39, 273, 455, 481, 555, 777, 1295, 1365, 1443, 2405, 3367, 3885, 7215, 10101, 16835] (by decide) (by decide) (by decide) (by decide)

private theorem case51765 : IsUnitaryPseudoperfect 51765 :=
  witness [5, 29, 85, 87, 105, 119, 145, 203, 255, 357, 435, 493, 595, 609, 1015, 1479, 1785, 2465, 3045, 3451, 7395, 10353, 17255] (by decide) (by decide) (by decide) (by decide)

private theorem case54285 : IsUnitaryPseudoperfect 54285 :=
  witness [11, 385, 705, 987, 1155, 1551, 1645, 2585, 3619, 4935, 7755, 10857, 18095] (by decide) (by decide) (by decide) (by decide)

private theorem case55965 : IsUnitaryPseudoperfect 55965 :=
  witness [1, 65, 205, 287, 455, 533, 615, 861, 1365, 1435, 1599, 2665, 3731, 4305, 7995, 11193, 18655] (by decide) (by decide) (by decide) (by decide)

private theorem case58695 : IsUnitaryPseudoperfect 58695 :=
  witness [1, 3, 5, 91, 273, 301, 455, 559, 645, 903, 1365, 1505, 1677, 2795, 3913, 4515, 8385, 11739, 19565] (by decide) (by decide) (by decide) (by decide)

private theorem case61215 : IsUnitaryPseudoperfect 61215 :=
  witness [11, 583, 795, 1113, 1155, 1749, 1855, 2915, 4081, 5565, 8745, 12243, 20405] (by decide) (by decide) (by decide) (by decide)

private theorem case64155 : IsUnitaryPseudoperfect 64155 :=
  witness [1, 3, 65, 235, 273, 329, 455, 611, 705, 987, 1365, 1645, 1833, 3055, 4277, 4935, 9165, 12831, 21385] (by decide) (by decide) (by decide) (by decide)

private theorem case68145 : IsUnitaryPseudoperfect 68145 :=
  witness [3, 35, 105, 649, 885, 1155, 1239, 1947, 2065, 3245, 4543, 6195, 9735, 13629, 22715] (by decide) (by decide) (by decide) (by decide)

private theorem case70455 : IsUnitaryPseudoperfect 70455 :=
  witness [1, 3, 183, 671, 915, 1155, 1281, 2013, 2135, 3355, 4697, 6405, 10065, 14091, 23485] (by decide) (by decide) (by decide) (by decide)

private theorem case72345 : IsUnitaryPseudoperfect 72345 :=
  witness [1, 5, 39, 105, 195, 265, 273, 371, 455, 689, 795, 1113, 1365, 1855, 2067, 3445, 4823, 5565, 10335, 14469, 24115] (by decide) (by decide) (by decide) (by decide)

private theorem case77385 : IsUnitaryPseudoperfect 77385 :=
  witness [11, 77, 231, 737, 1005, 1155, 1407, 2211, 2345, 3685, 5159, 7035, 11055, 15477, 25795] (by decide) (by decide) (by decide) (by decide)

private theorem case80535 : IsUnitaryPseudoperfect 80535 :=
  witness [1, 13, 39, 91, 105, 177, 195, 273, 295, 413, 455, 767, 885, 1239, 1365, 2065, 2301, 3835, 5369, 6195, 11505, 16107, 26845] (by decide) (by decide) (by decide) (by decide)

private theorem case82005 : IsUnitaryPseudoperfect 82005 :=
  witness [1, 21, 385, 781, 1065, 1155, 1491, 2343, 2485, 3905, 5467, 7455, 11715, 16401, 27335] (by decide) (by decide) (by decide) (by decide)

private theorem case83265 : IsUnitaryPseudoperfect 83265 :=
  witness [13, 61, 65, 91, 105, 183, 195, 273, 305, 427, 455, 793, 915, 1281, 1365, 2135, 2379, 3965, 5551, 6405, 11895, 16653, 27755] (by decide) (by decide) (by decide) (by decide)

private theorem case84315 : IsUnitaryPseudoperfect 84315 :=
  witness [11, 55, 385, 803, 1095, 1155, 1533, 2409, 2555, 4015, 5621, 7665, 12045, 16863, 28105] (by decide) (by decide) (by decide) (by decide)

private theorem case91245 : IsUnitaryPseudoperfect 91245 :=
  witness [1, 3, 5, 21, 553, 869, 1155, 1185, 1659, 2607, 2765, 4345, 6083, 8295, 13035, 18249, 30415] (by decide) (by decide) (by decide) (by decide)

private theorem case95865 : IsUnitaryPseudoperfect 95865 :=
  witness [7, 83, 581, 913, 1155, 1245, 1743, 2739, 2905, 4565, 6391, 8715, 13695, 19173, 31955] (by decide) (by decide) (by decide) (by decide)

private theorem case102795 : IsUnitaryPseudoperfect 102795 :=
  witness [15, 165, 623, 979, 1155, 1335, 1869, 2937, 3115, 4895, 6853, 9345, 14685, 20559, 34265] (by decide) (by decide) (by decide) (by decide)

private theorem case112035 : IsUnitaryPseudoperfect 112035 :=
  witness [1, 3, 5, 291, 679, 1067, 1155, 1455, 2037, 3201, 3395, 5335, 7469, 10185, 16005, 22407, 37345] (by decide) (by decide) (by decide) (by decide)

private theorem case116655 : IsUnitaryPseudoperfect 116655 :=
  witness [1, 21, 35, 303, 707, 1111, 1155, 1515, 2121, 3333, 3535, 5555, 7777, 10605, 16665, 23331, 38885] (by decide) (by decide) (by decide) (by decide)

private theorem case118965 : IsUnitaryPseudoperfect 118965 :=
  witness [5, 385, 721, 1133, 1155, 1545, 2163, 3399, 3605, 5665, 7931, 10815, 16995, 23793, 39655] (by decide) (by decide) (by decide) (by decide)

private theorem case123585 : IsUnitaryPseudoperfect 123585 :=
  witness [3, 7, 55, 385, 749, 1155, 1177, 1605, 2247, 3531, 3745, 5885, 8239, 11235, 17655, 24717, 41195] (by decide) (by decide) (by decide) (by decide)

private theorem case125895 : IsUnitaryPseudoperfect 125895 :=
  witness [3, 15, 77, 385, 763, 1155, 1199, 1635, 2289, 3597, 3815, 5995, 8393, 11445, 17985, 25179, 41965] (by decide) (by decide) (by decide) (by decide)

private theorem case130515 : IsUnitaryPseudoperfect 130515 :=
  witness [7, 35, 113, 385, 791, 1155, 1243, 1695, 2373, 3729, 3955, 6215, 8701, 11865, 18645, 26103, 43505] (by decide) (by decide) (by decide) (by decide)

private theorem case146685 : IsUnitaryPseudoperfect 146685 :=
  witness [3, 7, 105, 635, 889, 1155, 1397, 1905, 2667, 4191, 4445, 6985, 9779, 13335, 20955, 29337, 48895] (by decide) (by decide) (by decide) (by decide)

private theorem case151305 : IsUnitaryPseudoperfect 151305 :=
  witness [3, 21, 131, 655, 917, 1155, 1441, 1965, 2751, 4323, 4585, 7205, 10087, 13755, 21615, 30261, 50435] (by decide) (by decide) (by decide) (by decide)

private theorem case158235 : IsUnitaryPseudoperfect 158235 :=
  witness [15, 35, 165, 685, 959, 1155, 1507, 2055, 2877, 4521, 4795, 7535, 10549, 14385, 22605, 31647, 52745] (by decide) (by decide) (by decide) (by decide)

private theorem case160545 : IsUnitaryPseudoperfect 160545 :=
  witness [1, 3, 231, 695, 973, 1155, 1529, 2085, 2919, 4587, 4865, 7645, 10703, 14595, 22935, 32109, 53515] (by decide) (by decide) (by decide) (by decide)

private theorem case172095 : IsUnitaryPseudoperfect 172095 :=
  witness [1, 5, 21, 77, 231, 745, 1043, 1155, 1639, 2235, 3129, 4917, 5215, 8195, 11473, 15645, 24585, 34419, 57365] (by decide) (by decide) (by decide) (by decide)

private theorem case174405 : IsUnitaryPseudoperfect 174405 :=
  witness [1, 3, 15, 105, 231, 755, 1057, 1155, 1661, 2265, 3171, 4983, 5285, 8305, 11627, 15855, 24915, 34881, 58135] (by decide) (by decide) (by decide) (by decide)

private theorem case181335 : IsUnitaryPseudoperfect 181335 :=
  witness [1, 3, 5, 21, 385, 785, 1099, 1155, 1727, 2355, 3297, 5181, 5495, 8635, 12089, 16485, 25905, 36267, 60445] (by decide) (by decide) (by decide) (by decide)

private theorem case188265 : IsUnitaryPseudoperfect 188265 :=
  witness [1, 5, 7, 77, 385, 815, 1141, 1155, 1793, 2445, 3423, 5379, 5705, 8965, 12551, 17115, 26895, 37653, 62755] (by decide) (by decide) (by decide) (by decide)

private theorem case192885 : IsUnitaryPseudoperfect 192885 :=
  witness [3, 11, 501, 835, 1155, 1169, 1837, 2505, 3507, 5511, 5845, 9185, 12859, 17535, 27555, 38577, 64295] (by decide) (by decide) (by decide) (by decide)

private theorem case195195 : IsUnitaryPseudoperfect 195195 :=
  witness [7, 21, 507, 845, 1155, 1183, 1859, 2535, 3549, 5577, 5915, 9295, 13013, 17745, 27885, 39039, 65065] (by decide) (by decide) (by decide) (by decide)

private theorem case199815 : IsUnitaryPseudoperfect 199815 :=
  witness [1, 55, 519, 865, 1155, 1211, 1903, 2595, 3633, 5709, 6055, 9515, 13321, 18165, 28545, 39963, 66605] (by decide) (by decide) (by decide) (by decide)

private theorem case206745 : IsUnitaryPseudoperfect 206745 :=
  witness [21, 77, 537, 895, 1155, 1253, 1969, 2685, 3759, 5907, 6265, 9845, 13783, 18795, 29535, 41349, 68915] (by decide) (by decide) (by decide) (by decide)

private theorem case209055 : IsUnitaryPseudoperfect 209055 :=
  witness [7, 105, 543, 905, 1155, 1267, 1991, 2715, 3801, 5973, 6335, 9955, 13937, 19005, 29865, 41811, 69685] (by decide) (by decide) (by decide) (by decide)

private theorem case220605 : IsUnitaryPseudoperfect 220605 :=
  witness [1, 5, 11, 165, 573, 955, 1155, 1337, 2101, 2865, 4011, 6303, 6685, 10505, 14707, 20055, 31515, 44121, 73535] (by decide) (by decide) (by decide) (by decide)

private theorem case222915 : IsUnitaryPseudoperfect 222915 :=
  witness [3, 193, 579, 965, 1155, 1351, 2123, 2895, 4053, 6369, 6755, 10615, 14861, 20265, 31845, 44583, 74305] (by decide) (by decide) (by decide) (by decide)

private theorem case227535 : IsUnitaryPseudoperfect 227535 :=
  witness [1, 5, 21, 197, 591, 985, 1155, 1379, 2167, 2955, 4137, 6501, 6895, 10835, 15169, 20685, 32505, 45507, 75845] (by decide) (by decide) (by decide) (by decide)

private theorem case229845 : IsUnitaryPseudoperfect 229845 :=
  witness [7, 231, 597, 995, 1155, 1393, 2189, 2985, 4179, 6567, 6965, 10945, 15323, 20895, 32835, 45969, 76615] (by decide) (by decide) (by decide) (by decide)

private theorem case243705 : IsUnitaryPseudoperfect 243705 :=
  witness [3, 11, 77, 231, 633, 1055, 1155, 1477, 2321, 3165, 4431, 6963, 7385, 11605, 16247, 22155, 34815, 48741, 81235] (by decide) (by decide) (by decide) (by decide)

private theorem case255255 : IsUnitaryPseudoperfect 255255 :=
  witness [7, 385, 663, 1105, 1155, 1547, 2431, 3315, 4641, 7293, 7735, 12155, 17017, 23205, 36465, 51051, 85085] (by decide) (by decide) (by decide) (by decide)

private theorem case257565 : IsUnitaryPseudoperfect 257565 :=
  witness [21, 385, 669, 1115, 1155, 1561, 2453, 3345, 4683, 7359, 7805, 12265, 17171, 23415, 36795, 51513, 85855] (by decide) (by decide) (by decide) (by decide)

private theorem case262185 : IsUnitaryPseudoperfect 262185 :=
  witness [3, 11, 35, 385, 681, 1135, 1155, 1589, 2497, 3405, 4767, 7491, 7945, 12485, 17479, 23835, 37455, 52437, 87395] (by decide) (by decide) (by decide) (by decide)

private theorem case264495 : IsUnitaryPseudoperfect 264495 :=
  witness [1, 7, 55, 385, 687, 1145, 1155, 1603, 2519, 3435, 4809, 7557, 8015, 12595, 17633, 24045, 37785, 52899, 88165] (by decide) (by decide) (by decide) (by decide)

private theorem case269115 : IsUnitaryPseudoperfect 269115 :=
  witness [3, 11, 77, 385, 699, 1155, 1165, 1631, 2563, 3495, 4893, 7689, 8155, 12815, 17941, 24465, 38445, 53823, 89705] (by decide) (by decide) (by decide) (by decide)

private theorem case276045 : IsUnitaryPseudoperfect 276045 :=
  witness [7, 21, 105, 385, 717, 1155, 1195, 1673, 2629, 3585, 5019, 7887, 8365, 13145, 18403, 25095, 39435, 55209, 92015] (by decide) (by decide) (by decide) (by decide)

private theorem case278355 : IsUnitaryPseudoperfect 278355 :=
  witness [7, 35, 105, 385, 723, 1155, 1205, 1687, 2651, 3615, 5061, 7953, 8435, 13255, 18557, 25305, 39765, 55671, 92785] (by decide) (by decide) (by decide) (by decide)

private theorem case285285 : IsUnitaryPseudoperfect 285285 :=
  witness [3, 21, 165, 385, 741, 1155, 1235, 1729, 2717, 3705, 5187, 8151, 8645, 13585, 19019, 25935, 40755, 57057, 95095] (by decide) (by decide) (by decide) (by decide)

private theorem case289905 : IsUnitaryPseudoperfect 289905 :=
  witness [1, 5, 11, 35, 165, 385, 753, 1155, 1255, 1757, 2761, 3765, 5271, 8283, 8785, 13805, 19327, 26355, 41415, 57981, 96635] (by decide) (by decide) (by decide) (by decide)

private theorem case296835 : IsUnitaryPseudoperfect 296835 :=
  witness [7, 21, 231, 385, 771, 1155, 1285, 1799, 2827, 3855, 5397, 8481, 8995, 14135, 19789, 26985, 42405, 59367, 98945] (by decide) (by decide) (by decide) (by decide)

private theorem case303765 : IsUnitaryPseudoperfect 303765 :=
  witness [3, 35, 263, 385, 789, 1155, 1315, 1841, 2893, 3945, 5523, 8679, 9205, 14465, 20251, 27615, 43395, 60753, 101255] (by decide) (by decide) (by decide) (by decide)

private theorem case310695 : IsUnitaryPseudoperfect 310695 :=
  witness [1, 3, 15, 55, 269, 385, 807, 1155, 1345, 1883, 2959, 4035, 5649, 8877, 9415, 14795, 20713, 28245, 44385, 62139, 103565] (by decide) (by decide) (by decide) (by decide)

private theorem case313005 : IsUnitaryPseudoperfect 313005 :=
  witness [1, 3, 5, 77, 271, 385, 813, 1155, 1355, 1897, 2981, 4065, 5691, 8943, 9485, 14905, 20867, 28455, 44715, 62601, 104335] (by decide) (by decide) (by decide) (by decide)

private theorem case319935 : IsUnitaryPseudoperfect 319935 :=
  witness [1, 5, 11, 105, 277, 385, 831, 1155, 1385, 1939, 3047, 4155, 5817, 9141, 9695, 15235, 21329, 29085, 45705, 63987, 106645] (by decide) (by decide) (by decide) (by decide)

private theorem case324555 : IsUnitaryPseudoperfect 324555 :=
  witness [1, 5, 35, 105, 281, 385, 843, 1155, 1405, 1967, 3091, 4215, 5901, 9273, 9835, 15455, 21637, 29505, 46365, 64911, 108185] (by decide) (by decide) (by decide) (by decide)

private theorem case326865 : IsUnitaryPseudoperfect 326865 :=
  witness [3, 15, 35, 105, 283, 385, 849, 1155, 1415, 1981, 3113, 4245, 5943, 9339, 9905, 15565, 21791, 29715, 46695, 65373, 108955] (by decide) (by decide) (by decide) (by decide)

private theorem case333795 : IsUnitaryPseudoperfect 333795 :=
  witness [1, 7, 21, 165, 289, 385, 867, 1155, 1445, 2023, 3179, 4335, 6069, 9537, 10115, 15895, 22253, 30345, 47685, 66759, 111265] (by decide) (by decide) (by decide) (by decide)

private theorem case338415 : IsUnitaryPseudoperfect 338415 :=
  witness [3, 15, 35, 165, 293, 385, 879, 1155, 1465, 2051, 3223, 4395, 6153, 9669, 10255, 16115, 22561, 30765, 48345, 67683, 112805] (by decide) (by decide) (by decide) (by decide)

private theorem case345345 : IsUnitaryPseudoperfect 345345 :=
  witness [1, 7, 15, 231, 299, 385, 897, 1155, 1495, 2093, 3289, 4485, 6279, 9867, 10465, 16445, 23023, 31395, 49335, 69069, 115115] (by decide) (by decide) (by decide) (by decide)

private theorem case354585 : IsUnitaryPseudoperfect 354585 :=
  witness [1, 15, 55, 231, 307, 385, 921, 1155, 1535, 2149, 3377, 4605, 6447, 10131, 10745, 16885, 23639, 32235, 50655, 70917, 118195] (by decide) (by decide) (by decide) (by decide)

private theorem case359205 : IsUnitaryPseudoperfect 359205 :=
  witness [3, 15, 77, 231, 311, 385, 933, 1155, 1555, 2177, 3421, 4665, 6531, 10263, 10885, 17105, 23947, 32655, 51315, 71841, 119735] (by decide) (by decide) (by decide) (by decide)

private theorem case361515 : IsUnitaryPseudoperfect 361515 :=
  witness [1, 3, 5, 21, 77, 231, 313, 385, 939, 1155, 1565, 2191, 3443, 4695, 6573, 10329, 10955, 17215, 24101, 32865, 51645, 72303, 120505] (by decide) (by decide) (by decide) (by decide)

private theorem case366135 : IsUnitaryPseudoperfect 366135 :=
  witness [5, 21, 105, 231, 317, 385, 951, 1155, 1585, 2219, 3487, 4755, 6657, 10461, 11095, 17435, 24409, 33285, 52305, 73227, 122045] (by decide) (by decide) (by decide) (by decide)

private theorem case373065 : IsUnitaryPseudoperfect 373065 :=
  witness [7, 55, 105, 231, 323, 385, 969, 1155, 1615, 2261, 3553, 4845, 6783, 10659, 11305, 17765, 24871, 33915, 53295, 74613, 124355] (by decide) (by decide) (by decide) (by decide)

private theorem case382305 : IsUnitaryPseudoperfect 382305 :=
  witness [15, 35, 165, 231, 331, 385, 993, 1155, 1655, 2317, 3641, 4965, 6951, 10923, 11585, 18205, 25487, 34755, 54615, 76461, 127435] (by decide) (by decide) (by decide) (by decide)

private theorem case389235 : IsUnitaryPseudoperfect 389235 :=
  witness [1, 3, 5, 77, 165, 231, 337, 385, 1011, 1155, 1685, 2359, 3707, 5055, 7077, 11121, 11795, 18535, 25949, 35385, 55605, 77847, 129745] (by decide) (by decide) (by decide) (by decide)

private theorem case400785 : IsUnitaryPseudoperfect 400785 :=
  witness [1, 5, 35, 105, 165, 231, 347, 385, 1041, 1155, 1735, 2429, 3817, 5205, 7287, 11451, 12145, 19085, 26719, 36435, 57255, 80157, 133595] (by decide) (by decide) (by decide) (by decide)

private theorem case403095 : IsUnitaryPseudoperfect 403095 :=
  witness [3, 15, 35, 105, 165, 231, 349, 385, 1047, 1155, 1745, 2443, 3839, 5235, 7329, 11517, 12215, 19195, 26873, 36645, 57585, 80619, 134365] (by decide) (by decide) (by decide) (by decide)

private theorem case407715 : IsUnitaryPseudoperfect 407715 :=
  witness [77, 105, 165, 231, 353, 385, 1059, 1155, 1765, 2471, 3883, 5295, 7413, 11649, 12355, 19415, 27181, 37065, 58245, 81543, 135905] (by decide) (by decide) (by decide) (by decide)

private theorem case414645 : IsUnitaryPseudoperfect 414645 :=
  witness [1, 35, 77, 105, 165, 231, 359, 385, 1077, 1155, 1795, 2513, 3949, 5385, 7539, 11847, 12565, 19745, 27643, 37695, 59235, 82929, 138215] (by decide) (by decide) (by decide) (by decide)

private theorem case416955 : IsUnitaryPseudoperfect 416955 :=
  witness [1, 5, 7, 35, 77, 105, 165, 231, 361, 385, 1083, 1155, 1805, 2527, 3971, 5415, 7581, 11913, 12635, 19855, 27797, 37905, 59565, 83391, 138985] (by decide) (by decide) (by decide) (by decide)

private theorem case423885 : IsUnitaryPseudoperfect 423885 :=
  witness [1, 7, 21, 55, 77, 105, 165, 231, 367, 385, 1101, 1155, 1835, 2569, 4037, 5505, 7707, 12111, 12845, 20185, 28259, 38535, 60555, 84777, 141295] (by decide) (by decide) (by decide) (by decide)

private theorem case430815 : IsUnitaryPseudoperfect 430815 :=
  witness [1, 3, 5, 21, 35, 55, 77, 105, 165, 231, 373, 385, 1119, 1155, 1865, 2611, 4103, 5595, 7833, 12309, 13055, 20515, 28721, 39165, 61545, 86163, 143605] (by decide) (by decide) (by decide) (by decide)

private theorem case435435 : IsUnitaryPseudoperfect 435435 :=
  witness [21, 33, 35, 55, 77, 105, 165, 231, 377, 385, 1131, 1155, 1885, 2639, 4147, 5655, 7917, 12441, 13195, 20735, 29029, 39585, 62205, 87087, 145145] (by decide) (by decide) (by decide) (by decide)

private theorem case437745 : IsUnitaryPseudoperfect 437745 :=
  witness [1, 11, 21, 33, 35, 55, 77, 105, 165, 231, 379, 385, 1137, 1155, 1895, 2653, 4169, 5685, 7959, 12507, 13265, 20845, 29183, 39795, 62535, 87549, 145915] (by decide) (by decide) (by decide) (by decide)

private theorem case442365 : IsUnitaryPseudoperfect 442365 :=
  witness [3, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 383, 385, 1149, 1155, 1915, 2681, 4213, 5745, 8043, 12639, 13405, 21065, 29491, 40215, 63195, 88473, 147455] (by decide) (by decide) (by decide) (by decide)



theorem five_witnesses {n : ℕ} (h : n ∈ ([15015, 19635, 21945, 23205, 25935, 26565, 31395, 33495, 33915, 35805, 39585, 41055, 42315, 42735, 45885, 47355, 49665, 50505, 51765, 54285, 55965, 58695, 61215, 64155, 68145, 70455, 72345, 77385, 80535, 82005, 83265, 84315, 91245, 95865, 102795, 112035, 116655, 118965, 123585, 125895, 130515, 146685, 151305, 158235, 160545, 172095, 174405, 181335, 188265, 192885, 195195, 199815, 206745, 209055, 220605, 222915, 227535, 229845, 243705, 255255, 257565, 262185, 264495, 269115, 276045, 278355, 285285, 289905, 296835, 303765, 310695, 313005, 319935, 324555, 326865, 333795, 338415, 345345, 354585, 359205, 361515, 366135, 373065, 382305, 389235, 400785, 403095, 407715, 414645, 416955, 423885, 430815, 435435, 437745, 442365] : List ℕ)) : IsUnitaryPseudoperfect n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case15015
  · exact case19635
  · exact case21945
  · exact case23205
  · exact case25935
  · exact case26565
  · exact case31395
  · exact case33495
  · exact case33915
  · exact case35805
  · exact case39585
  · exact case41055
  · exact case42315
  · exact case42735
  · exact case45885
  · exact case47355
  · exact case49665
  · exact case50505
  · exact case51765
  · exact case54285
  · exact case55965
  · exact case58695
  · exact case61215
  · exact case64155
  · exact case68145
  · exact case70455
  · exact case72345
  · exact case77385
  · exact case80535
  · exact case82005
  · exact case83265
  · exact case84315
  · exact case91245
  · exact case95865
  · exact case102795
  · exact case112035
  · exact case116655
  · exact case118965
  · exact case123585
  · exact case125895
  · exact case130515
  · exact case146685
  · exact case151305
  · exact case158235
  · exact case160545
  · exact case172095
  · exact case174405
  · exact case181335
  · exact case188265
  · exact case192885
  · exact case195195
  · exact case199815
  · exact case206745
  · exact case209055
  · exact case220605
  · exact case222915
  · exact case227535
  · exact case229845
  · exact case243705
  · exact case255255
  · exact case257565
  · exact case262185
  · exact case264495
  · exact case269115
  · exact case276045
  · exact case278355
  · exact case285285
  · exact case289905
  · exact case296835
  · exact case303765
  · exact case310695
  · exact case313005
  · exact case319935
  · exact case324555
  · exact case326865
  · exact case333795
  · exact case338415
  · exact case345345
  · exact case354585
  · exact case359205
  · exact case361515
  · exact case366135
  · exact case373065
  · exact case382305
  · exact case389235
  · exact case400785
  · exact case403095
  · exact case407715
  · exact case414645
  · exact case416955
  · exact case423885
  · exact case430815
  · exact case435435
  · exact case437745
  · exact case442365



theorem four_block_ratio (a b c d : ℕ)
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 11 ≤ d) :
    1155*((a+1)*(b+1)*(c+1)*(d+1)) ≤ 2304*(a*b*c*d) := by
  calc
    _ = (3*(a+1))*(5*(b+1))*(7*(c+1))*(11*(d+1)) := by ring
    _ ≤ (4*a)*(6*b)*(8*c)*(12*d) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    _ = _ := by ring

theorem four_block_bound (a b c d : ℕ)
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 11 ≤ d) :
    (a+1)*(b+1)*(c+1)*(d+1) < 2*a*b*c*d := by
  have bound := four_block_ratio a b c d ha hb hc hd
  have pos : 0 < a*b*c*d := by positivity
  rw [show 2*a*b*c*d = 2*(a*b*c*d) by ring]
  omega

theorem fifth_block_lt (a b c d e : ℕ)
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hc : 7 ≤ c) (hd : 11 ≤ d)
    (abundant : 2*(a*b*c*d)*e < (a+1)*(b+1)*(c+1)*(d+1)*(e+1)) :
    e < 384 := by
  have scaled := Nat.mul_le_mul_right (e+1) (four_block_ratio a b c d ha hb hc hd)
  have strict := Nat.mul_lt_mul_of_pos_left abundant (by decide : 0 < 1155)
  by_contra! he
  have lower := Nat.mul_le_mul_left (a*b*c*d) he
  nlinarith only [scaled, strict, lower]


private theorem ratio_bound {a b c d e A B C D E : ℕ}
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hd : D ≤ d) (he : E ≤ e)
    (pos : 0 < A*B*C*D*E)
    (base : (A+1)*(B+1)*(C+1)*(D+1)*(E+1) ≤ 2*(A*B*C*D*E)) :
    (a+1)*(b+1)*(c+1)*(d+1)*(e+1) ≤ 2*(a*b*c*d)*e := by
  have one {x X : ℕ} (h : X ≤ x) : X*(x+1) ≤ (X+1)*x := by nlinarith only [h]
  have envelope := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (one ha) (one hb)) (one hc)) (one hd)) (one he)
  have cap := Nat.mul_le_mul_right (a*b*c*d*e) base
  by_contra! gt
  have strict := Nat.mul_lt_mul_of_pos_right gt pos
  nlinarith only [envelope, cap, strict]

set_option maxRecDepth 8000 in
private theorem row11 : ∀ i : Fin 384, (i.val % 2 = 1 ∧ 11 < i.val ∧ (105*11).Coprime i.val ∧ 210*11*i.val < 192*(11+1)*(i.val+1)) →
    105*11*i.val ∈ ([15015, 19635, 21945, 23205, 25935, 26565, 31395, 33495, 33915, 35805, 39585, 41055, 42315, 42735, 45885, 47355, 49665, 50505, 51765, 54285, 55965, 58695, 61215, 64155, 68145, 70455, 72345, 77385, 80535, 82005, 83265, 84315, 91245, 95865, 102795, 112035, 116655, 118965, 123585, 125895, 130515, 146685, 151305, 158235, 160545, 172095, 174405, 181335, 188265, 192885, 195195, 199815, 206745, 209055, 220605, 222915, 227535, 229845, 243705, 255255, 257565, 262185, 264495, 269115, 276045, 278355, 285285, 289905, 296835, 303765, 310695, 313005, 319935, 324555, 326865, 333795, 338415, 345345, 354585, 359205, 361515, 366135, 373065, 382305, 389235, 400785, 403095, 407715, 414645, 416955, 423885, 430815, 435435, 437745, 442365] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem row13 : ∀ i : Fin 384, (i.val % 2 = 1 ∧ 13 < i.val ∧ (105*13).Coprime i.val ∧ 210*13*i.val < 192*(13+1)*(i.val+1)) →
    105*13*i.val ∈ ([15015, 19635, 21945, 23205, 25935, 26565, 31395, 33495, 33915, 35805, 39585, 41055, 42315, 42735, 45885, 47355, 49665, 50505, 51765, 54285, 55965, 58695, 61215, 64155, 68145, 70455, 72345, 77385, 80535, 82005, 83265, 84315, 91245, 95865, 102795, 112035, 116655, 118965, 123585, 125895, 130515, 146685, 151305, 158235, 160545, 172095, 174405, 181335, 188265, 192885, 195195, 199815, 206745, 209055, 220605, 222915, 227535, 229845, 243705, 255255, 257565, 262185, 264495, 269115, 276045, 278355, 285285, 289905, 296835, 303765, 310695, 313005, 319935, 324555, 326865, 333795, 338415, 345345, 354585, 359205, 361515, 366135, 373065, 382305, 389235, 400785, 403095, 407715, 414645, 416955, 423885, 430815, 435435, 437745, 442365] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem row17 : ∀ i : Fin 384, (i.val % 2 = 1 ∧ 17 < i.val ∧ (105*17).Coprime i.val ∧ 210*17*i.val < 192*(17+1)*(i.val+1)) →
    105*17*i.val ∈ ([15015, 19635, 21945, 23205, 25935, 26565, 31395, 33495, 33915, 35805, 39585, 41055, 42315, 42735, 45885, 47355, 49665, 50505, 51765, 54285, 55965, 58695, 61215, 64155, 68145, 70455, 72345, 77385, 80535, 82005, 83265, 84315, 91245, 95865, 102795, 112035, 116655, 118965, 123585, 125895, 130515, 146685, 151305, 158235, 160545, 172095, 174405, 181335, 188265, 192885, 195195, 199815, 206745, 209055, 220605, 222915, 227535, 229845, 243705, 255255, 257565, 262185, 264495, 269115, 276045, 278355, 285285, 289905, 296835, 303765, 310695, 313005, 319935, 324555, 326865, 333795, 338415, 345345, 354585, 359205, 361515, 366135, 373065, 382305, 389235, 400785, 403095, 407715, 414645, 416955, 423885, 430815, 435435, 437745, 442365] : List ℕ) := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem row19 : ∀ i : Fin 384, (i.val % 2 = 1 ∧ 19 < i.val ∧ (105*19).Coprime i.val ∧ 210*19*i.val < 192*(19+1)*(i.val+1)) →
    105*19*i.val ∈ ([15015, 19635, 21945, 23205, 25935, 26565, 31395, 33495, 33915, 35805, 39585, 41055, 42315, 42735, 45885, 47355, 49665, 50505, 51765, 54285, 55965, 58695, 61215, 64155, 68145, 70455, 72345, 77385, 80535, 82005, 83265, 84315, 91245, 95865, 102795, 112035, 116655, 118965, 123585, 125895, 130515, 146685, 151305, 158235, 160545, 172095, 174405, 181335, 188265, 192885, 195195, 199815, 206745, 209055, 220605, 222915, 227535, 229845, 243705, 255255, 257565, 262185, 264495, 269115, 276045, 278355, 285285, 289905, 296835, 303765, 310695, 313005, 319935, 324555, 326865, 333795, 338415, 345345, 354585, 359205, 361515, 366135, 373065, 382305, 389235, 400785, 403095, 407715, 414645, 416955, 423885, 430815, 435435, 437745, 442365] : List ℕ) := by
  decide +kernel


/-- Five increasing odd blocks greater than one, with pairwise coprimality.
The product bound holds for abundant integers whose blocks are full prime powers. -/
theorem five_blocks {a b c d e : ℕ}
    (ha : 1 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (oa : a % 2 = 1) (ob : b % 2 = 1) (oc : c % 2 = 1) (od : d % 2 = 1) (oe : e % 2 = 1)
    (ac : a.Coprime c) (ad : a.Coprime d) (ae : a.Coprime e) (last : (a*b*c*d).Coprime e)
    (abundant : 2*(a*b*c*d)*e < (a+1)*(b+1)*(c+1)*(d+1)*(e+1)) :
    IsUnitaryPseudoperfect (a*b*c*d*e) := by
  have no {A B C D E : ℕ} (u : A ≤ a) (v : B ≤ b) (w : C ≤ c) (x : D ≤ d) (y : E ≤ e)
      (pos : 0 < A*B*C*D*E) (base : (A+1)*(B+1)*(C+1)*(D+1)*(E+1) ≤ 2*(A*B*C*D*E)) :
      False := (Nat.not_le_of_gt abundant) (ratio_bound u v w x y pos base)
  have a3 : a = 3 := by
    by_contra h
    exact no (A:=5) (B:=7) (C:=9) (D:=11) (E:=13) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by decide) (by decide)
  have b5 : b = 5 := by
    by_contra h
    exact no (A:=3) (B:=7) (C:=9) (D:=11) (E:=13) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by decide) (by decide)
  have c9 : c ≠ 9 := by rintro rfl; subst a; exact (by decide : ¬ Nat.Coprime 3 9) ac
  have e15 : e ≠ 15 := by rintro rfl; subst a; exact (by decide : ¬ Nat.Coprime 3 15) ae
  have c7 : c = 7 := by
    by_contra h
    exact no (A:=3) (B:=5) (C:=11) (D:=13) (E:=17) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by decide) (by decide)
  have d9 : d ≠ 9 := by rintro rfl; subst a; exact (by decide : ¬ Nat.Coprime 3 9) ad
  have d15 : d ≠ 15 := by rintro rfl; subst a; exact (by decide : ¬ Nat.Coprime 3 15) ad
  have d21 : d ≠ 21 := by rintro rfl; subst a; exact (by decide : ¬ Nat.Coprime 3 21) ad
  have small : d < 23 := by
    by_contra! big
    exact no (A:=3) (B:=5) (C:=7) (D:=23) (E:=25) (by omega) (by omega) (by omega)
      big (by omega) (by decide) (by decide)
  have cap := fifth_block_lt a b c d e (by omega) (by omega) (by omega) (by omega) abundant
  have four : d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 := by omega
  subst a b c
  apply five_witnesses
  have input : e % 2 = 1 ∧ d < e ∧ (105*d).Coprime e ∧ 210*d*e < 192*(d+1)*(e+1) :=
    ⟨oe, hde, last, by convert abundant using 1; ring⟩
  rcases four with rfl | rfl | rfl | rfl
  · exact row11 ⟨e,cap⟩ input
  · exact row13 ⟨e,cap⟩ input
  · exact row17 ⟨e,cap⟩ input
  · exact row19 ⟨e,cap⟩ input



private theorem complement_excess {n : ℕ} (hn : 0 < n) (ab : IsUnitaryAbundant n)
    {s : Finset ℕ} (sub : s ⊆ (unitaryDivisors n).filter (· < n))
    (total : ∑ d ∈ s, d = usigma n - 2*n) : IsUnitaryPseudoperfect n := by
  let P := (unitaryDivisors n).filter (· < n)
  have mem : n ∈ unitaryDivisors n := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors_self n hn.ne', by simp [Nat.div_self hn]⟩
  have eq : P = (unitaryDivisors n).erase n := by
    ext d
    simp only [P, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hd,lt⟩
      exact ⟨lt.ne,hd⟩
    · rintro ⟨ne,hd⟩
      exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hn
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)) ne⟩
  have sumP : (∑ d ∈ P, d) + n = usigma n := by
    rw [eq]
    exact Finset.sum_erase_add _ id mem
  have split := Finset.sum_sdiff (f := id) (show s ⊆ P from sub)
  change (∑ d ∈ P \ s, d) + (∑ d ∈ s, d) = ∑ d ∈ P, d at split
  refine ⟨P \ s, Finset.sdiff_subset, ?_⟩
  change 2*n < usigma n at ab
  omega

end

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1.H1 := by
  intro factor large n hn odd ab primitive
  by_cases small : n.primeFactors.card ≤ 5
  · obtain ⟨a,b,c,d,e,rfl,ha,hab,hbc,hcd,hde,odds,cop,sigma⟩ := factor n hn odd ab small
    have oddBlocks : a%2=1 ∧ b%2=1 ∧ c%2=1 ∧ d%2=1 ∧ e%2=1 := by
      exact ⟨odds _ (by simp), odds _ (by simp), odds _ (by simp), odds _ (by simp), odds _ (by simp)⟩
    simp [List.pairwise_cons] at cop
    apply five_blocks ha hab hbc hcd hde oddBlocks.1 oddBlocks.2.1 oddBlocks.2.2.1
      oddBlocks.2.2.2.1 oddBlocks.2.2.2.2
    · tauto
    · tauto
    · tauto
    · simp only [Nat.coprime_mul_iff_left]
      tauto
    · unfold IsUnitaryAbundant at ab
      rw [sigma] at ab
      convert ab using 1
      ring
  · obtain ⟨s,sub,total⟩ := large n hn odd ab (by omega) primitive
    exact complement_excess hn ab sub total

end OMA.R_oeis_a064114_R1_H1_R1
