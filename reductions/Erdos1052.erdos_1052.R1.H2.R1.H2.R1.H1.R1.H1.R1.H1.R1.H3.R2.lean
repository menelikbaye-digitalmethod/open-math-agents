import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! # The thick odd-square kernel of a unitary perfect number

At exact valuations 7 through 12, factors of Fermat numbers and their successors force more
kernel primes than can occur in a thick pair. For a pair the order of 2 singles out one large
root; closure of simple primes then excludes exact valuations 13 through 17. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2

namespace KernelBounds

private theorem lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_181 : Nat.Prime 181 := by norm_num

private theorem prime_52673 : Nat.Prime 52673 := by norm_num

private theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas (2 : ZMod 1896229) [(2, 2), (3, 2), (52673, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_52673, by reduce_mod_char; decide⟩

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas (6 : ZMod 18533742247) [(2, 1), (3, 3), (181, 1), (1896229, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_181 | exact prime_1896229, by reduce_mod_char; decide⟩

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas (2 : ZMod 116503103764643) [(2, 1), (7, 1), (449, 1), (18533742247, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_449 | exact prime_18533742247, by reduce_mod_char; decide⟩

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas (3 : ZMod 59649589127497217) [(2, 9), (116503103764643, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_116503103764643, by reduce_mod_char; decide⟩

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_12497 : Nat.Prime 12497 := by norm_num

private theorem prime_2203 : Nat.Prime 2203 := by norm_num

private theorem prime_139 : Nat.Prime 139 := by norm_num

private theorem prime_1783 : Nat.Prime 1783 := by norm_num

private theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas (2 : ZMod 6939437) [(2, 2), (7, 1), (139, 1), (1783, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_139 | exact prime_1783, by reduce_mod_char; decide⟩

private theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas (3 : ZMod 55515497) [(2, 3), (6939437, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_6939437, by reduce_mod_char; decide⟩

private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas (2 : ZMod 733803839347) [(2, 1), (3, 1), (2203, 1), (55515497, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_2203 | exact prime_55515497, by reduce_mod_char; decide⟩

private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas (21 : ZMod 5704689200685129054721) [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_12497 | exact prime_733803839347, by reduce_mod_char; decide⟩

private theorem prime_157 : Nat.Prime 157 := by norm_num

private theorem prime_719 : Nat.Prime 719 := by norm_num

private theorem prime_16747 : Nat.Prime 16747 := by norm_num

private theorem prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas (6 : ZMod 3853149761) [(2, 6), (5, 1), (719, 1), (16747, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_5 | exact prime_719 | exact prime_16747, by reduce_mod_char; decide⟩

private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas (3 : ZMod 1238926361552897) [(2, 11), (157, 1), (3853149761, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_157 | exact prime_3853149761, by reduce_mod_char; decide⟩

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_1789 : Nat.Prime 1789 := by norm_num

private theorem prime_10079 : Nat.Prime 10079 := by norm_num

private theorem prime_9133 : Nat.Prime 9133 := by norm_num

private theorem prime_876769 : Nat.Prime 876769 := by
  apply lucas (7 : ZMod 876769) [(2, 5), (3, 1), (9133, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_9133, by reduce_mod_char; decide⟩

private theorem prime_31618624099079 : Nat.Prime 31618624099079 := by
  apply lucas (17 : ZMod 31618624099079) [(2, 1), (1789, 1), (10079, 1), (876769, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_1789 | exact prime_10079 | exact prime_876769, by reduce_mod_char; decide⟩

private theorem prime_8861 : Nat.Prime 8861 := by norm_num

private theorem prime_223 : Nat.Prime 223 := by norm_num

private theorem prime_1699 : Nat.Prime 1699 := by norm_num

private theorem prime_10608557 : Nat.Prime 10608557 := by
  apply lucas (2 : ZMod 10608557) [(2, 2), (7, 1), (223, 1), (1699, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_223 | exact prime_1699, by reduce_mod_char; decide⟩

private theorem prime_16879 : Nat.Prime 16879 := by norm_num

private theorem prime_199 : Nat.Prime 199 := by norm_num

private theorem prime_100297 : Nat.Prime 100297 := by
  apply lucas (13 : ZMod 100297) [(2, 3), (3, 2), (7, 1), (199, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_199, by reduce_mod_char; decide⟩

private theorem prime_1604753 : Nat.Prime 1604753 := by
  apply lucas (3 : ZMod 1604753) [(2, 4), (100297, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_100297, by reduce_mod_char; decide⟩

private theorem prime_41723579 : Nat.Prime 41723579 := by
  apply lucas (2 : ZMod 41723579) [(2, 1), (13, 1), (1604753, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_13 | exact prime_1604753, by reduce_mod_char; decide⟩

private theorem prime_83447159 : Nat.Prime 83447159 := by
  apply lucas (11 : ZMod 83447159) [(2, 1), (41723579, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_41723579, by reduce_mod_char; decide⟩

private theorem prime_25353082741699 : Nat.Prime 25353082741699 := by
  apply lucas (2 : ZMod 25353082741699) [(2, 1), (3, 2), (16879, 1), (83447159, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_16879 | exact prime_83447159, by reduce_mod_char; decide⟩

private theorem prime_20939 : Nat.Prime 20939 := by norm_num

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_283 : Nat.Prime 283 := by norm_num

private theorem prime_10948139 : Nat.Prime 10948139 := by
  apply lucas (2 : ZMod 10948139) [(2, 1), (23, 1), (29, 2), (283, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_23 | exact prime_29 | exact prime_283, by reduce_mod_char; decide⟩

private theorem prime_6130957841 : Nat.Prime 6130957841 := by
  apply lucas (3 : ZMod 6130957841) [(2, 4), (5, 1), (7, 1), (10948139, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_5 | exact prime_7 | exact prime_10948139, by reduce_mod_char; decide⟩

private theorem prime_220714482277 : Nat.Prime 220714482277 := by
  apply lucas (5 : ZMod 220714482277) [(2, 2), (3, 2), (6130957841, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_6130957841, by reduce_mod_char; decide⟩

private theorem prime_9243081088796207 : Nat.Prime 9243081088796207 := by
  apply lucas (5 : ZMod 9243081088796207) [(2, 1), (20939, 1), (220714482277, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_20939 | exact prime_220714482277, by reduce_mod_char; decide⟩

private theorem prime_1057372046781162536274034354686893329625329 : Nat.Prime 1057372046781162536274034354686893329625329 := by
  apply lucas (11 : ZMod 1057372046781162536274034354686893329625329) [(2, 4), (3, 1), (8861, 1), (10608557, 1), (25353082741699, 1), (9243081088796207, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_8861 | exact prime_10608557 | exact prime_25353082741699 | exact prime_9243081088796207, by reduce_mod_char; decide⟩

private theorem prime_93461639715357977769163558199606896584051237541638188580280321 : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321 := by
  apply lucas (43 : ZMod 93461639715357977769163558199606896584051237541638188580280321) [(2, 11), (3, 1), (5, 1), (7, 1), (13, 1), (31618624099079, 1), (1057372046781162536274034354686893329625329, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7 | exact prime_13 | exact prime_31618624099079 | exact prime_1057372046781162536274034354686893329625329, by reduce_mod_char; decide⟩

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_2424833 : Nat.Prime 2424833 := by
  apply lucas (3 : ZMod 2424833) [(2, 16), (37, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_37, by reduce_mod_char; decide⟩

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_47 : Nat.Prime 47 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_1543 : Nat.Prime 1543 := by norm_num

private theorem prime_82488781 : Nat.Prime 82488781 := by
  apply lucas (2 : ZMod 82488781) [(2, 2), (3, 5), (5, 1), (11, 1), (1543, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_11 | exact prime_1543, by reduce_mod_char; decide⟩

private theorem prime_101 : Nat.Prime 101 := by norm_num

private theorem prime_68659 : Nat.Prime 68659 := by norm_num

private theorem prime_45177623 : Nat.Prime 45177623 := by
  apply lucas (5 : ZMod 45177623) [(2, 1), (7, 1), (47, 1), (68659, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_47 | exact prime_68659, by reduce_mod_char; decide⟩

private theorem prime_1084262953 : Nat.Prime 1084262953 := by
  apply lucas (5 : ZMod 1084262953) [(2, 3), (3, 1), (45177623, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_45177623, by reduce_mod_char; decide⟩

private theorem prime_1143290228161321 : Nat.Prime 1143290228161321 := by
  apply lucas (26 : ZMod 1143290228161321) [(2, 3), (3, 2), (5, 1), (29, 1), (101, 1), (1084262953, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_29 | exact prime_101 | exact prime_1084262953, by reduce_mod_char; decide⟩

private theorem prime_11003 : Nat.Prime 11003 := by norm_num

private theorem prime_594163 : Nat.Prime 594163 := by
  apply lucas (2 : ZMod 594163) [(2, 1), (3, 3), (11003, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_11003, by reduce_mod_char; decide⟩

private theorem prime_11299 : Nat.Prime 11299 := by norm_num

private theorem prime_3943 : Nat.Prime 3943 := by norm_num

private theorem prime_212923 : Nat.Prime 212923 := by
  apply lucas (3 : ZMod 212923) [(2, 1), (3, 3), (3943, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_3943, by reduce_mod_char; decide⟩

private theorem prime_72174509311 : Nat.Prime 72174509311 := by
  apply lucas (3 : ZMod 72174509311) [(2, 1), (3, 1), (5, 1), (11299, 1), (212923, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_11299 | exact prime_212923, by reduce_mod_char; decide⟩

private theorem prime_514601075709020317 : Nat.Prime 514601075709020317 := by
  apply lucas (5 : ZMod 514601075709020317) [(2, 2), (3, 1), (594163, 1), (72174509311, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_594163 | exact prime_72174509311, by reduce_mod_char; decide⟩

private theorem prime_43226490359557706629 : Nat.Prime 43226490359557706629 := by
  apply lucas (6 : ZMod 43226490359557706629) [(2, 2), (3, 1), (7, 1), (514601075709020317, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_514601075709020317, by reduce_mod_char; decide⟩

private theorem prime_7455602825647884208337395736200454918783366342657 : Nat.Prime 7455602825647884208337395736200454918783366342657 := by
  apply lucas (3 : ZMod 7455602825647884208337395736200454918783366342657) [(2, 11), (19, 1), (47, 1), (82488781, 1), (1143290228161321, 1), (43226490359557706629, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_19 | exact prime_47 | exact prime_82488781 | exact prime_1143290228161321 | exact prime_43226490359557706629, by reduce_mod_char; decide⟩

private theorem prime_11131 : Nat.Prime 11131 := by norm_num

private theorem prime_45592577 : Nat.Prime 45592577 := by
  apply lucas (3 : ZMod 45592577) [(2, 12), (11131, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_11131, by reduce_mod_char; decide⟩

private theorem prime_41 : Nat.Prime 41 := by norm_num

private theorem prime_6487031809 : Nat.Prime 6487031809 := by
  apply lucas (7 : ZMod 6487031809) [(2, 14), (3, 2), (29, 1), (37, 1), (41, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_29 | exact prime_37 | exact prime_41, by reduce_mod_char; decide⟩

private theorem prime_319489 : Nat.Prime 319489 := by
  apply lucas (23 : ZMod 319489) [(2, 13), (3, 1), (13, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_13, by reduce_mod_char; decide⟩

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_974849 : Nat.Prime 974849 := by
  apply lucas (3 : ZMod 974849) [(2, 13), (7, 1), (17, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_17, by reduce_mod_char; decide⟩

private theorem prime_373 : Nat.Prime 373 := by norm_num

private theorem prime_67003 : Nat.Prime 67003 := by norm_num

private theorem prime_151 : Nat.Prime 151 := by norm_num

private theorem prime_21563 : Nat.Prime 21563 := by norm_num

private theorem prime_136752547 : Nat.Prime 136752547 := by
  apply lucas (3 : ZMod 136752547) [(2, 1), (3, 1), (7, 1), (151, 1), (21563, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_151 | exact prime_21563, by reduce_mod_char; decide⟩

private theorem prime_167988556341760475137 : Nat.Prime 167988556341760475137 := by
  apply lucas (5 : ZMod 167988556341760475137) [(2, 14), (3, 1), (373, 1), (67003, 1), (136752547, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_373 | exact prime_67003 | exact prime_136752547, by reduce_mod_char; decide⟩

private theorem prime_114689 : Nat.Prime 114689 := by
  apply lucas (3 : ZMod 114689) [(2, 14), (7, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7, by reduce_mod_char; decide⟩

private theorem prime_397 : Nat.Prime 397 := by norm_num

private theorem prime_26017793 : Nat.Prime 26017793 := by
  apply lucas (3 : ZMod 26017793) [(2, 16), (397, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_397, by reduce_mod_char; decide⟩

private theorem prime_63766529 : Nat.Prime 63766529 := by
  apply lucas (13 : ZMod 63766529) [(2, 16), (7, 1), (139, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_139, by reduce_mod_char; decide⟩

private theorem prime_53 : Nat.Prime 53 := by norm_num

private theorem prime_83 : Nat.Prime 83 := by norm_num

private theorem prime_211153 : Nat.Prime 211153 := by
  apply lucas (5 : ZMod 211153) [(2, 4), (3, 1), (53, 1), (83, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_53 | exact prime_83, by reduce_mod_char; decide⟩

private theorem prime_190274191361 : Nat.Prime 190274191361 := by
  apply lucas (3 : ZMod 190274191361) [(2, 14), (5, 1), (11, 1), (211153, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_5 | exact prime_11 | exact prime_211153, by reduce_mod_char; decide⟩

private theorem prime_18451 : Nat.Prime 18451 := by norm_num

private theorem prime_184511 : Nat.Prime 184511 := by
  apply lucas (13 : ZMod 184511) [(2, 1), (5, 1), (18451, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_5 | exact prime_18451, by reduce_mod_char; decide⟩

private theorem prime_369023 : Nat.Prime 369023 := by
  apply lucas (5 : ZMod 369023) [(2, 1), (184511, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_184511, by reduce_mod_char; decide⟩

private theorem prime_29521841 : Nat.Prime 29521841 := by
  apply lucas (3 : ZMod 29521841) [(2, 4), (5, 1), (369023, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_5 | exact prime_369023, by reduce_mod_char; decide⟩

private theorem prime_1256132134125569 : Nat.Prime 1256132134125569 := by
  apply lucas (3 : ZMod 1256132134125569) [(2, 14), (7, 2), (53, 1), (29521841, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_53 | exact prime_29521841, by reduce_mod_char; decide⟩

private theorem prime_103 : Nat.Prime 103 := by norm_num

private theorem prime_1217 : Nat.Prime 1217 := by norm_num

private theorem prime_752107 : Nat.Prime 752107 := by
  apply lucas (2 : ZMod 752107) [(2, 1), (3, 1), (103, 1), (1217, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_103 | exact prime_1217, by reduce_mod_char; decide⟩

private theorem prime_2710954639361 : Nat.Prime 2710954639361 := by
  apply lucas (3 : ZMod 2710954639361) [(2, 16), (5, 1), (11, 1), (752107, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_5 | exact prime_11 | exact prime_752107, by reduce_mod_char; decide⟩

private theorem prime_73 : Nat.Prime 73 := by norm_num

private theorem prime_563 : Nat.Prime 563 := by norm_num

private theorem prime_13903 : Nat.Prime 13903 := by norm_num

private theorem prime_1001017 : Nat.Prime 1001017 := by
  apply lucas (7 : ZMod 1001017) [(2, 3), (3, 2), (13903, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_13903, by reduce_mod_char; decide⟩

private theorem prime_1069660739759 : Nat.Prime 1069660739759 := by
  apply lucas (17 : ZMod 1069660739759) [(2, 1), (13, 1), (73, 1), (563, 1), (1001017, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_13 | exact prime_73 | exact prime_563 | exact prime_1001017, by reduce_mod_char; decide⟩

private theorem prime_2663848877152141313 : Nat.Prime 2663848877152141313 := by
  apply lucas (3 : ZMod 2663848877152141313) [(2, 17), (19, 1), (1069660739759, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_19 | exact prime_1069660739759, by reduce_mod_char; decide⟩

private theorem prime_941 : Nat.Prime 941 := by norm_num

private theorem prime_553309 : Nat.Prime 553309 := by
  apply lucas (6 : ZMod 553309) [(2, 2), (3, 1), (7, 2), (941, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_941, by reduce_mod_char; decide⟩

private theorem prime_9959563 : Nat.Prime 9959563 := by
  apply lucas (2 : ZMod 9959563) [(2, 1), (3, 2), (553309, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_553309, by reduce_mod_char; decide⟩

private theorem prime_1439 : Nat.Prime 1439 := by norm_num

private theorem prime_3463 : Nat.Prime 3463 := by norm_num

private theorem prime_2833 : Nat.Prime 2833 := by norm_num

private theorem prime_1103 : Nat.Prime 1103 := by norm_num

private theorem prime_518411 : Nat.Prime 518411 := by
  apply lucas (2 : ZMod 518411) [(2, 1), (5, 1), (47, 1), (1103, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_5 | exact prime_47 | exact prime_1103, by reduce_mod_char; decide⟩

private theorem prime_2937316727 : Nat.Prime 2937316727 := by
  apply lucas (5 : ZMod 2937316727) [(2, 1), (2833, 1), (518411, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_2833 | exact prime_518411, by reduce_mod_char; decide⟩

private theorem prime_761145015334071629 : Nat.Prime 761145015334071629 := by
  apply lucas (2 : ZMod 761145015334071629) [(2, 2), (13, 1), (1439, 1), (3463, 1), (2937316727, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_13 | exact prime_1439 | exact prime_3463 | exact prime_2937316727, by reduce_mod_char; decide⟩

private theorem prime_107 : Nat.Prime 107 := by norm_num

private theorem prime_293 : Nat.Prime 293 := by norm_num

private theorem prime_188107 : Nat.Prime 188107 := by
  apply lucas (3 : ZMod 188107) [(2, 1), (3, 1), (107, 1), (293, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_107 | exact prime_293, by reduce_mod_char; decide⟩

private theorem prime_127 : Nat.Prime 127 := by norm_num

private theorem prime_50153 : Nat.Prime 50153 := by norm_num

private theorem prime_179 : Nat.Prime 179 := by norm_num

private theorem prime_5227 : Nat.Prime 5227 := by norm_num

private theorem prime_5613799 : Nat.Prime 5613799 := by
  apply lucas (15 : ZMod 5613799) [(2, 1), (3, 1), (179, 1), (5227, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_179 | exact prime_5227, by reduce_mod_char; decide⟩

private theorem prime_643620696810643 : Nat.Prime 643620696810643 := by
  apply lucas (2 : ZMod 643620696810643) [(2, 1), (3, 2), (127, 1), (50153, 1), (5613799, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_127 | exact prime_50153 | exact prime_5613799, by reduce_mod_char; decide⟩

private theorem prime_8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  apply lucas (10 : ZMod 8717008205877092841673) [(2, 3), (3, 2), (188107, 1), (643620696810643, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_188107 | exact prime_643620696810643, by reduce_mod_char; decide⟩

private theorem prime_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  apply lucas (5 : ZMod 116928085873074369829035993834596371340386703423373313) [(2, 16), (3, 3), (9959563, 1), (761145015334071629, 1), (8717008205877092841673, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_9959563 | exact prime_761145015334071629 | exact prime_8717008205877092841673, by reduce_mod_char; decide⟩

private theorem prime_193 : Nat.Prime 193 := by norm_num

private theorem prime_1214251009 : Nat.Prime 1214251009 := by
  apply lucas (7 : ZMod 1214251009) [(2, 21), (3, 1), (193, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_193, by reduce_mod_char; decide⟩

private theorem prime_825753601 : Nat.Prime 825753601 := by
  apply lucas (23 : ZMod 825753601) [(2, 19), (3, 2), (5, 2), (7, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7, by reduce_mod_char; decide⟩

private theorem prime_1571 : Nat.Prime 1571 := by norm_num

private theorem prime_2821517 : Nat.Prime 2821517 := by
  apply lucas (2 : ZMod 2821517) [(2, 2), (449, 1), (1571, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_449 | exact prime_1571, by reduce_mod_char; decide⟩

private theorem prime_31065037602817 : Nat.Prime 31065037602817 := by
  apply lucas (5 : ZMod 31065037602817) [(2, 19), (3, 1), (7, 1), (2821517, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_2821517, by reduce_mod_char; decide⟩

private theorem prime_32363 : Nat.Prime 32363 := by norm_num

private theorem prime_44987 : Nat.Prime 44987 := by norm_num

private theorem prime_131032285291 : Nat.Prime 131032285291 := by
  apply lucas (2 : ZMod 131032285291) [(2, 1), (3, 2), (5, 1), (32363, 1), (44987, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_32363 | exact prime_44987, by reduce_mod_char; decide⟩

private theorem prime_6813678835133 : Nat.Prime 6813678835133 := by
  apply lucas (2 : ZMod 6813678835133) [(2, 2), (13, 1), (131032285291, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_13 | exact prime_131032285291, by reduce_mod_char; decide⟩

private theorem prime_109 : Nat.Prime 109 := by norm_num

private theorem prime_25741 : Nat.Prime 25741 := by norm_num

private theorem prime_11827 : Nat.Prime 11827 := by norm_num

private theorem prime_13695667 : Nat.Prime 13695667 := by
  apply lucas (3 : ZMod 13695667) [(2, 1), (3, 1), (193, 1), (11827, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_193 | exact prime_11827, by reduce_mod_char; decide⟩

private theorem prime_7517 : Nat.Prime 7517 := by norm_num

private theorem prime_2976733 : Nat.Prime 2976733 := by
  apply lucas (13 : ZMod 2976733) [(2, 2), (3, 2), (11, 1), (7517, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_11 | exact prime_7517, by reduce_mod_char; decide⟩

private theorem prime_5209282751 : Nat.Prime 5209282751 := by
  apply lucas (7 : ZMod 5209282751) [(2, 1), (5, 3), (7, 1), (2976733, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_5 | exact prime_7 | exact prime_2976733, by reduce_mod_char; decide⟩

private theorem prime_78068824171447136188657471 : Nat.Prime 78068824171447136188657471 := by
  apply lucas (3 : ZMod 78068824171447136188657471) [(2, 1), (3, 1), (5, 1), (13, 1), (109, 1), (25741, 1), (13695667, 1), (5209282751, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_13 | exact prime_109 | exact prime_25741 | exact prime_13695667 | exact prime_5209282751, by reduce_mod_char; decide⟩

private theorem strictCard {S T : Finset ℕ}
    (sub : T ⊆ S)
    (hS : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hT : ∏ z ∈ T, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) : T.card < S.card := by
  by_contra! hn
  exact hS.not_ge ((Finset.eq_of_subset_of_card_le sub hn) ▸ hT)

private theorem dvdFermat {p c : ℕ} (h : (2 : ZMod p)^c + 1 = 0) : p ∣ 2^c + 1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  exact h

private theorem powResidue {p c t : ℕ} (hp : 1 < p) (h : ((2 : ZMod p)^c)^t = 1) :
    ((2^c : ℕ)^t) % p = 1 := by
  rw [← Nat.mod_eq_of_lt hp, ← ZMod.natCast_eq_natCast_iff']
  push_cast
  exact h

private theorem rootDvd {c a p : ℕ} (he : a = c * (2 * (a / (2*c)) + 1))
    (hd : p ∣ 2^c + 1) : p ∣ 2^a + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^c) 1 (show Odd (2 * (a / (2*c)) + 1) from ⟨_,rfl⟩)
  rw [one_pow, ← pow_mul, ← he] at h
  exact hd.trans h
theorem bound7 {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (ha : a % 256 = 128) : 2 < S.card := by
  have he : a = 128 * (2 * (a / (2*128)) + 1) := by omega
  have d59649589127497217 : 59649589127497217 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m59649589127497217 : 59649589127497217 ∈ S := by
    by_contra hn
    exact (notSimple 59649589127497217 (root 59649589127497217 prime_59649589127497217 (by decide) d59649589127497217 hn) (by decide)).1 (by decide)
  have d5704689200685129054721 : 5704689200685129054721 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m5704689200685129054721 : 5704689200685129054721 ∈ S := by
    by_contra hn
    exact (notSimple 5704689200685129054721 (root 5704689200685129054721 prime_5704689200685129054721 (by decide) d5704689200685129054721 hn) (by decide)).2.2.1 (by decide)
  have sub : ({59649589127497217, 5704689200685129054721} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨m59649589127497217, m5704689200685129054721⟩
  have b := strictCard sub ht (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  rwa [show ({59649589127497217, 5704689200685129054721} : Finset ℕ).card = 2 by decide] at b

theorem bound8 {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (child : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ∣ p+1 → q ∉ S → q ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (ha : a % 512 = 256) : 2 < S.card := by
  have he : a = 256 * (2 * (a / (2*256)) + 1) := by omega
  have d1238926361552897 : 1238926361552897 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m1238926361552897 : 1238926361552897 ∈ S := by
    by_contra hn
    exact (notSimple 1238926361552897 (root 1238926361552897 prime_1238926361552897 (by decide) d1238926361552897 hn) (by decide)).1 (by decide)
  have d93461639715357977769163558199606896584051237541638188580280321 : 93461639715357977769163558199606896584051237541638188580280321 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  by_cases m93461639715357977769163558199606896584051237541638188580280321 : 93461639715357977769163558199606896584051237541638188580280321 ∈ S
  · have sub : ({1238926361552897, 93461639715357977769163558199606896584051237541638188580280321} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨m1238926361552897, m93461639715357977769163558199606896584051237541638188580280321⟩
    have b := strictCard sub ht (by norm_num [Finset.prod_insert, Finset.prod_singleton])
    rwa [show ({1238926361552897, 93461639715357977769163558199606896584051237541638188580280321} : Finset ℕ).card = 2 by decide] at b
  have mc : 93461639715357977769163558199606896584051237541638188580280321 ∈ P := root 93461639715357977769163558199606896584051237541638188580280321 prime_93461639715357977769163558199606896584051237541638188580280321 (by decide) d93461639715357977769163558199606896584051237541638188580280321 m93461639715357977769163558199606896584051237541638188580280321
  have m6813678835133 : 6813678835133 ∈ S := by
    by_contra hn
    have hc := child _ _ mc prime_6813678835133 (by decide) (by decide) hn
    exact (notSimple _ hc (by decide)).1 (by decide)
  have sub : ({1238926361552897, 6813678835133} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨m1238926361552897, m6813678835133⟩
  have b := strictCard sub ht (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  rwa [show ({1238926361552897, 6813678835133} : Finset ℕ).card = 2 by decide] at b

theorem bound9 {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (ha : a % 1024 = 512) : 2 < S.card := by
  have he : a = 512 * (2 * (a / (2*512)) + 1) := by omega
  have d2424833 : 2424833 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m2424833 : 2424833 ∈ S := by
    by_contra hn
    exact (notSimple 2424833 (root 2424833 prime_2424833 (by decide) d2424833 hn) (by decide)).1 (by decide)
  have d7455602825647884208337395736200454918783366342657 : 7455602825647884208337395736200454918783366342657 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m7455602825647884208337395736200454918783366342657 : 7455602825647884208337395736200454918783366342657 ∈ S := by
    by_contra hn
    exact (notSimple 7455602825647884208337395736200454918783366342657 (root 7455602825647884208337395736200454918783366342657 prime_7455602825647884208337395736200454918783366342657 (by decide) d7455602825647884208337395736200454918783366342657 hn) (by decide)).1 (by decide)
  have sub : ({2424833, 7455602825647884208337395736200454918783366342657} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨m2424833, m7455602825647884208337395736200454918783366342657⟩
  have b := strictCard sub ht (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  rwa [show ({2424833, 7455602825647884208337395736200454918783366342657} : Finset ℕ).card = 2 by decide] at b

theorem bound10 {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (ha : a % 2048 = 1024) : 2 < S.card := by
  have he : a = 1024 * (2 * (a / (2*1024)) + 1) := by omega
  have d45592577 : 45592577 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m45592577 : 45592577 ∈ S := by
    by_contra hn
    exact (notSimple 45592577 (root 45592577 prime_45592577 (by decide) d45592577 hn) (by decide)).1 (by decide)
  have d6487031809 : 6487031809 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m6487031809 : 6487031809 ∈ S := by
    by_contra hn
    exact (notSimple 6487031809 (root 6487031809 prime_6487031809 (by decide) d6487031809 hn) (by decide)).2.1 (by decide)
  have sub : ({45592577, 6487031809} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨m45592577, m6487031809⟩
  have b := strictCard sub ht (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  rwa [show ({45592577, 6487031809} : Finset ℕ).card = 2 by decide] at b

theorem bound11 {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (ha : a % 4096 = 2048) : 3 < S.card := by
  have he : a = 2048 * (2 * (a / (2*2048)) + 1) := by omega
  have d319489 : 319489 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m319489 : 319489 ∈ S := by
    by_contra hn
    exact (notSimple 319489 (root 319489 prime_319489 (by decide) d319489 hn) (by decide)).2.1 (by decide)
  have d974849 : 974849 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m974849 : 974849 ∈ S := by
    by_contra hn
    exact (notSimple 974849 (root 974849 prime_974849 (by decide) d974849 hn) (by decide)).1 (by decide)
  have d167988556341760475137 : 167988556341760475137 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m167988556341760475137 : 167988556341760475137 ∈ S := by
    by_contra hn
    exact (notSimple 167988556341760475137 (root 167988556341760475137 prime_167988556341760475137 (by decide) d167988556341760475137 hn) (by decide)).2.2.2 (by decide)
  have sub : ({319489, 974849, 167988556341760475137} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨m319489, m974849, m167988556341760475137⟩
  have b := strictCard sub ht (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  rwa [show ({319489, 974849, 167988556341760475137} : Finset ℕ).card = 3 by decide] at b

theorem bound12 {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (ha : a % 8192 = 4096) : 5 < S.card := by
  have he : a = 4096 * (2 * (a / (2*4096)) + 1) := by omega
  have d114689 : 114689 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m114689 : 114689 ∈ S := by
    by_contra hn
    exact (notSimple 114689 (root 114689 prime_114689 (by decide) d114689 hn) (by decide)).1 (by decide)
  have d26017793 : 26017793 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m26017793 : 26017793 ∈ S := by
    by_contra hn
    exact (notSimple 26017793 (root 26017793 prime_26017793 (by decide) d26017793 hn) (by decide)).1 (by decide)
  have d63766529 : 63766529 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m63766529 : 63766529 ∈ S := by
    by_contra hn
    exact (notSimple 63766529 (root 63766529 prime_63766529 (by decide) d63766529 hn) (by decide)).1 (by decide)
  have d190274191361 : 190274191361 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m190274191361 : 190274191361 ∈ S := by
    by_contra hn
    exact (notSimple 190274191361 (root 190274191361 prime_190274191361 (by decide) d190274191361 hn) (by decide)).1 (by decide)
  have d1256132134125569 : 1256132134125569 ∣ 2^a + 1 := rootDvd he (dvdFermat (by reduce_mod_char))
  have m1256132134125569 : 1256132134125569 ∈ S := by
    by_contra hn
    exact (notSimple 1256132134125569 (root 1256132134125569 prime_1256132134125569 (by decide) d1256132134125569 hn) (by decide)).1 (by decide)
  have sub : ({114689, 26017793, 63766529, 190274191361, 1256132134125569} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨m114689, m26017793, m63766529, m190274191361, m1256132134125569⟩
  have b := strictCard sub ht (by norm_num [Finset.prod_insert, Finset.prod_singleton])
  rwa [show ({114689, 26017793, 63766529, 190274191361, 1256132134125569} : Finset ℕ).card = 5 by decide] at b

theorem twoKernel {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (child : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ∣ p+1 → q ∉ S → q ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : S.card ≤ 2) (ha : 128 ∣ a) : 8192 ∣ a := by
  have h7 : a % 256 ≠ 128 := fun he => by have := bound7 root notSimple ht he; omega
  have h8 : a % 512 ≠ 256 := fun he => by have := bound8 root child notSimple ht he; omega
  have h9 : a % 1024 ≠ 512 := fun he => by have := bound9 root notSimple ht he; omega
  have h10 : a % 2048 ≠ 1024 := fun he => by have := bound10 root notSimple ht he; omega
  have h11 : a % 4096 ≠ 2048 := fun he => by have := bound11 root notSimple ht he; omega
  have h12 : a % 8192 ≠ 4096 := fun he => by have := bound12 root notSimple ht he; omega
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem h3Closure {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hex : ∀ q ∈ ({17, 67, 113, 1621} : Finset ℕ), ¬ q ∣ n) (ha : 0 < padicValNat 2 n)
    (hlarge : ∀ q ∈ S, 2100 ≤ q)
    (h223S : 223 ∉ S) :
    ∃ P : Finset ℕ,
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^(padicValNat 2 n) + 1 → p ∉ S → p ∈ P) ∧
      (∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ∣ p+1 → q ∉ S → q ∈ P) ∧
      (∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1) ∧
      (∀ q ∈ ({67, 113, 1621} : Finset ℕ), q ∉ S ∧ q ∉ P) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ha
  obtain ⟨K, K', P, hP, hK, _, _, E, mem⟩ := setup7 h hS h2
  obtain ⟨child, root, uniqueParent, _⟩ := facts hP hK E
  have small : ∀ z, z < 128 → z ∉ S := fun z hz hzs => (hmin z hzs).not_gt hz
  have m5 := (mem 5).mpr ⟨by norm_num, by decide, h5, small 5 (by decide)⟩
  have m19 := (mem 19).mpr ⟨by norm_num, by decide, h19, small 19 (by decide)⟩
  have m223 := (mem 223).mpr ⟨by norm_num, by decide, h223, h223S⟩
  refine ⟨P, fun p hp hp2 hd hn => root p hp hp2 hn hd,
    fun p q hpp hq hq2 hd hn => child q hq hq2 hn p hpp hd, ?_, ?_⟩
  · intro p hpp hp
    refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
    · have := uniqueParent 3 (by norm_num) (by decide) (small 3 (by decide)) p hpp 5 m5 hd (by decide)
      omega
    · have := uniqueParent 5 (by norm_num) (by decide) (small 5 (by decide)) p hpp 19 m19 hd (by decide)
      omega
    · have := uniqueParent 7 (by norm_num) (by decide) (small 7 (by decide)) p hpp 223 m223 hd (by decide)
      omega
    · exact hex 17 (by decide) ((mem 17).mp (child 17 (by norm_num) (by decide)
        (small 17 (by decide)) p hpp hd)).2.2.1
  · intro q hq
    have hlt : q < 2100 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> decide
    exact ⟨fun hm => hlt.not_ge (hlarge q hm),
      fun hm => hex q (Finset.mem_insert_of_mem hq) ((mem q).mp hm).2.2.1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

theorem rootSize {a z : ℕ} (ha : 8192 ∣ a) (hp : z.Prime) (hz : z ≠ 2)
    (hd : z ∣ 2^a + 1) : 163841 ≤ z := by
  obtain ⟨m, hm⟩ := (show ∃ m, a = 8192 * m from ha)
  have ha : 8192 ∣ a := ⟨m, hm⟩
  have hd' : z ∣ (2^m) ^ (2^13) + 1 := by
    rw [← pow_mul, show (2:ℕ)^13 = 8192 by decide, mul_comm, ← hm]
    exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hz hd'
  rw [show (2:ℕ)^(13+1) = 16384 by decide] at hk
  by_contra! hb
  have hk' : k ≤ 9 := by omega
  subst z
  interval_cases k <;> norm_num at hp
  all_goals exact no_div (c := 8192) (t := 9) (by decide) (by decide) (powResidue (by decide) (by reduce_mod_char)) ha hd

theorem twoKernelShape {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (child : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ∣ p+1 → q ∉ S → q ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : S.card = 2) (ha : 128 ∣ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hr : ∃ p ∈ S, p ∣ 2^a + 1 ∧ p % 3 = 2) :
    ∃ z w, S = {z,w} ∧ z ∣ 2^a + 1 ∧ z % 3 = 2 ∧ 163841 ≤ z ∧
      w ≤ 29502 ∧ ¬ w ∣ 2^a + 1 := by
  have d := twoKernel root child notSimple ht hc.le ha
  obtain ⟨z, hz, hzd, hz3⟩ := hr
  have hzbig := rootSize d (hS z hz).1 (hS z hz).2 hzd
  have he : (S.erase z).card = 1 := by simp [Finset.card_erase_of_mem hz, hc]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp he
  have hs : S = {z,w} := by rw [← hw, Finset.insert_erase hz]
  have hne : z ≠ w := by
    intro eq
    subst w
    have := Finset.notMem_erase z S
    simp [hw] at this
  rw [hs, Finset.prod_pair hne] at ht
  have hwb : w ≤ 29502 := by
    by_contra! hn
    have bz : (163841 : ℚ) ≤ z := by exact_mod_cast hzbig
    have bw : (29503 : ℚ) ≤ w := by exact_mod_cast hn
    have az := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) (by norm_num) bz
    have aw := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) (by norm_num) bw
    have b := mul_le_mul (add_le_add_left az 1) (add_le_add_left aw 1)
      (by positivity) (by positivity)
    linarith
  have hwm : w ∈ S := by simp [hs]
  exact ⟨z,w,hs,hzd,hz3,hzbig,hwb,fun hwd => by
    have := rootSize d (hS w hwm).1 (hS w hwm).2 hwd; omega⟩


private theorem forcedRoot {a z : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (hp : z.Prime) (hz : 223 < z) (hd : z ∣ 2^a+1) (h3 : 3 ∣ z+1) : z ∈ S := by
  by_contra hn
  exact (notSimple _ (root _ hp (by omega) hd hn) hz).1 h3

private theorem notSimpleMissing {p q : ℕ} {S P : Finset ℕ}
    (child : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ∣ p+1 → q ∉ S → q ∈ P)
    (missing : ∀ q ∈ ({67, 113, 1621} : Finset ℕ), q ∉ S ∧ q ∉ P)
    (hq : q ∈ ({67,113,1621} : Finset ℕ)) (hp : q.Prime) (hne : q ≠ 2)
    (hd : q ∣ p+1) : p ∉ P := by
  intro hm
  exact (missing _ hq).2 (child _ _ hm hp hne hd (missing _ hq).1)

theorem twoKernelHigh {a : ℕ} {S P : Finset ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (child : ∀ p q : ℕ, p ∈ P → q.Prime → q ≠ 2 → q ∣ p+1 → q ∉ S → q ∈ P)
    (notSimple : ∀ p ∈ P, p > 223 → ¬ 3 ∣ p+1 ∧ ¬ 5 ∣ p+1 ∧ ¬ 7 ∣ p+1 ∧ ¬ 17 ∣ p+1)
    (missing : ∀ q ∈ ({67, 113, 1621} : Finset ℕ), q ∉ S ∧ q ∉ P)
    (ht : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : S.card = 2) (ha : 128 ∣ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (hr : ∃ p ∈ S, p ∣ 2^a + 1 ∧ p % 3 = 2) : 262144 ∣ a := by
  have low := twoKernel root child notSimple ht hc.le ha
  obtain ⟨z,w,hs,_,hz,_,hw,_⟩ := twoKernelShape root child notSimple ht hc ha hS hr
  have ns : ∀ p : ℕ, p % 3 = 1 → 29502 < p → p ∉ S := by
    intro p hp1 hp2 hm
    rw [hs] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> omega
  have h13 : a % 16384 ≠ 8192 := by
    intro he
    have he' : a = 8192 * (2 * (a / (2*8192)) + 1) := by omega
    have mem1 := forcedRoot root notSimple prime_2710954639361 (by decide) (rootDvd he' (dvdFermat (by reduce_mod_char))) (by decide)
    have mem2 := forcedRoot root notSimple prime_2663848877152141313 (by decide) (rootDvd he' (dvdFermat (by reduce_mod_char))) (by decide)
    rw [hs] at mem1 mem2
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem1 mem2
    omega
  have h14 : a % 32768 ≠ 16384 := by
    intro he
    have he' : a = 16384 * (2 * (a / (2*16384)) + 1) := by omega
    have parent := root _ prime_116928085873074369829035993834596371340386703423373313 (by decide)
      (rootDvd he' (dvdFermat (by reduce_mod_char))) (ns _ (by decide) (by decide))
    have childMem := child _ _ parent prime_78068824171447136188657471 (by decide) (by decide)
      (ns _ (by decide) (by decide))
    exact notSimpleMissing child missing (q := 1621) (by decide) (by norm_num) (by decide) (by decide) childMem
  have h15 : a % 65536 ≠ 32768 := by
    intro he
    have he' : a = 32768 * (2 * (a / (2*32768)) + 1) := by omega
    have parent := root _ prime_1214251009 (by decide)
      (rootDvd he' (dvdFermat (by reduce_mod_char))) (ns _ (by decide) (by decide))
    exact (notSimple _ parent (by decide)).2.1 (by decide)
  have h16 : a % 131072 ≠ 65536 := by
    intro he
    have he' : a = 65536 * (2 * (a / (2*65536)) + 1) := by omega
    have parent := root _ prime_825753601 (by decide)
      (rootDvd he' (dvdFermat (by reduce_mod_char))) (ns _ (by decide) (by decide))
    exact notSimpleMissing child missing (q := 113) (by decide) (by norm_num) (by decide) (by decide) parent
  have h17 : a % 262144 ≠ 131072 := by
    intro he
    have he' : a = 131072 * (2 * (a / (2*131072)) + 1) := by omega
    have parent := root _ prime_31065037602817 (by decide)
      (rootDvd he' (dvdFermat (by reduce_mod_char))) (ns _ (by decide) (by decide))
    exact notSimpleMissing child missing (q := 67) (by decide) (by norm_num) (by decide) (by decide) parent
  omega


theorem highRootSize {a z : ℕ} (ha : 262144 ∣ a) (hp : z.Prime) (hz : z ≠ 2)
    (hr : z % 3 = 2) (hd : z ∣ 2^a + 1) : 7340033 ≤ z := by
  obtain ⟨m, hm⟩ := (show ∃ m, a = 262144 * m from ha)
  have hd' : z ∣ (2^m) ^ (2^18) + 1 := by
    rw [← pow_mul, show (2:ℕ)^18 = 262144 by decide, mul_comm, ← hm]
    exact hd
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hz hd'
  rw [show (2:ℕ)^(18+1) = 524288 by decide] at hk
  by_contra! hb
  have hk' : k ≤ 13 := by omega
  subst z
  interval_cases k <;> first | (norm_num at hr; done) | norm_num at hp
  exact no_div (c := 262144) (t := 11) (by decide) (by decide)
    (powResidue (by decide) (by reduce_mod_char)) ⟨m,hm⟩ hd

end KernelBounds

def H1 : Prop :=
  ∃ A : ℕ, ∀ n z w : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    48 ≤ a → 5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    2^18 ∣ a → z ∣ 2^a + 1 → z % 3 = 2 → 7340033 ≤ z → w ≤ 25085 → ¬ w ∣ 2^a + 1 → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    48 ≤ a → 5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    128 ∣ a → 3 ≤ S.card → (a % 4096 = 2048 → 4 ≤ S.card) → (a % 8192 = 4096 → 6 ≤ S.card) → a ≤ A

open KernelBounds

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS adm prod _ h3 h5 h7 h19 hres _ _ h31 small h223 h607 ha ht hc h128
  have spr : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp => ⟨((hS p).mp hp).1, ((hS p).mp hp).2.1⟩
  have admissible := fun z (hz : z ∈ S) => And.intro (spr z hz).1 (adm z hz)
  have lb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100 admissible prod
  obtain ⟨P, root, child, notSimple, missing⟩ := h3Closure hn hS (fun z hz => (adm z hz).1) h5 h19 h223
    (fun q hq hd => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        have outside := small _ (by norm_num) hd (by decide) <;> norm_num at outside)
    (lt_of_lt_of_le (by decide : 0 < 48) ha) lb (fun hz => (by decide : ¬ 2100 ≤ 223) (lb 223 hz))
  by_cases two : S.card = 2
  · have hr := (hres S subset_rfl admissible prod).1
    have high := twoKernelHigh root child notSimple missing ht two h128 spr hr
    obtain ⟨z,w,hs,hzd,hz3,hzbig,hw,hwn⟩ := twoKernelShape root child notSimple ht two h128 spr hr
    have hzm : z ∈ S := by simp [hs]
    have hznew := highRootSize high (spr z hzm).1 (spr z hzm).2 hz3 hzd
    have hwnew : w ≤ 25085 := by
      rw [hs, Finset.prod_pair (ne_of_gt (lt_of_le_of_lt hw (lt_of_lt_of_le (by decide : 29502 < 163841) hzbig)))] at ht
      by_contra! hlarge
      have bz : (7340033 : ℚ) ≤ z := by exact_mod_cast hznew
      have bw : (25086 : ℚ) ≤ w := by exact_mod_cast hlarge
      have az := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) (by norm_num) bz
      have aw := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5) (by norm_num) bw
      have b := mul_le_mul (add_le_add_left az 1) (add_le_add_left aw 1) (by positivity) (by positivity)
      linarith only [b, ht]
    subst S
    exact (hA n z w hn hsq hS adm prod h3 h5 h7 h19 h31 h223 h607 small hres ha ht high hzd hz3 hznew hwnew hwn).trans (le_max_left _ _)
  · exact (hB n S hn hsq hS adm prod h3 h5 h7 h19 h31 h223 h607 small hres ha ht h128 (lt_of_le_of_ne hc (Ne.symm two))
      (bound11 root notSimple ht) (bound12 root notSimple ht)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2
