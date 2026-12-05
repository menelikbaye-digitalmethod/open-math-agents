import OMAStatements.S_oeis_a078508

/-!
# Reduction oeis-a078508.R1 of A078508

The OEIS entry (Cino Hilliard) states two conjectures about the primes in the open interval
`(n^1.5, (n+1)^1.5)`; `main` is their conjunction:

* Conjecture 1: for `n > 1051` the interval contains a prime.
* Conjecture 2: for `n > 7295` the interval contains more than two primes.

Neither conjecture is provable from the theorems in Mathlib: primes in intervals of length
`1.5 * sqrt n = 1.5 * x^(1/3)` (where `x = n^1.5`) are far beyond the range of Bertrand's
postulate and of the Baker–Harman–Pintz theorem (`x^0.525`), and the statement is a
Legendre-type open problem.

This file splits the conjunction into its two conjectures and removes a finite base segment of
Conjecture 1: the interval contains a prime for every `n` with `1052 ≤ n ≤ 2000`, checked in the
kernel with the explicit prime witnesses below. What remains is

* `H1`: Conjecture 1 for every `n > 2000` (a strictly smaller tail of the first conjecture);
* `H2`: Conjecture 2 exactly as stated in the entry (the second conjunct of the target).

An independent computation (sieve to `9 * 10^7`) also finds no prime-free interval in
`1052..200000` and no `n` in `7296..200000` with at most two primes, so both tails are plausible;
proving either one is the remaining work.

Credit: @hafidh561
-/

namespace OMA.R_oeis_a078508_R1

/-- Conjecture 1 of A078508 for `n > 2000`: the interval `(n^1.5, (n+1)^1.5)` contains a prime. -/
def H1 : Prop := ∀ n : ℕ, 2000 < n → (OMA.S_oeis_a078508.primesBetween n).Nonempty

/-- Conjecture 2 of A078508: for `n > 7295` the interval `(n^1.5, (n+1)^1.5)` contains more than
two primes. -/
def H2 : Prop := ∀ n : ℕ, 7295 < n → 2 < (OMA.S_oeis_a078508.primesBetween n).ncard


/-- Bridge from the integer inequality `n^3 < p^2 < (n+1)^3` (with `p` prime) to the real
power inequalities of `primesBetween`. -/
lemma bridge (n p : ℕ) (h1 : n^3 < p^2) (h2 : p^2 < (n+1)^3) :
    (n:ℝ)^(1.5:ℝ) < (p:ℝ) ∧ (p:ℝ) < ((n:ℝ)+1)^(1.5:ℝ) := by
  constructor
  · rw [← Real.rpow_lt_rpow_iff (x := (n:ℝ)^(1.5:ℝ)) (y := (p:ℝ))
      (Real.rpow_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity) _)
      (show (0:ℝ) ≤ (p:ℝ) by positivity) (show (0:ℝ) < 2 by norm_num)]
    rw [← Real.rpow_mul (x := (n:ℝ)) (show (0:ℝ) ≤ (n:ℝ) by positivity) (1.5) (2)]
    rw [show (1.5:ℝ)*2 = 3 by norm_num]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast h1
  · rw [← Real.rpow_lt_rpow_iff (x := (p:ℝ)) (y := ((n:ℝ)+1)^(1.5:ℝ))
      (show (0:ℝ) ≤ (p:ℝ) by positivity)
      (Real.rpow_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity) _) (show (0:ℝ) < 2 by norm_num)]
    rw [← Real.rpow_mul (x := (n:ℝ)+1) (show (0:ℝ) ≤ (n:ℝ)+1 by positivity) (1.5) (2)]
    rw [show (1.5:ℝ)*2 = 3 by norm_num]
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast h2

/-- The interval contains a prime for every `n` with `1052 ≤ n ≤ 1091` (explicit witnesses). -/
lemma blk_1052 : ∀ n : ℕ, 1052 ≤ n → n ≤ 1091 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨34123, by norm_num, bridge 1052 34123 (by norm_num) (by norm_num)⟩
  · exact ⟨34171, by norm_num, bridge 1053 34171 (by norm_num) (by norm_num)⟩
  · exact ⟨34231, by norm_num, bridge 1054 34231 (by norm_num) (by norm_num)⟩
  · exact ⟨34273, by norm_num, bridge 1055 34273 (by norm_num) (by norm_num)⟩
  · exact ⟨34319, by norm_num, bridge 1056 34319 (by norm_num) (by norm_num)⟩
  · exact ⟨34367, by norm_num, bridge 1057 34367 (by norm_num) (by norm_num)⟩
  · exact ⟨34421, by norm_num, bridge 1058 34421 (by norm_num) (by norm_num)⟩
  · exact ⟨34469, by norm_num, bridge 1059 34469 (by norm_num) (by norm_num)⟩
  · exact ⟨34513, by norm_num, bridge 1060 34513 (by norm_num) (by norm_num)⟩
  · exact ⟨34583, by norm_num, bridge 1061 34583 (by norm_num) (by norm_num)⟩
  · exact ⟨34613, by norm_num, bridge 1062 34613 (by norm_num) (by norm_num)⟩
  · exact ⟨34667, by norm_num, bridge 1063 34667 (by norm_num) (by norm_num)⟩
  · exact ⟨34721, by norm_num, bridge 1064 34721 (by norm_num) (by norm_num)⟩
  · exact ⟨34757, by norm_num, bridge 1065 34757 (by norm_num) (by norm_num)⟩
  · exact ⟨34807, by norm_num, bridge 1066 34807 (by norm_num) (by norm_num)⟩
  · exact ⟨34871, by norm_num, bridge 1067 34871 (by norm_num) (by norm_num)⟩
  · exact ⟨34913, by norm_num, bridge 1068 34913 (by norm_num) (by norm_num)⟩
  · exact ⟨34961, by norm_num, bridge 1069 34961 (by norm_num) (by norm_num)⟩
  · exact ⟨35023, by norm_num, bridge 1070 35023 (by norm_num) (by norm_num)⟩
  · exact ⟨35051, by norm_num, bridge 1071 35051 (by norm_num) (by norm_num)⟩
  · exact ⟨35099, by norm_num, bridge 1072 35099 (by norm_num) (by norm_num)⟩
  · exact ⟨35149, by norm_num, bridge 1073 35149 (by norm_num) (by norm_num)⟩
  · exact ⟨35201, by norm_num, bridge 1074 35201 (by norm_num) (by norm_num)⟩
  · exact ⟨35251, by norm_num, bridge 1075 35251 (by norm_num) (by norm_num)⟩
  · exact ⟨35311, by norm_num, bridge 1076 35311 (by norm_num) (by norm_num)⟩
  · exact ⟨35353, by norm_num, bridge 1077 35353 (by norm_num) (by norm_num)⟩
  · exact ⟨35401, by norm_num, bridge 1078 35401 (by norm_num) (by norm_num)⟩
  · exact ⟨35447, by norm_num, bridge 1079 35447 (by norm_num) (by norm_num)⟩
  · exact ⟨35507, by norm_num, bridge 1080 35507 (by norm_num) (by norm_num)⟩
  · exact ⟨35543, by norm_num, bridge 1081 35543 (by norm_num) (by norm_num)⟩
  · exact ⟨35593, by norm_num, bridge 1082 35593 (by norm_num) (by norm_num)⟩
  · exact ⟨35671, by norm_num, bridge 1083 35671 (by norm_num) (by norm_num)⟩
  · exact ⟨35729, by norm_num, bridge 1084 35729 (by norm_num) (by norm_num)⟩
  · exact ⟨35747, by norm_num, bridge 1085 35747 (by norm_num) (by norm_num)⟩
  · exact ⟨35797, by norm_num, bridge 1086 35797 (by norm_num) (by norm_num)⟩
  · exact ⟨35839, by norm_num, bridge 1087 35839 (by norm_num) (by norm_num)⟩
  · exact ⟨35897, by norm_num, bridge 1088 35897 (by norm_num) (by norm_num)⟩
  · exact ⟨35951, by norm_num, bridge 1089 35951 (by norm_num) (by norm_num)⟩
  · exact ⟨35993, by norm_num, bridge 1090 35993 (by norm_num) (by norm_num)⟩
  · exact ⟨36037, by norm_num, bridge 1091 36037 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1092 ≤ n ≤ 1131` (explicit witnesses). -/
lemma blk_1092 : ∀ n : ℕ, 1092 ≤ n → n ≤ 1131 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨36097, by norm_num, bridge 1092 36097 (by norm_num) (by norm_num)⟩
  · exact ⟨36137, by norm_num, bridge 1093 36137 (by norm_num) (by norm_num)⟩
  · exact ⟨36187, by norm_num, bridge 1094 36187 (by norm_num) (by norm_num)⟩
  · exact ⟨36241, by norm_num, bridge 1095 36241 (by norm_num) (by norm_num)⟩
  · exact ⟨36293, by norm_num, bridge 1096 36293 (by norm_num) (by norm_num)⟩
  · exact ⟨36341, by norm_num, bridge 1097 36341 (by norm_num) (by norm_num)⟩
  · exact ⟨36389, by norm_num, bridge 1098 36389 (by norm_num) (by norm_num)⟩
  · exact ⟨36451, by norm_num, bridge 1099 36451 (by norm_num) (by norm_num)⟩
  · exact ⟨36493, by norm_num, bridge 1100 36493 (by norm_num) (by norm_num)⟩
  · exact ⟨36541, by norm_num, bridge 1101 36541 (by norm_num) (by norm_num)⟩
  · exact ⟨36583, by norm_num, bridge 1102 36583 (by norm_num) (by norm_num)⟩
  · exact ⟨36637, by norm_num, bridge 1103 36637 (by norm_num) (by norm_num)⟩
  · exact ⟨36683, by norm_num, bridge 1104 36683 (by norm_num) (by norm_num)⟩
  · exact ⟨36739, by norm_num, bridge 1105 36739 (by norm_num) (by norm_num)⟩
  · exact ⟨36787, by norm_num, bridge 1106 36787 (by norm_num) (by norm_num)⟩
  · exact ⟨36833, by norm_num, bridge 1107 36833 (by norm_num) (by norm_num)⟩
  · exact ⟨36887, by norm_num, bridge 1108 36887 (by norm_num) (by norm_num)⟩
  · exact ⟨36943, by norm_num, bridge 1109 36943 (by norm_num) (by norm_num)⟩
  · exact ⟨36997, by norm_num, bridge 1110 36997 (by norm_num) (by norm_num)⟩
  · exact ⟨37039, by norm_num, bridge 1111 37039 (by norm_num) (by norm_num)⟩
  · exact ⟨37087, by norm_num, bridge 1112 37087 (by norm_num) (by norm_num)⟩
  · exact ⟨37139, by norm_num, bridge 1113 37139 (by norm_num) (by norm_num)⟩
  · exact ⟨37189, by norm_num, bridge 1114 37189 (by norm_num) (by norm_num)⟩
  · exact ⟨37243, by norm_num, bridge 1115 37243 (by norm_num) (by norm_num)⟩
  · exact ⟨37307, by norm_num, bridge 1116 37307 (by norm_num) (by norm_num)⟩
  · exact ⟨37337, by norm_num, bridge 1117 37337 (by norm_num) (by norm_num)⟩
  · exact ⟨37397, by norm_num, bridge 1118 37397 (by norm_num) (by norm_num)⟩
  · exact ⟨37441, by norm_num, bridge 1119 37441 (by norm_num) (by norm_num)⟩
  · exact ⟨37483, by norm_num, bridge 1120 37483 (by norm_num) (by norm_num)⟩
  · exact ⟨37537, by norm_num, bridge 1121 37537 (by norm_num) (by norm_num)⟩
  · exact ⟨37589, by norm_num, bridge 1122 37589 (by norm_num) (by norm_num)⟩
  · exact ⟨37643, by norm_num, bridge 1123 37643 (by norm_num) (by norm_num)⟩
  · exact ⟨37691, by norm_num, bridge 1124 37691 (by norm_num) (by norm_num)⟩
  · exact ⟨37747, by norm_num, bridge 1125 37747 (by norm_num) (by norm_num)⟩
  · exact ⟨37799, by norm_num, bridge 1126 37799 (by norm_num) (by norm_num)⟩
  · exact ⟨37847, by norm_num, bridge 1127 37847 (by norm_num) (by norm_num)⟩
  · exact ⟨37889, by norm_num, bridge 1128 37889 (by norm_num) (by norm_num)⟩
  · exact ⟨37951, by norm_num, bridge 1129 37951 (by norm_num) (by norm_num)⟩
  · exact ⟨37987, by norm_num, bridge 1130 37987 (by norm_num) (by norm_num)⟩
  · exact ⟨38039, by norm_num, bridge 1131 38039 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1132 ≤ n ≤ 1171` (explicit witnesses). -/
lemma blk_1132 : ∀ n : ℕ, 1132 ≤ n → n ≤ 1171 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨38113, by norm_num, bridge 1132 38113 (by norm_num) (by norm_num)⟩
  · exact ⟨38149, by norm_num, bridge 1133 38149 (by norm_num) (by norm_num)⟩
  · exact ⟨38189, by norm_num, bridge 1134 38189 (by norm_num) (by norm_num)⟩
  · exact ⟨38239, by norm_num, bridge 1135 38239 (by norm_num) (by norm_num)⟩
  · exact ⟨38299, by norm_num, bridge 1136 38299 (by norm_num) (by norm_num)⟩
  · exact ⟨38351, by norm_num, bridge 1137 38351 (by norm_num) (by norm_num)⟩
  · exact ⟨38393, by norm_num, bridge 1138 38393 (by norm_num) (by norm_num)⟩
  · exact ⟨38447, by norm_num, bridge 1139 38447 (by norm_num) (by norm_num)⟩
  · exact ⟨38501, by norm_num, bridge 1140 38501 (by norm_num) (by norm_num)⟩
  · exact ⟨38543, by norm_num, bridge 1141 38543 (by norm_num) (by norm_num)⟩
  · exact ⟨38593, by norm_num, bridge 1142 38593 (by norm_num) (by norm_num)⟩
  · exact ⟨38651, by norm_num, bridge 1143 38651 (by norm_num) (by norm_num)⟩
  · exact ⟨38699, by norm_num, bridge 1144 38699 (by norm_num) (by norm_num)⟩
  · exact ⟨38747, by norm_num, bridge 1145 38747 (by norm_num) (by norm_num)⟩
  · exact ⟨38803, by norm_num, bridge 1146 38803 (by norm_num) (by norm_num)⟩
  · exact ⟨38851, by norm_num, bridge 1147 38851 (by norm_num) (by norm_num)⟩
  · exact ⟨38903, by norm_num, bridge 1148 38903 (by norm_num) (by norm_num)⟩
  · exact ⟨38953, by norm_num, bridge 1149 38953 (by norm_num) (by norm_num)⟩
  · exact ⟨39019, by norm_num, bridge 1150 39019 (by norm_num) (by norm_num)⟩
  · exact ⟨39079, by norm_num, bridge 1151 39079 (by norm_num) (by norm_num)⟩
  · exact ⟨39103, by norm_num, bridge 1152 39103 (by norm_num) (by norm_num)⟩
  · exact ⟨39157, by norm_num, bridge 1153 39157 (by norm_num) (by norm_num)⟩
  · exact ⟨39209, by norm_num, bridge 1154 39209 (by norm_num) (by norm_num)⟩
  · exact ⟨39293, by norm_num, bridge 1155 39293 (by norm_num) (by norm_num)⟩
  · exact ⟨39313, by norm_num, bridge 1156 39313 (by norm_num) (by norm_num)⟩
  · exact ⟨39359, by norm_num, bridge 1157 39359 (by norm_num) (by norm_num)⟩
  · exact ⟨39409, by norm_num, bridge 1158 39409 (by norm_num) (by norm_num)⟩
  · exact ⟨39461, by norm_num, bridge 1159 39461 (by norm_num) (by norm_num)⟩
  · exact ⟨39509, by norm_num, bridge 1160 39509 (by norm_num) (by norm_num)⟩
  · exact ⟨39563, by norm_num, bridge 1161 39563 (by norm_num) (by norm_num)⟩
  · exact ⟨39619, by norm_num, bridge 1162 39619 (by norm_num) (by norm_num)⟩
  · exact ⟨39667, by norm_num, bridge 1163 39667 (by norm_num) (by norm_num)⟩
  · exact ⟨39719, by norm_num, bridge 1164 39719 (by norm_num) (by norm_num)⟩
  · exact ⟨39769, by norm_num, bridge 1165 39769 (by norm_num) (by norm_num)⟩
  · exact ⟨39821, by norm_num, bridge 1166 39821 (by norm_num) (by norm_num)⟩
  · exact ⟨39869, by norm_num, bridge 1167 39869 (by norm_num) (by norm_num)⟩
  · exact ⟨39929, by norm_num, bridge 1168 39929 (by norm_num) (by norm_num)⟩
  · exact ⟨39971, by norm_num, bridge 1169 39971 (by norm_num) (by norm_num)⟩
  · exact ⟨40031, by norm_num, bridge 1170 40031 (by norm_num) (by norm_num)⟩
  · exact ⟨40087, by norm_num, bridge 1171 40087 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1172 ≤ n ≤ 1211` (explicit witnesses). -/
lemma blk_1172 : ∀ n : ℕ, 1172 ≤ n → n ≤ 1211 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨40123, by norm_num, bridge 1172 40123 (by norm_num) (by norm_num)⟩
  · exact ⟨40177, by norm_num, bridge 1173 40177 (by norm_num) (by norm_num)⟩
  · exact ⟨40231, by norm_num, bridge 1174 40231 (by norm_num) (by norm_num)⟩
  · exact ⟨40277, by norm_num, bridge 1175 40277 (by norm_num) (by norm_num)⟩
  · exact ⟨40343, by norm_num, bridge 1176 40343 (by norm_num) (by norm_num)⟩
  · exact ⟨40387, by norm_num, bridge 1177 40387 (by norm_num) (by norm_num)⟩
  · exact ⟨40433, by norm_num, bridge 1178 40433 (by norm_num) (by norm_num)⟩
  · exact ⟨40483, by norm_num, bridge 1179 40483 (by norm_num) (by norm_num)⟩
  · exact ⟨40543, by norm_num, bridge 1180 40543 (by norm_num) (by norm_num)⟩
  · exact ⟨40591, by norm_num, bridge 1181 40591 (by norm_num) (by norm_num)⟩
  · exact ⟨40639, by norm_num, bridge 1182 40639 (by norm_num) (by norm_num)⟩
  · exact ⟨40693, by norm_num, bridge 1183 40693 (by norm_num) (by norm_num)⟩
  · exact ⟨40751, by norm_num, bridge 1184 40751 (by norm_num) (by norm_num)⟩
  · exact ⟨40801, by norm_num, bridge 1185 40801 (by norm_num) (by norm_num)⟩
  · exact ⟨40847, by norm_num, bridge 1186 40847 (by norm_num) (by norm_num)⟩
  · exact ⟨40897, by norm_num, bridge 1187 40897 (by norm_num) (by norm_num)⟩
  · exact ⟨40949, by norm_num, bridge 1188 40949 (by norm_num) (by norm_num)⟩
  · exact ⟨41011, by norm_num, bridge 1189 41011 (by norm_num) (by norm_num)⟩
  · exact ⟨41051, by norm_num, bridge 1190 41051 (by norm_num) (by norm_num)⟩
  · exact ⟨41113, by norm_num, bridge 1191 41113 (by norm_num) (by norm_num)⟩
  · exact ⟨41161, by norm_num, bridge 1192 41161 (by norm_num) (by norm_num)⟩
  · exact ⟨41213, by norm_num, bridge 1193 41213 (by norm_num) (by norm_num)⟩
  · exact ⟨41263, by norm_num, bridge 1194 41263 (by norm_num) (by norm_num)⟩
  · exact ⟨41333, by norm_num, bridge 1195 41333 (by norm_num) (by norm_num)⟩
  · exact ⟨41381, by norm_num, bridge 1196 41381 (by norm_num) (by norm_num)⟩
  · exact ⟨41443, by norm_num, bridge 1197 41443 (by norm_num) (by norm_num)⟩
  · exact ⟨41467, by norm_num, bridge 1198 41467 (by norm_num) (by norm_num)⟩
  · exact ⟨41519, by norm_num, bridge 1199 41519 (by norm_num) (by norm_num)⟩
  · exact ⟨41579, by norm_num, bridge 1200 41579 (by norm_num) (by norm_num)⟩
  · exact ⟨41627, by norm_num, bridge 1201 41627 (by norm_num) (by norm_num)⟩
  · exact ⟨41681, by norm_num, bridge 1202 41681 (by norm_num) (by norm_num)⟩
  · exact ⟨41729, by norm_num, bridge 1203 41729 (by norm_num) (by norm_num)⟩
  · exact ⟨41801, by norm_num, bridge 1204 41801 (by norm_num) (by norm_num)⟩
  · exact ⟨41843, by norm_num, bridge 1205 41843 (by norm_num) (by norm_num)⟩
  · exact ⟨41887, by norm_num, bridge 1206 41887 (by norm_num) (by norm_num)⟩
  · exact ⟨41941, by norm_num, bridge 1207 41941 (by norm_num) (by norm_num)⟩
  · exact ⟨41999, by norm_num, bridge 1208 41999 (by norm_num) (by norm_num)⟩
  · exact ⟨42043, by norm_num, bridge 1209 42043 (by norm_num) (by norm_num)⟩
  · exact ⟨42101, by norm_num, bridge 1210 42101 (by norm_num) (by norm_num)⟩
  · exact ⟨42157, by norm_num, bridge 1211 42157 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1212 ≤ n ≤ 1251` (explicit witnesses). -/
lemma blk_1212 : ∀ n : ℕ, 1212 ≤ n → n ≤ 1251 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨42197, by norm_num, bridge 1212 42197 (by norm_num) (by norm_num)⟩
  · exact ⟨42257, by norm_num, bridge 1213 42257 (by norm_num) (by norm_num)⟩
  · exact ⟨42299, by norm_num, bridge 1214 42299 (by norm_num) (by norm_num)⟩
  · exact ⟨42359, by norm_num, bridge 1215 42359 (by norm_num) (by norm_num)⟩
  · exact ⟨42407, by norm_num, bridge 1216 42407 (by norm_num) (by norm_num)⟩
  · exact ⟨42457, by norm_num, bridge 1217 42457 (by norm_num) (by norm_num)⟩
  · exact ⟨42509, by norm_num, bridge 1218 42509 (by norm_num) (by norm_num)⟩
  · exact ⟨42569, by norm_num, bridge 1219 42569 (by norm_num) (by norm_num)⟩
  · exact ⟨42641, by norm_num, bridge 1220 42641 (by norm_num) (by norm_num)⟩
  · exact ⟨42667, by norm_num, bridge 1221 42667 (by norm_num) (by norm_num)⟩
  · exact ⟨42719, by norm_num, bridge 1222 42719 (by norm_num) (by norm_num)⟩
  · exact ⟨42773, by norm_num, bridge 1223 42773 (by norm_num) (by norm_num)⟩
  · exact ⟨42829, by norm_num, bridge 1224 42829 (by norm_num) (by norm_num)⟩
  · exact ⟨42899, by norm_num, bridge 1225 42899 (by norm_num) (by norm_num)⟩
  · exact ⟨42929, by norm_num, bridge 1226 42929 (by norm_num) (by norm_num)⟩
  · exact ⟨42989, by norm_num, bridge 1227 42989 (by norm_num) (by norm_num)⟩
  · exact ⟨43037, by norm_num, bridge 1228 43037 (by norm_num) (by norm_num)⟩
  · exact ⟨43093, by norm_num, bridge 1229 43093 (by norm_num) (by norm_num)⟩
  · exact ⟨43151, by norm_num, bridge 1230 43151 (by norm_num) (by norm_num)⟩
  · exact ⟨43201, by norm_num, bridge 1231 43201 (by norm_num) (by norm_num)⟩
  · exact ⟨43261, by norm_num, bridge 1232 43261 (by norm_num) (by norm_num)⟩
  · exact ⟨43313, by norm_num, bridge 1233 43313 (by norm_num) (by norm_num)⟩
  · exact ⟨43391, by norm_num, bridge 1234 43391 (by norm_num) (by norm_num)⟩
  · exact ⟨43403, by norm_num, bridge 1235 43403 (by norm_num) (by norm_num)⟩
  · exact ⟨43457, by norm_num, bridge 1236 43457 (by norm_num) (by norm_num)⟩
  · exact ⟨43517, by norm_num, bridge 1237 43517 (by norm_num) (by norm_num)⟩
  · exact ⟨43573, by norm_num, bridge 1238 43573 (by norm_num) (by norm_num)⟩
  · exact ⟨43613, by norm_num, bridge 1239 43613 (by norm_num) (by norm_num)⟩
  · exact ⟨43669, by norm_num, bridge 1240 43669 (by norm_num) (by norm_num)⟩
  · exact ⟨43721, by norm_num, bridge 1241 43721 (by norm_num) (by norm_num)⟩
  · exact ⟨43777, by norm_num, bridge 1242 43777 (by norm_num) (by norm_num)⟩
  · exact ⟨43853, by norm_num, bridge 1243 43853 (by norm_num) (by norm_num)⟩
  · exact ⟨43889, by norm_num, bridge 1244 43889 (by norm_num) (by norm_num)⟩
  · exact ⟨43933, by norm_num, bridge 1245 43933 (by norm_num) (by norm_num)⟩
  · exact ⟨43987, by norm_num, bridge 1246 43987 (by norm_num) (by norm_num)⟩
  · exact ⟨44041, by norm_num, bridge 1247 44041 (by norm_num) (by norm_num)⟩
  · exact ⟨44089, by norm_num, bridge 1248 44089 (by norm_num) (by norm_num)⟩
  · exact ⟨44159, by norm_num, bridge 1249 44159 (by norm_num) (by norm_num)⟩
  · exact ⟨44201, by norm_num, bridge 1250 44201 (by norm_num) (by norm_num)⟩
  · exact ⟨44249, by norm_num, bridge 1251 44249 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1252 ≤ n ≤ 1291` (explicit witnesses). -/
lemma blk_1252 : ∀ n : ℕ, 1252 ≤ n → n ≤ 1291 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨44351, by norm_num, bridge 1252 44351 (by norm_num) (by norm_num)⟩
  · exact ⟨44357, by norm_num, bridge 1253 44357 (by norm_num) (by norm_num)⟩
  · exact ⟨44417, by norm_num, bridge 1254 44417 (by norm_num) (by norm_num)⟩
  · exact ⟨44483, by norm_num, bridge 1255 44483 (by norm_num) (by norm_num)⟩
  · exact ⟨44519, by norm_num, bridge 1256 44519 (by norm_num) (by norm_num)⟩
  · exact ⟨44579, by norm_num, bridge 1257 44579 (by norm_num) (by norm_num)⟩
  · exact ⟨44621, by norm_num, bridge 1258 44621 (by norm_num) (by norm_num)⟩
  · exact ⟨44683, by norm_num, bridge 1259 44683 (by norm_num) (by norm_num)⟩
  · exact ⟨44729, by norm_num, bridge 1260 44729 (by norm_num) (by norm_num)⟩
  · exact ⟨44789, by norm_num, bridge 1261 44789 (by norm_num) (by norm_num)⟩
  · exact ⟨44839, by norm_num, bridge 1262 44839 (by norm_num) (by norm_num)⟩
  · exact ⟨44887, by norm_num, bridge 1263 44887 (by norm_num) (by norm_num)⟩
  · exact ⟨44939, by norm_num, bridge 1264 44939 (by norm_num) (by norm_num)⟩
  · exact ⟨45007, by norm_num, bridge 1265 45007 (by norm_num) (by norm_num)⟩
  · exact ⟨45053, by norm_num, bridge 1266 45053 (by norm_num) (by norm_num)⟩
  · exact ⟨45119, by norm_num, bridge 1267 45119 (by norm_num) (by norm_num)⟩
  · exact ⟨45161, by norm_num, bridge 1268 45161 (by norm_num) (by norm_num)⟩
  · exact ⟨45233, by norm_num, bridge 1269 45233 (by norm_num) (by norm_num)⟩
  · exact ⟨45263, by norm_num, bridge 1270 45263 (by norm_num) (by norm_num)⟩
  · exact ⟨45317, by norm_num, bridge 1271 45317 (by norm_num) (by norm_num)⟩
  · exact ⟨45377, by norm_num, bridge 1272 45377 (by norm_num) (by norm_num)⟩
  · exact ⟨45427, by norm_num, bridge 1273 45427 (by norm_num) (by norm_num)⟩
  · exact ⟨45481, by norm_num, bridge 1274 45481 (by norm_num) (by norm_num)⟩
  · exact ⟨45533, by norm_num, bridge 1275 45533 (by norm_num) (by norm_num)⟩
  · exact ⟨45587, by norm_num, bridge 1276 45587 (by norm_num) (by norm_num)⟩
  · exact ⟨45641, by norm_num, bridge 1277 45641 (by norm_num) (by norm_num)⟩
  · exact ⟨45691, by norm_num, bridge 1278 45691 (by norm_num) (by norm_num)⟩
  · exact ⟨45751, by norm_num, bridge 1279 45751 (by norm_num) (by norm_num)⟩
  · exact ⟨45817, by norm_num, bridge 1280 45817 (by norm_num) (by norm_num)⟩
  · exact ⟨45853, by norm_num, bridge 1281 45853 (by norm_num) (by norm_num)⟩
  · exact ⟨45943, by norm_num, bridge 1282 45943 (by norm_num) (by norm_num)⟩
  · exact ⟨45959, by norm_num, bridge 1283 45959 (by norm_num) (by norm_num)⟩
  · exact ⟨46021, by norm_num, bridge 1284 46021 (by norm_num) (by norm_num)⟩
  · exact ⟨46073, by norm_num, bridge 1285 46073 (by norm_num) (by norm_num)⟩
  · exact ⟨46133, by norm_num, bridge 1286 46133 (by norm_num) (by norm_num)⟩
  · exact ⟨46171, by norm_num, bridge 1287 46171 (by norm_num) (by norm_num)⟩
  · exact ⟨46229, by norm_num, bridge 1288 46229 (by norm_num) (by norm_num)⟩
  · exact ⟨46279, by norm_num, bridge 1289 46279 (by norm_num) (by norm_num)⟩
  · exact ⟨46337, by norm_num, bridge 1290 46337 (by norm_num) (by norm_num)⟩
  · exact ⟨46399, by norm_num, bridge 1291 46399 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1292 ≤ n ≤ 1331` (explicit witnesses). -/
lemma blk_1292 : ∀ n : ℕ, 1292 ≤ n → n ≤ 1331 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨46441, by norm_num, bridge 1292 46441 (by norm_num) (by norm_num)⟩
  · exact ⟨46499, by norm_num, bridge 1293 46499 (by norm_num) (by norm_num)⟩
  · exact ⟨46549, by norm_num, bridge 1294 46549 (by norm_num) (by norm_num)⟩
  · exact ⟨46619, by norm_num, bridge 1295 46619 (by norm_num) (by norm_num)⟩
  · exact ⟨46663, by norm_num, bridge 1296 46663 (by norm_num) (by norm_num)⟩
  · exact ⟨46723, by norm_num, bridge 1297 46723 (by norm_num) (by norm_num)⟩
  · exact ⟨46769, by norm_num, bridge 1298 46769 (by norm_num) (by norm_num)⟩
  · exact ⟨46819, by norm_num, bridge 1299 46819 (by norm_num) (by norm_num)⟩
  · exact ⟨46877, by norm_num, bridge 1300 46877 (by norm_num) (by norm_num)⟩
  · exact ⟨46933, by norm_num, bridge 1301 46933 (by norm_num) (by norm_num)⟩
  · exact ⟨46993, by norm_num, bridge 1302 46993 (by norm_num) (by norm_num)⟩
  · exact ⟨47041, by norm_num, bridge 1303 47041 (by norm_num) (by norm_num)⟩
  · exact ⟨47093, by norm_num, bridge 1304 47093 (by norm_num) (by norm_num)⟩
  · exact ⟨47143, by norm_num, bridge 1305 47143 (by norm_num) (by norm_num)⟩
  · exact ⟨47207, by norm_num, bridge 1306 47207 (by norm_num) (by norm_num)⟩
  · exact ⟨47269, by norm_num, bridge 1307 47269 (by norm_num) (by norm_num)⟩
  · exact ⟨47309, by norm_num, bridge 1308 47309 (by norm_num) (by norm_num)⟩
  · exact ⟨47363, by norm_num, bridge 1309 47363 (by norm_num) (by norm_num)⟩
  · exact ⟨47417, by norm_num, bridge 1310 47417 (by norm_num) (by norm_num)⟩
  · exact ⟨47491, by norm_num, bridge 1311 47491 (by norm_num) (by norm_num)⟩
  · exact ⟨47527, by norm_num, bridge 1312 47527 (by norm_num) (by norm_num)⟩
  · exact ⟨47581, by norm_num, bridge 1313 47581 (by norm_num) (by norm_num)⟩
  · exact ⟨47639, by norm_num, bridge 1314 47639 (by norm_num) (by norm_num)⟩
  · exact ⟨47699, by norm_num, bridge 1315 47699 (by norm_num) (by norm_num)⟩
  · exact ⟨47741, by norm_num, bridge 1316 47741 (by norm_num) (by norm_num)⟩
  · exact ⟨47797, by norm_num, bridge 1317 47797 (by norm_num) (by norm_num)⟩
  · exact ⟨47857, by norm_num, bridge 1318 47857 (by norm_num) (by norm_num)⟩
  · exact ⟨47911, by norm_num, bridge 1319 47911 (by norm_num) (by norm_num)⟩
  · exact ⟨47963, by norm_num, bridge 1320 47963 (by norm_num) (by norm_num)⟩
  · exact ⟨48017, by norm_num, bridge 1321 48017 (by norm_num) (by norm_num)⟩
  · exact ⟨48073, by norm_num, bridge 1322 48073 (by norm_num) (by norm_num)⟩
  · exact ⟨48131, by norm_num, bridge 1323 48131 (by norm_num) (by norm_num)⟩
  · exact ⟨48179, by norm_num, bridge 1324 48179 (by norm_num) (by norm_num)⟩
  · exact ⟨48239, by norm_num, bridge 1325 48239 (by norm_num) (by norm_num)⟩
  · exact ⟨48299, by norm_num, bridge 1326 48299 (by norm_num) (by norm_num)⟩
  · exact ⟨48341, by norm_num, bridge 1327 48341 (by norm_num) (by norm_num)⟩
  · exact ⟨48397, by norm_num, bridge 1328 48397 (by norm_num) (by norm_num)⟩
  · exact ⟨48463, by norm_num, bridge 1329 48463 (by norm_num) (by norm_num)⟩
  · exact ⟨48523, by norm_num, bridge 1330 48523 (by norm_num) (by norm_num)⟩
  · exact ⟨48563, by norm_num, bridge 1331 48563 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1332 ≤ n ≤ 1371` (explicit witnesses). -/
lemma blk_1332 : ∀ n : ℕ, 1332 ≤ n → n ≤ 1371 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨48619, by norm_num, bridge 1332 48619 (by norm_num) (by norm_num)⟩
  · exact ⟨48673, by norm_num, bridge 1333 48673 (by norm_num) (by norm_num)⟩
  · exact ⟨48731, by norm_num, bridge 1334 48731 (by norm_num) (by norm_num)⟩
  · exact ⟨48779, by norm_num, bridge 1335 48779 (by norm_num) (by norm_num)⟩
  · exact ⟨48847, by norm_num, bridge 1336 48847 (by norm_num) (by norm_num)⟩
  · exact ⟨48889, by norm_num, bridge 1337 48889 (by norm_num) (by norm_num)⟩
  · exact ⟨48947, by norm_num, bridge 1338 48947 (by norm_num) (by norm_num)⟩
  · exact ⟨49003, by norm_num, bridge 1339 49003 (by norm_num) (by norm_num)⟩
  · exact ⟨49057, by norm_num, bridge 1340 49057 (by norm_num) (by norm_num)⟩
  · exact ⟨49109, by norm_num, bridge 1341 49109 (by norm_num) (by norm_num)⟩
  · exact ⟨49169, by norm_num, bridge 1342 49169 (by norm_num) (by norm_num)⟩
  · exact ⟨49223, by norm_num, bridge 1343 49223 (by norm_num) (by norm_num)⟩
  · exact ⟨49277, by norm_num, bridge 1344 49277 (by norm_num) (by norm_num)⟩
  · exact ⟨49331, by norm_num, bridge 1345 49331 (by norm_num) (by norm_num)⟩
  · exact ⟨49391, by norm_num, bridge 1346 49391 (by norm_num) (by norm_num)⟩
  · exact ⟨49451, by norm_num, bridge 1347 49451 (by norm_num) (by norm_num)⟩
  · exact ⟨49499, by norm_num, bridge 1348 49499 (by norm_num) (by norm_num)⟩
  · exact ⟨49549, by norm_num, bridge 1349 49549 (by norm_num) (by norm_num)⟩
  · exact ⟨49603, by norm_num, bridge 1350 49603 (by norm_num) (by norm_num)⟩
  · exact ⟨49663, by norm_num, bridge 1351 49663 (by norm_num) (by norm_num)⟩
  · exact ⟨49727, by norm_num, bridge 1352 49727 (by norm_num) (by norm_num)⟩
  · exact ⟨49783, by norm_num, bridge 1353 49783 (by norm_num) (by norm_num)⟩
  · exact ⟨49823, by norm_num, bridge 1354 49823 (by norm_num) (by norm_num)⟩
  · exact ⟨49891, by norm_num, bridge 1355 49891 (by norm_num) (by norm_num)⟩
  · exact ⟨49937, by norm_num, bridge 1356 49937 (by norm_num) (by norm_num)⟩
  · exact ⟨49991, by norm_num, bridge 1357 49991 (by norm_num) (by norm_num)⟩
  · exact ⟨50047, by norm_num, bridge 1358 50047 (by norm_num) (by norm_num)⟩
  · exact ⟨50101, by norm_num, bridge 1359 50101 (by norm_num) (by norm_num)⟩
  · exact ⟨50159, by norm_num, bridge 1360 50159 (by norm_num) (by norm_num)⟩
  · exact ⟨50221, by norm_num, bridge 1361 50221 (by norm_num) (by norm_num)⟩
  · exact ⟨50273, by norm_num, bridge 1362 50273 (by norm_num) (by norm_num)⟩
  · exact ⟨50321, by norm_num, bridge 1363 50321 (by norm_num) (by norm_num)⟩
  · exact ⟨50377, by norm_num, bridge 1364 50377 (by norm_num) (by norm_num)⟩
  · exact ⟨50441, by norm_num, bridge 1365 50441 (by norm_num) (by norm_num)⟩
  · exact ⟨50497, by norm_num, bridge 1366 50497 (by norm_num) (by norm_num)⟩
  · exact ⟨50543, by norm_num, bridge 1367 50543 (by norm_num) (by norm_num)⟩
  · exact ⟨50599, by norm_num, bridge 1368 50599 (by norm_num) (by norm_num)⟩
  · exact ⟨50671, by norm_num, bridge 1369 50671 (by norm_num) (by norm_num)⟩
  · exact ⟨50723, by norm_num, bridge 1370 50723 (by norm_num) (by norm_num)⟩
  · exact ⟨50767, by norm_num, bridge 1371 50767 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1372 ≤ n ≤ 1411` (explicit witnesses). -/
lemma blk_1372 : ∀ n : ℕ, 1372 ≤ n → n ≤ 1411 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨50821, by norm_num, bridge 1372 50821 (by norm_num) (by norm_num)⟩
  · exact ⟨50891, by norm_num, bridge 1373 50891 (by norm_num) (by norm_num)⟩
  · exact ⟨50951, by norm_num, bridge 1374 50951 (by norm_num) (by norm_num)⟩
  · exact ⟨50989, by norm_num, bridge 1375 50989 (by norm_num) (by norm_num)⟩
  · exact ⟨51043, by norm_num, bridge 1376 51043 (by norm_num) (by norm_num)⟩
  · exact ⟨51109, by norm_num, bridge 1377 51109 (by norm_num) (by norm_num)⟩
  · exact ⟨51157, by norm_num, bridge 1378 51157 (by norm_num) (by norm_num)⟩
  · exact ⟨51217, by norm_num, bridge 1379 51217 (by norm_num) (by norm_num)⟩
  · exact ⟨51283, by norm_num, bridge 1380 51283 (by norm_num) (by norm_num)⟩
  · exact ⟨51329, by norm_num, bridge 1381 51329 (by norm_num) (by norm_num)⟩
  · exact ⟨51383, by norm_num, bridge 1382 51383 (by norm_num) (by norm_num)⟩
  · exact ⟨51437, by norm_num, bridge 1383 51437 (by norm_num) (by norm_num)⟩
  · exact ⟨51503, by norm_num, bridge 1384 51503 (by norm_num) (by norm_num)⟩
  · exact ⟨51551, by norm_num, bridge 1385 51551 (by norm_num) (by norm_num)⟩
  · exact ⟨51607, by norm_num, bridge 1386 51607 (by norm_num) (by norm_num)⟩
  · exact ⟨51659, by norm_num, bridge 1387 51659 (by norm_num) (by norm_num)⟩
  · exact ⟨51713, by norm_num, bridge 1388 51713 (by norm_num) (by norm_num)⟩
  · exact ⟨51769, by norm_num, bridge 1389 51769 (by norm_num) (by norm_num)⟩
  · exact ⟨51827, by norm_num, bridge 1390 51827 (by norm_num) (by norm_num)⟩
  · exact ⟨51893, by norm_num, bridge 1391 51893 (by norm_num) (by norm_num)⟩
  · exact ⟨51941, by norm_num, bridge 1392 51941 (by norm_num) (by norm_num)⟩
  · exact ⟨51991, by norm_num, bridge 1393 51991 (by norm_num) (by norm_num)⟩
  · exact ⟨52051, by norm_num, bridge 1394 52051 (by norm_num) (by norm_num)⟩
  · exact ⟨52103, by norm_num, bridge 1395 52103 (by norm_num) (by norm_num)⟩
  · exact ⟨52163, by norm_num, bridge 1396 52163 (by norm_num) (by norm_num)⟩
  · exact ⟨52223, by norm_num, bridge 1397 52223 (by norm_num) (by norm_num)⟩
  · exact ⟨52289, by norm_num, bridge 1398 52289 (by norm_num) (by norm_num)⟩
  · exact ⟨52361, by norm_num, bridge 1399 52361 (by norm_num) (by norm_num)⟩
  · exact ⟨52387, by norm_num, bridge 1400 52387 (by norm_num) (by norm_num)⟩
  · exact ⟨52453, by norm_num, bridge 1401 52453 (by norm_num) (by norm_num)⟩
  · exact ⟨52501, by norm_num, bridge 1402 52501 (by norm_num) (by norm_num)⟩
  · exact ⟨52553, by norm_num, bridge 1403 52553 (by norm_num) (by norm_num)⟩
  · exact ⟨52609, by norm_num, bridge 1404 52609 (by norm_num) (by norm_num)⟩
  · exact ⟨52667, by norm_num, bridge 1405 52667 (by norm_num) (by norm_num)⟩
  · exact ⟨52721, by norm_num, bridge 1406 52721 (by norm_num) (by norm_num)⟩
  · exact ⟨52783, by norm_num, bridge 1407 52783 (by norm_num) (by norm_num)⟩
  · exact ⟨52837, by norm_num, bridge 1408 52837 (by norm_num) (by norm_num)⟩
  · exact ⟨52901, by norm_num, bridge 1409 52901 (by norm_num) (by norm_num)⟩
  · exact ⟨52951, by norm_num, bridge 1410 52951 (by norm_num) (by norm_num)⟩
  · exact ⟨53003, by norm_num, bridge 1411 53003 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1412 ≤ n ≤ 1451` (explicit witnesses). -/
lemma blk_1412 : ∀ n : ℕ, 1412 ≤ n → n ≤ 1451 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨53069, by norm_num, bridge 1412 53069 (by norm_num) (by norm_num)⟩
  · exact ⟨53117, by norm_num, bridge 1413 53117 (by norm_num) (by norm_num)⟩
  · exact ⟨53171, by norm_num, bridge 1414 53171 (by norm_num) (by norm_num)⟩
  · exact ⟨53231, by norm_num, bridge 1415 53231 (by norm_num) (by norm_num)⟩
  · exact ⟨53299, by norm_num, bridge 1416 53299 (by norm_num) (by norm_num)⟩
  · exact ⟨53353, by norm_num, bridge 1417 53353 (by norm_num) (by norm_num)⟩
  · exact ⟨53401, by norm_num, bridge 1418 53401 (by norm_num) (by norm_num)⟩
  · exact ⟨53479, by norm_num, bridge 1419 53479 (by norm_num) (by norm_num)⟩
  · exact ⟨53527, by norm_num, bridge 1420 53527 (by norm_num) (by norm_num)⟩
  · exact ⟨53569, by norm_num, bridge 1421 53569 (by norm_num) (by norm_num)⟩
  · exact ⟨53623, by norm_num, bridge 1422 53623 (by norm_num) (by norm_num)⟩
  · exact ⟨53681, by norm_num, bridge 1423 53681 (by norm_num) (by norm_num)⟩
  · exact ⟨53759, by norm_num, bridge 1424 53759 (by norm_num) (by norm_num)⟩
  · exact ⟨53813, by norm_num, bridge 1425 53813 (by norm_num) (by norm_num)⟩
  · exact ⟨53857, by norm_num, bridge 1426 53857 (by norm_num) (by norm_num)⟩
  · exact ⟨53917, by norm_num, bridge 1427 53917 (by norm_num) (by norm_num)⟩
  · exact ⟨53987, by norm_num, bridge 1428 53987 (by norm_num) (by norm_num)⟩
  · exact ⟨54037, by norm_num, bridge 1429 54037 (by norm_num) (by norm_num)⟩
  · exact ⟨54083, by norm_num, bridge 1430 54083 (by norm_num) (by norm_num)⟩
  · exact ⟨54133, by norm_num, bridge 1431 54133 (by norm_num) (by norm_num)⟩
  · exact ⟨54193, by norm_num, bridge 1432 54193 (by norm_num) (by norm_num)⟩
  · exact ⟨54251, by norm_num, bridge 1433 54251 (by norm_num) (by norm_num)⟩
  · exact ⟨54311, by norm_num, bridge 1434 54311 (by norm_num) (by norm_num)⟩
  · exact ⟨54361, by norm_num, bridge 1435 54361 (by norm_num) (by norm_num)⟩
  · exact ⟨54419, by norm_num, bridge 1436 54419 (by norm_num) (by norm_num)⟩
  · exact ⟨54493, by norm_num, bridge 1437 54493 (by norm_num) (by norm_num)⟩
  · exact ⟨54539, by norm_num, bridge 1438 54539 (by norm_num) (by norm_num)⟩
  · exact ⟨54601, by norm_num, bridge 1439 54601 (by norm_num) (by norm_num)⟩
  · exact ⟨54647, by norm_num, bridge 1440 54647 (by norm_num) (by norm_num)⟩
  · exact ⟨54709, by norm_num, bridge 1441 54709 (by norm_num) (by norm_num)⟩
  · exact ⟨54767, by norm_num, bridge 1442 54767 (by norm_num) (by norm_num)⟩
  · exact ⟨54829, by norm_num, bridge 1443 54829 (by norm_num) (by norm_num)⟩
  · exact ⟨54877, by norm_num, bridge 1444 54877 (by norm_num) (by norm_num)⟩
  · exact ⟨54941, by norm_num, bridge 1445 54941 (by norm_num) (by norm_num)⟩
  · exact ⟨55001, by norm_num, bridge 1446 55001 (by norm_num) (by norm_num)⟩
  · exact ⟨55049, by norm_num, bridge 1447 55049 (by norm_num) (by norm_num)⟩
  · exact ⟨55103, by norm_num, bridge 1448 55103 (by norm_num) (by norm_num)⟩
  · exact ⟨55163, by norm_num, bridge 1449 55163 (by norm_num) (by norm_num)⟩
  · exact ⟨55217, by norm_num, bridge 1450 55217 (by norm_num) (by norm_num)⟩
  · exact ⟨55291, by norm_num, bridge 1451 55291 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1452 ≤ n ≤ 1491` (explicit witnesses). -/
lemma blk_1452 : ∀ n : ℕ, 1452 ≤ n → n ≤ 1491 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨55331, by norm_num, bridge 1452 55331 (by norm_num) (by norm_num)⟩
  · exact ⟨55399, by norm_num, bridge 1453 55399 (by norm_num) (by norm_num)⟩
  · exact ⟨55457, by norm_num, bridge 1454 55457 (by norm_num) (by norm_num)⟩
  · exact ⟨55501, by norm_num, bridge 1455 55501 (by norm_num) (by norm_num)⟩
  · exact ⟨55579, by norm_num, bridge 1456 55579 (by norm_num) (by norm_num)⟩
  · exact ⟨55619, by norm_num, bridge 1457 55619 (by norm_num) (by norm_num)⟩
  · exact ⟨55673, by norm_num, bridge 1458 55673 (by norm_num) (by norm_num)⟩
  · exact ⟨55733, by norm_num, bridge 1459 55733 (by norm_num) (by norm_num)⟩
  · exact ⟨55787, by norm_num, bridge 1460 55787 (by norm_num) (by norm_num)⟩
  · exact ⟨55849, by norm_num, bridge 1461 55849 (by norm_num) (by norm_num)⟩
  · exact ⟨55903, by norm_num, bridge 1462 55903 (by norm_num) (by norm_num)⟩
  · exact ⟨55967, by norm_num, bridge 1463 55967 (by norm_num) (by norm_num)⟩
  · exact ⟨56039, by norm_num, bridge 1464 56039 (by norm_num) (by norm_num)⟩
  · exact ⟨56081, by norm_num, bridge 1465 56081 (by norm_num) (by norm_num)⟩
  · exact ⟨56131, by norm_num, bridge 1466 56131 (by norm_num) (by norm_num)⟩
  · exact ⟨56197, by norm_num, bridge 1467 56197 (by norm_num) (by norm_num)⟩
  · exact ⟨56249, by norm_num, bridge 1468 56249 (by norm_num) (by norm_num)⟩
  · exact ⟨56311, by norm_num, bridge 1469 56311 (by norm_num) (by norm_num)⟩
  · exact ⟨56369, by norm_num, bridge 1470 56369 (by norm_num) (by norm_num)⟩
  · exact ⟨56431, by norm_num, bridge 1471 56431 (by norm_num) (by norm_num)⟩
  · exact ⟨56477, by norm_num, bridge 1472 56477 (by norm_num) (by norm_num)⟩
  · exact ⟨56543, by norm_num, bridge 1473 56543 (by norm_num) (by norm_num)⟩
  · exact ⟨56591, by norm_num, bridge 1474 56591 (by norm_num) (by norm_num)⟩
  · exact ⟨56659, by norm_num, bridge 1475 56659 (by norm_num) (by norm_num)⟩
  · exact ⟨56711, by norm_num, bridge 1476 56711 (by norm_num) (by norm_num)⟩
  · exact ⟨56767, by norm_num, bridge 1477 56767 (by norm_num) (by norm_num)⟩
  · exact ⟨56827, by norm_num, bridge 1478 56827 (by norm_num) (by norm_num)⟩
  · exact ⟨56891, by norm_num, bridge 1479 56891 (by norm_num) (by norm_num)⟩
  · exact ⟨56941, by norm_num, bridge 1480 56941 (by norm_num) (by norm_num)⟩
  · exact ⟨56999, by norm_num, bridge 1481 56999 (by norm_num) (by norm_num)⟩
  · exact ⟨57059, by norm_num, bridge 1482 57059 (by norm_num) (by norm_num)⟩
  · exact ⟨57119, by norm_num, bridge 1483 57119 (by norm_num) (by norm_num)⟩
  · exact ⟨57173, by norm_num, bridge 1484 57173 (by norm_num) (by norm_num)⟩
  · exact ⟨57241, by norm_num, bridge 1485 57241 (by norm_num) (by norm_num)⟩
  · exact ⟨57287, by norm_num, bridge 1486 57287 (by norm_num) (by norm_num)⟩
  · exact ⟨57347, by norm_num, bridge 1487 57347 (by norm_num) (by norm_num)⟩
  · exact ⟨57413, by norm_num, bridge 1488 57413 (by norm_num) (by norm_num)⟩
  · exact ⟨57457, by norm_num, bridge 1489 57457 (by norm_num) (by norm_num)⟩
  · exact ⟨57527, by norm_num, bridge 1490 57527 (by norm_num) (by norm_num)⟩
  · exact ⟨57587, by norm_num, bridge 1491 57587 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1492 ≤ n ≤ 1531` (explicit witnesses). -/
lemma blk_1492 : ∀ n : ℕ, 1492 ≤ n → n ≤ 1531 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨57637, by norm_num, bridge 1492 57637 (by norm_num) (by norm_num)⟩
  · exact ⟨57689, by norm_num, bridge 1493 57689 (by norm_num) (by norm_num)⟩
  · exact ⟨57751, by norm_num, bridge 1494 57751 (by norm_num) (by norm_num)⟩
  · exact ⟨57809, by norm_num, bridge 1495 57809 (by norm_num) (by norm_num)⟩
  · exact ⟨57881, by norm_num, bridge 1496 57881 (by norm_num) (by norm_num)⟩
  · exact ⟨57923, by norm_num, bridge 1497 57923 (by norm_num) (by norm_num)⟩
  · exact ⟨57991, by norm_num, bridge 1498 57991 (by norm_num) (by norm_num)⟩
  · exact ⟨58043, by norm_num, bridge 1499 58043 (by norm_num) (by norm_num)⟩
  · exact ⟨58099, by norm_num, bridge 1500 58099 (by norm_num) (by norm_num)⟩
  · exact ⟨58153, by norm_num, bridge 1501 58153 (by norm_num) (by norm_num)⟩
  · exact ⟨58211, by norm_num, bridge 1502 58211 (by norm_num) (by norm_num)⟩
  · exact ⟨58271, by norm_num, bridge 1503 58271 (by norm_num) (by norm_num)⟩
  · exact ⟨58337, by norm_num, bridge 1504 58337 (by norm_num) (by norm_num)⟩
  · exact ⟨58391, by norm_num, bridge 1505 58391 (by norm_num) (by norm_num)⟩
  · exact ⟨58451, by norm_num, bridge 1506 58451 (by norm_num) (by norm_num)⟩
  · exact ⟨58511, by norm_num, bridge 1507 58511 (by norm_num) (by norm_num)⟩
  · exact ⟨58567, by norm_num, bridge 1508 58567 (by norm_num) (by norm_num)⟩
  · exact ⟨58631, by norm_num, bridge 1509 58631 (by norm_num) (by norm_num)⟩
  · exact ⟨58679, by norm_num, bridge 1510 58679 (by norm_num) (by norm_num)⟩
  · exact ⟨58741, by norm_num, bridge 1511 58741 (by norm_num) (by norm_num)⟩
  · exact ⟨58831, by norm_num, bridge 1512 58831 (by norm_num) (by norm_num)⟩
  · exact ⟨58889, by norm_num, bridge 1513 58889 (by norm_num) (by norm_num)⟩
  · exact ⟨58913, by norm_num, bridge 1514 58913 (by norm_num) (by norm_num)⟩
  · exact ⟨58979, by norm_num, bridge 1515 58979 (by norm_num) (by norm_num)⟩
  · exact ⟨59029, by norm_num, bridge 1516 59029 (by norm_num) (by norm_num)⟩
  · exact ⟨59093, by norm_num, bridge 1517 59093 (by norm_num) (by norm_num)⟩
  · exact ⟨59149, by norm_num, bridge 1518 59149 (by norm_num) (by norm_num)⟩
  · exact ⟨59207, by norm_num, bridge 1519 59207 (by norm_num) (by norm_num)⟩
  · exact ⟨59263, by norm_num, bridge 1520 59263 (by norm_num) (by norm_num)⟩
  · exact ⟨59333, by norm_num, bridge 1521 59333 (by norm_num) (by norm_num)⟩
  · exact ⟨59387, by norm_num, bridge 1522 59387 (by norm_num) (by norm_num)⟩
  · exact ⟨59441, by norm_num, bridge 1523 59441 (by norm_num) (by norm_num)⟩
  · exact ⟨59497, by norm_num, bridge 1524 59497 (by norm_num) (by norm_num)⟩
  · exact ⟨59557, by norm_num, bridge 1525 59557 (by norm_num) (by norm_num)⟩
  · exact ⟨59617, by norm_num, bridge 1526 59617 (by norm_num) (by norm_num)⟩
  · exact ⟨59671, by norm_num, bridge 1527 59671 (by norm_num) (by norm_num)⟩
  · exact ⟨59729, by norm_num, bridge 1528 59729 (by norm_num) (by norm_num)⟩
  · exact ⟨59791, by norm_num, bridge 1529 59791 (by norm_num) (by norm_num)⟩
  · exact ⟨59863, by norm_num, bridge 1530 59863 (by norm_num) (by norm_num)⟩
  · exact ⟨59921, by norm_num, bridge 1531 59921 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1532 ≤ n ≤ 1571` (explicit witnesses). -/
lemma blk_1532 : ∀ n : ℕ, 1532 ≤ n → n ≤ 1571 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨59971, by norm_num, bridge 1532 59971 (by norm_num) (by norm_num)⟩
  · exact ⟨60029, by norm_num, bridge 1533 60029 (by norm_num) (by norm_num)⟩
  · exact ⟨60083, by norm_num, bridge 1534 60083 (by norm_num) (by norm_num)⟩
  · exact ⟨60149, by norm_num, bridge 1535 60149 (by norm_num) (by norm_num)⟩
  · exact ⟨60209, by norm_num, bridge 1536 60209 (by norm_num) (by norm_num)⟩
  · exact ⟨60259, by norm_num, bridge 1537 60259 (by norm_num) (by norm_num)⟩
  · exact ⟨60317, by norm_num, bridge 1538 60317 (by norm_num) (by norm_num)⟩
  · exact ⟨60383, by norm_num, bridge 1539 60383 (by norm_num) (by norm_num)⟩
  · exact ⟨60443, by norm_num, bridge 1540 60443 (by norm_num) (by norm_num)⟩
  · exact ⟨60493, by norm_num, bridge 1541 60493 (by norm_num) (by norm_num)⟩
  · exact ⟨60589, by norm_num, bridge 1542 60589 (by norm_num) (by norm_num)⟩
  · exact ⟨60611, by norm_num, bridge 1543 60611 (by norm_num) (by norm_num)⟩
  · exact ⟨60679, by norm_num, bridge 1544 60679 (by norm_num) (by norm_num)⟩
  · exact ⟨60733, by norm_num, bridge 1545 60733 (by norm_num) (by norm_num)⟩
  · exact ⟨60793, by norm_num, bridge 1546 60793 (by norm_num) (by norm_num)⟩
  · exact ⟨60859, by norm_num, bridge 1547 60859 (by norm_num) (by norm_num)⟩
  · exact ⟨60913, by norm_num, bridge 1548 60913 (by norm_num) (by norm_num)⟩
  · exact ⟨61001, by norm_num, bridge 1549 61001 (by norm_num) (by norm_num)⟩
  · exact ⟨61027, by norm_num, bridge 1550 61027 (by norm_num) (by norm_num)⟩
  · exact ⟨61091, by norm_num, bridge 1551 61091 (by norm_num) (by norm_num)⟩
  · exact ⟨61151, by norm_num, bridge 1552 61151 (by norm_num) (by norm_num)⟩
  · exact ⟨61211, by norm_num, bridge 1553 61211 (by norm_num) (by norm_num)⟩
  · exact ⟨61261, by norm_num, bridge 1554 61261 (by norm_num) (by norm_num)⟩
  · exact ⟨61331, by norm_num, bridge 1555 61331 (by norm_num) (by norm_num)⟩
  · exact ⟨61379, by norm_num, bridge 1556 61379 (by norm_num) (by norm_num)⟩
  · exact ⟨61441, by norm_num, bridge 1557 61441 (by norm_num) (by norm_num)⟩
  · exact ⟨61507, by norm_num, bridge 1558 61507 (by norm_num) (by norm_num)⟩
  · exact ⟨61559, by norm_num, bridge 1559 61559 (by norm_num) (by norm_num)⟩
  · exact ⟨61627, by norm_num, bridge 1560 61627 (by norm_num) (by norm_num)⟩
  · exact ⟨61681, by norm_num, bridge 1561 61681 (by norm_num) (by norm_num)⟩
  · exact ⟨61751, by norm_num, bridge 1562 61751 (by norm_num) (by norm_num)⟩
  · exact ⟨61813, by norm_num, bridge 1563 61813 (by norm_num) (by norm_num)⟩
  · exact ⟨61861, by norm_num, bridge 1564 61861 (by norm_num) (by norm_num)⟩
  · exact ⟨61927, by norm_num, bridge 1565 61927 (by norm_num) (by norm_num)⟩
  · exact ⟨61979, by norm_num, bridge 1566 61979 (by norm_num) (by norm_num)⟩
  · exact ⟨62039, by norm_num, bridge 1567 62039 (by norm_num) (by norm_num)⟩
  · exact ⟨62099, by norm_num, bridge 1568 62099 (by norm_num) (by norm_num)⟩
  · exact ⟨62171, by norm_num, bridge 1569 62171 (by norm_num) (by norm_num)⟩
  · exact ⟨62213, by norm_num, bridge 1570 62213 (by norm_num) (by norm_num)⟩
  · exact ⟨62273, by norm_num, bridge 1571 62273 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1572 ≤ n ≤ 1611` (explicit witnesses). -/
lemma blk_1572 : ∀ n : ℕ, 1572 ≤ n → n ≤ 1611 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨62347, by norm_num, bridge 1572 62347 (by norm_num) (by norm_num)⟩
  · exact ⟨62401, by norm_num, bridge 1573 62401 (by norm_num) (by norm_num)⟩
  · exact ⟨62459, by norm_num, bridge 1574 62459 (by norm_num) (by norm_num)⟩
  · exact ⟨62507, by norm_num, bridge 1575 62507 (by norm_num) (by norm_num)⟩
  · exact ⟨62581, by norm_num, bridge 1576 62581 (by norm_num) (by norm_num)⟩
  · exact ⟨62627, by norm_num, bridge 1577 62627 (by norm_num) (by norm_num)⟩
  · exact ⟨62687, by norm_num, bridge 1578 62687 (by norm_num) (by norm_num)⟩
  · exact ⟨62753, by norm_num, bridge 1579 62753 (by norm_num) (by norm_num)⟩
  · exact ⟨62819, by norm_num, bridge 1580 62819 (by norm_num) (by norm_num)⟩
  · exact ⟨62869, by norm_num, bridge 1581 62869 (by norm_num) (by norm_num)⟩
  · exact ⟨62927, by norm_num, bridge 1582 62927 (by norm_num) (by norm_num)⟩
  · exact ⟨62983, by norm_num, bridge 1583 62983 (by norm_num) (by norm_num)⟩
  · exact ⟨63059, by norm_num, bridge 1584 63059 (by norm_num) (by norm_num)⟩
  · exact ⟨63103, by norm_num, bridge 1585 63103 (by norm_num) (by norm_num)⟩
  · exact ⟨63179, by norm_num, bridge 1586 63179 (by norm_num) (by norm_num)⟩
  · exact ⟨63241, by norm_num, bridge 1587 63241 (by norm_num) (by norm_num)⟩
  · exact ⟨63299, by norm_num, bridge 1588 63299 (by norm_num) (by norm_num)⟩
  · exact ⟨63347, by norm_num, bridge 1589 63347 (by norm_num) (by norm_num)⟩
  · exact ⟨63409, by norm_num, bridge 1590 63409 (by norm_num) (by norm_num)⟩
  · exact ⟨63463, by norm_num, bridge 1591 63463 (by norm_num) (by norm_num)⟩
  · exact ⟨63521, by norm_num, bridge 1592 63521 (by norm_num) (by norm_num)⟩
  · exact ⟨63587, by norm_num, bridge 1593 63587 (by norm_num) (by norm_num)⟩
  · exact ⟨63647, by norm_num, bridge 1594 63647 (by norm_num) (by norm_num)⟩
  · exact ⟨63703, by norm_num, bridge 1595 63703 (by norm_num) (by norm_num)⟩
  · exact ⟨63761, by norm_num, bridge 1596 63761 (by norm_num) (by norm_num)⟩
  · exact ⟨63823, by norm_num, bridge 1597 63823 (by norm_num) (by norm_num)⟩
  · exact ⟨63901, by norm_num, bridge 1598 63901 (by norm_num) (by norm_num)⟩
  · exact ⟨63949, by norm_num, bridge 1599 63949 (by norm_num) (by norm_num)⟩
  · exact ⟨64007, by norm_num, bridge 1600 64007 (by norm_num) (by norm_num)⟩
  · exact ⟨64063, by norm_num, bridge 1601 64063 (by norm_num) (by norm_num)⟩
  · exact ⟨64123, by norm_num, bridge 1602 64123 (by norm_num) (by norm_num)⟩
  · exact ⟨64187, by norm_num, bridge 1603 64187 (by norm_num) (by norm_num)⟩
  · exact ⟨64271, by norm_num, bridge 1604 64271 (by norm_num) (by norm_num)⟩
  · exact ⟨64301, by norm_num, bridge 1605 64301 (by norm_num) (by norm_num)⟩
  · exact ⟨64373, by norm_num, bridge 1606 64373 (by norm_num) (by norm_num)⟩
  · exact ⟨64433, by norm_num, bridge 1607 64433 (by norm_num) (by norm_num)⟩
  · exact ⟨64483, by norm_num, bridge 1608 64483 (by norm_num) (by norm_num)⟩
  · exact ⟨64553, by norm_num, bridge 1609 64553 (by norm_num) (by norm_num)⟩
  · exact ⟨64601, by norm_num, bridge 1610 64601 (by norm_num) (by norm_num)⟩
  · exact ⟨64663, by norm_num, bridge 1611 64663 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1612 ≤ n ≤ 1651` (explicit witnesses). -/
lemma blk_1612 : ∀ n : ℕ, 1612 ≤ n → n ≤ 1651 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨64747, by norm_num, bridge 1612 64747 (by norm_num) (by norm_num)⟩
  · exact ⟨64783, by norm_num, bridge 1613 64783 (by norm_num) (by norm_num)⟩
  · exact ⟨64849, by norm_num, bridge 1614 64849 (by norm_num) (by norm_num)⟩
  · exact ⟨64919, by norm_num, bridge 1615 64919 (by norm_num) (by norm_num)⟩
  · exact ⟨64969, by norm_num, bridge 1616 64969 (by norm_num) (by norm_num)⟩
  · exact ⟨65027, by norm_num, bridge 1617 65027 (by norm_num) (by norm_num)⟩
  · exact ⟨65089, by norm_num, bridge 1618 65089 (by norm_num) (by norm_num)⟩
  · exact ⟨65147, by norm_num, bridge 1619 65147 (by norm_num) (by norm_num)⟩
  · exact ⟨65213, by norm_num, bridge 1620 65213 (by norm_num) (by norm_num)⟩
  · exact ⟨65267, by norm_num, bridge 1621 65267 (by norm_num) (by norm_num)⟩
  · exact ⟨65327, by norm_num, bridge 1622 65327 (by norm_num) (by norm_num)⟩
  · exact ⟨65393, by norm_num, bridge 1623 65393 (by norm_num) (by norm_num)⟩
  · exact ⟨65447, by norm_num, bridge 1624 65447 (by norm_num) (by norm_num)⟩
  · exact ⟨65519, by norm_num, bridge 1625 65519 (by norm_num) (by norm_num)⟩
  · exact ⟨65579, by norm_num, bridge 1626 65579 (by norm_num) (by norm_num)⟩
  · exact ⟨65629, by norm_num, bridge 1627 65629 (by norm_num) (by norm_num)⟩
  · exact ⟨65699, by norm_num, bridge 1628 65699 (by norm_num) (by norm_num)⟩
  · exact ⟨65761, by norm_num, bridge 1629 65761 (by norm_num) (by norm_num)⟩
  · exact ⟨65809, by norm_num, bridge 1630 65809 (by norm_num) (by norm_num)⟩
  · exact ⟨65881, by norm_num, bridge 1631 65881 (by norm_num) (by norm_num)⟩
  · exact ⟨65951, by norm_num, bridge 1632 65951 (by norm_num) (by norm_num)⟩
  · exact ⟨65993, by norm_num, bridge 1633 65993 (by norm_num) (by norm_num)⟩
  · exact ⟨66067, by norm_num, bridge 1634 66067 (by norm_num) (by norm_num)⟩
  · exact ⟨66137, by norm_num, bridge 1635 66137 (by norm_num) (by norm_num)⟩
  · exact ⟨66173, by norm_num, bridge 1636 66173 (by norm_num) (by norm_num)⟩
  · exact ⟨66239, by norm_num, bridge 1637 66239 (by norm_num) (by norm_num)⟩
  · exact ⟨66301, by norm_num, bridge 1638 66301 (by norm_num) (by norm_num)⟩
  · exact ⟨66359, by norm_num, bridge 1639 66359 (by norm_num) (by norm_num)⟩
  · exact ⟨66431, by norm_num, bridge 1640 66431 (by norm_num) (by norm_num)⟩
  · exact ⟨66491, by norm_num, bridge 1641 66491 (by norm_num) (by norm_num)⟩
  · exact ⟨66541, by norm_num, bridge 1642 66541 (by norm_num) (by norm_num)⟩
  · exact ⟨66601, by norm_num, bridge 1643 66601 (by norm_num) (by norm_num)⟩
  · exact ⟨66683, by norm_num, bridge 1644 66683 (by norm_num) (by norm_num)⟩
  · exact ⟨66721, by norm_num, bridge 1645 66721 (by norm_num) (by norm_num)⟩
  · exact ⟨66791, by norm_num, bridge 1646 66791 (by norm_num) (by norm_num)⟩
  · exact ⟨66841, by norm_num, bridge 1647 66841 (by norm_num) (by norm_num)⟩
  · exact ⟨66919, by norm_num, bridge 1648 66919 (by norm_num) (by norm_num)⟩
  · exact ⟨66973, by norm_num, bridge 1649 66973 (by norm_num) (by norm_num)⟩
  · exact ⟨67033, by norm_num, bridge 1650 67033 (by norm_num) (by norm_num)⟩
  · exact ⟨67103, by norm_num, bridge 1651 67103 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1652 ≤ n ≤ 1691` (explicit witnesses). -/
lemma blk_1652 : ∀ n : ℕ, 1652 ≤ n → n ≤ 1691 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨67153, by norm_num, bridge 1652 67153 (by norm_num) (by norm_num)⟩
  · exact ⟨67211, by norm_num, bridge 1653 67211 (by norm_num) (by norm_num)⟩
  · exact ⟨67271, by norm_num, bridge 1654 67271 (by norm_num) (by norm_num)⟩
  · exact ⟨67339, by norm_num, bridge 1655 67339 (by norm_num) (by norm_num)⟩
  · exact ⟨67391, by norm_num, bridge 1656 67391 (by norm_num) (by norm_num)⟩
  · exact ⟨67453, by norm_num, bridge 1657 67453 (by norm_num) (by norm_num)⟩
  · exact ⟨67523, by norm_num, bridge 1658 67523 (by norm_num) (by norm_num)⟩
  · exact ⟨67577, by norm_num, bridge 1659 67577 (by norm_num) (by norm_num)⟩
  · exact ⟨67651, by norm_num, bridge 1660 67651 (by norm_num) (by norm_num)⟩
  · exact ⟨67699, by norm_num, bridge 1661 67699 (by norm_num) (by norm_num)⟩
  · exact ⟨67757, by norm_num, bridge 1662 67757 (by norm_num) (by norm_num)⟩
  · exact ⟨67819, by norm_num, bridge 1663 67819 (by norm_num) (by norm_num)⟩
  · exact ⟨67883, by norm_num, bridge 1664 67883 (by norm_num) (by norm_num)⟩
  · exact ⟨67943, by norm_num, bridge 1665 67943 (by norm_num) (by norm_num)⟩
  · exact ⟨68023, by norm_num, bridge 1666 68023 (by norm_num) (by norm_num)⟩
  · exact ⟨68071, by norm_num, bridge 1667 68071 (by norm_num) (by norm_num)⟩
  · exact ⟨68141, by norm_num, bridge 1668 68141 (by norm_num) (by norm_num)⟩
  · exact ⟨68207, by norm_num, bridge 1669 68207 (by norm_num) (by norm_num)⟩
  · exact ⟨68261, by norm_num, bridge 1670 68261 (by norm_num) (by norm_num)⟩
  · exact ⟨68311, by norm_num, bridge 1671 68311 (by norm_num) (by norm_num)⟩
  · exact ⟨68371, by norm_num, bridge 1672 68371 (by norm_num) (by norm_num)⟩
  · exact ⟨68437, by norm_num, bridge 1673 68437 (by norm_num) (by norm_num)⟩
  · exact ⟨68491, by norm_num, bridge 1674 68491 (by norm_num) (by norm_num)⟩
  · exact ⟨68567, by norm_num, bridge 1675 68567 (by norm_num) (by norm_num)⟩
  · exact ⟨68633, by norm_num, bridge 1676 68633 (by norm_num) (by norm_num)⟩
  · exact ⟨68683, by norm_num, bridge 1677 68683 (by norm_num) (by norm_num)⟩
  · exact ⟨68737, by norm_num, bridge 1678 68737 (by norm_num) (by norm_num)⟩
  · exact ⟨68813, by norm_num, bridge 1679 68813 (by norm_num) (by norm_num)⟩
  · exact ⟨68863, by norm_num, bridge 1680 68863 (by norm_num) (by norm_num)⟩
  · exact ⟨68927, by norm_num, bridge 1681 68927 (by norm_num) (by norm_num)⟩
  · exact ⟨68993, by norm_num, bridge 1682 68993 (by norm_num) (by norm_num)⟩
  · exact ⟨69061, by norm_num, bridge 1683 69061 (by norm_num) (by norm_num)⟩
  · exact ⟨69109, by norm_num, bridge 1684 69109 (by norm_num) (by norm_num)⟩
  · exact ⟨69191, by norm_num, bridge 1685 69191 (by norm_num) (by norm_num)⟩
  · exact ⟨69233, by norm_num, bridge 1686 69233 (by norm_num) (by norm_num)⟩
  · exact ⟨69313, by norm_num, bridge 1687 69313 (by norm_num) (by norm_num)⟩
  · exact ⟨69371, by norm_num, bridge 1688 69371 (by norm_num) (by norm_num)⟩
  · exact ⟨69427, by norm_num, bridge 1689 69427 (by norm_num) (by norm_num)⟩
  · exact ⟨69481, by norm_num, bridge 1690 69481 (by norm_num) (by norm_num)⟩
  · exact ⟨69539, by norm_num, bridge 1691 69539 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1692 ≤ n ≤ 1731` (explicit witnesses). -/
lemma blk_1692 : ∀ n : ℕ, 1692 ≤ n → n ≤ 1731 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨69623, by norm_num, bridge 1692 69623 (by norm_num) (by norm_num)⟩
  · exact ⟨69661, by norm_num, bridge 1693 69661 (by norm_num) (by norm_num)⟩
  · exact ⟨69737, by norm_num, bridge 1694 69737 (by norm_num) (by norm_num)⟩
  · exact ⟨69809, by norm_num, bridge 1695 69809 (by norm_num) (by norm_num)⟩
  · exact ⟨69847, by norm_num, bridge 1696 69847 (by norm_num) (by norm_num)⟩
  · exact ⟨69911, by norm_num, bridge 1697 69911 (by norm_num) (by norm_num)⟩
  · exact ⟨69991, by norm_num, bridge 1698 69991 (by norm_num) (by norm_num)⟩
  · exact ⟨70039, by norm_num, bridge 1699 70039 (by norm_num) (by norm_num)⟩
  · exact ⟨70099, by norm_num, bridge 1700 70099 (by norm_num) (by norm_num)⟩
  · exact ⟨70157, by norm_num, bridge 1701 70157 (by norm_num) (by norm_num)⟩
  · exact ⟨70223, by norm_num, bridge 1702 70223 (by norm_num) (by norm_num)⟩
  · exact ⟨70289, by norm_num, bridge 1703 70289 (by norm_num) (by norm_num)⟩
  · exact ⟨70351, by norm_num, bridge 1704 70351 (by norm_num) (by norm_num)⟩
  · exact ⟨70423, by norm_num, bridge 1705 70423 (by norm_num) (by norm_num)⟩
  · exact ⟨70481, by norm_num, bridge 1706 70481 (by norm_num) (by norm_num)⟩
  · exact ⟨70529, by norm_num, bridge 1707 70529 (by norm_num) (by norm_num)⟩
  · exact ⟨70589, by norm_num, bridge 1708 70589 (by norm_num) (by norm_num)⟩
  · exact ⟨70657, by norm_num, bridge 1709 70657 (by norm_num) (by norm_num)⟩
  · exact ⟨70717, by norm_num, bridge 1710 70717 (by norm_num) (by norm_num)⟩
  · exact ⟨70783, by norm_num, bridge 1711 70783 (by norm_num) (by norm_num)⟩
  · exact ⟨70841, by norm_num, bridge 1712 70841 (by norm_num) (by norm_num)⟩
  · exact ⟨70901, by norm_num, bridge 1713 70901 (by norm_num) (by norm_num)⟩
  · exact ⟨70969, by norm_num, bridge 1714 70969 (by norm_num) (by norm_num)⟩
  · exact ⟨71023, by norm_num, bridge 1715 71023 (by norm_num) (by norm_num)⟩
  · exact ⟨71089, by norm_num, bridge 1716 71089 (by norm_num) (by norm_num)⟩
  · exact ⟨71147, by norm_num, bridge 1717 71147 (by norm_num) (by norm_num)⟩
  · exact ⟨71209, by norm_num, bridge 1718 71209 (by norm_num) (by norm_num)⟩
  · exact ⟨71287, by norm_num, bridge 1719 71287 (by norm_num) (by norm_num)⟩
  · exact ⟨71339, by norm_num, bridge 1720 71339 (by norm_num) (by norm_num)⟩
  · exact ⟨71399, by norm_num, bridge 1721 71399 (by norm_num) (by norm_num)⟩
  · exact ⟨71471, by norm_num, bridge 1722 71471 (by norm_num) (by norm_num)⟩
  · exact ⟨71527, by norm_num, bridge 1723 71527 (by norm_num) (by norm_num)⟩
  · exact ⟨71593, by norm_num, bridge 1724 71593 (by norm_num) (by norm_num)⟩
  · exact ⟨71647, by norm_num, bridge 1725 71647 (by norm_num) (by norm_num)⟩
  · exact ⟨71707, by norm_num, bridge 1726 71707 (by norm_num) (by norm_num)⟩
  · exact ⟨71777, by norm_num, bridge 1727 71777 (by norm_num) (by norm_num)⟩
  · exact ⟨71837, by norm_num, bridge 1728 71837 (by norm_num) (by norm_num)⟩
  · exact ⟨71899, by norm_num, bridge 1729 71899 (by norm_num) (by norm_num)⟩
  · exact ⟨71963, by norm_num, bridge 1730 71963 (by norm_num) (by norm_num)⟩
  · exact ⟨72019, by norm_num, bridge 1731 72019 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1732 ≤ n ≤ 1771` (explicit witnesses). -/
lemma blk_1732 : ∀ n : ℕ, 1732 ≤ n → n ≤ 1771 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨72089, by norm_num, bridge 1732 72089 (by norm_num) (by norm_num)⟩
  · exact ⟨72161, by norm_num, bridge 1733 72161 (by norm_num) (by norm_num)⟩
  · exact ⟨72211, by norm_num, bridge 1734 72211 (by norm_num) (by norm_num)⟩
  · exact ⟨72269, by norm_num, bridge 1735 72269 (by norm_num) (by norm_num)⟩
  · exact ⟨72337, by norm_num, bridge 1736 72337 (by norm_num) (by norm_num)⟩
  · exact ⟨72421, by norm_num, bridge 1737 72421 (by norm_num) (by norm_num)⟩
  · exact ⟨72461, by norm_num, bridge 1738 72461 (by norm_num) (by norm_num)⟩
  · exact ⟨72533, by norm_num, bridge 1739 72533 (by norm_num) (by norm_num)⟩
  · exact ⟨72613, by norm_num, bridge 1740 72613 (by norm_num) (by norm_num)⟩
  · exact ⟨72647, by norm_num, bridge 1741 72647 (by norm_num) (by norm_num)⟩
  · exact ⟨72707, by norm_num, bridge 1742 72707 (by norm_num) (by norm_num)⟩
  · exact ⟨72797, by norm_num, bridge 1743 72797 (by norm_num) (by norm_num)⟩
  · exact ⟨72859, by norm_num, bridge 1744 72859 (by norm_num) (by norm_num)⟩
  · exact ⟨72901, by norm_num, bridge 1745 72901 (by norm_num) (by norm_num)⟩
  · exact ⟨72959, by norm_num, bridge 1746 72959 (by norm_num) (by norm_num)⟩
  · exact ⟨73037, by norm_num, bridge 1747 73037 (by norm_num) (by norm_num)⟩
  · exact ⟨73091, by norm_num, bridge 1748 73091 (by norm_num) (by norm_num)⟩
  · exact ⟨73181, by norm_num, bridge 1749 73181 (by norm_num) (by norm_num)⟩
  · exact ⟨73237, by norm_num, bridge 1750 73237 (by norm_num) (by norm_num)⟩
  · exact ⟨73277, by norm_num, bridge 1751 73277 (by norm_num) (by norm_num)⟩
  · exact ⟨73351, by norm_num, bridge 1752 73351 (by norm_num) (by norm_num)⟩
  · exact ⟨73417, by norm_num, bridge 1753 73417 (by norm_num) (by norm_num)⟩
  · exact ⟨73459, by norm_num, bridge 1754 73459 (by norm_num) (by norm_num)⟩
  · exact ⟨73523, by norm_num, bridge 1755 73523 (by norm_num) (by norm_num)⟩
  · exact ⟨73589, by norm_num, bridge 1756 73589 (by norm_num) (by norm_num)⟩
  · exact ⟨73651, by norm_num, bridge 1757 73651 (by norm_num) (by norm_num)⟩
  · exact ⟨73721, by norm_num, bridge 1758 73721 (by norm_num) (by norm_num)⟩
  · exact ⟨73783, by norm_num, bridge 1759 73783 (by norm_num) (by norm_num)⟩
  · exact ⟨73847, by norm_num, bridge 1760 73847 (by norm_num) (by norm_num)⟩
  · exact ⟨73907, by norm_num, bridge 1761 73907 (by norm_num) (by norm_num)⟩
  · exact ⟨73973, by norm_num, bridge 1762 73973 (by norm_num) (by norm_num)⟩
  · exact ⟨74027, by norm_num, bridge 1763 74027 (by norm_num) (by norm_num)⟩
  · exact ⟨74093, by norm_num, bridge 1764 74093 (by norm_num) (by norm_num)⟩
  · exact ⟨74159, by norm_num, bridge 1765 74159 (by norm_num) (by norm_num)⟩
  · exact ⟨74219, by norm_num, bridge 1766 74219 (by norm_num) (by norm_num)⟩
  · exact ⟨74279, by norm_num, bridge 1767 74279 (by norm_num) (by norm_num)⟩
  · exact ⟨74353, by norm_num, bridge 1768 74353 (by norm_num) (by norm_num)⟩
  · exact ⟨74411, by norm_num, bridge 1769 74411 (by norm_num) (by norm_num)⟩
  · exact ⟨74471, by norm_num, bridge 1770 74471 (by norm_num) (by norm_num)⟩
  · exact ⟨74531, by norm_num, bridge 1771 74531 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1772 ≤ n ≤ 1811` (explicit witnesses). -/
lemma blk_1772 : ∀ n : ℕ, 1772 ≤ n → n ≤ 1811 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨74597, by norm_num, bridge 1772 74597 (by norm_num) (by norm_num)⟩
  · exact ⟨74687, by norm_num, bridge 1773 74687 (by norm_num) (by norm_num)⟩
  · exact ⟨74719, by norm_num, bridge 1774 74719 (by norm_num) (by norm_num)⟩
  · exact ⟨74797, by norm_num, bridge 1775 74797 (by norm_num) (by norm_num)⟩
  · exact ⟨74857, by norm_num, bridge 1776 74857 (by norm_num) (by norm_num)⟩
  · exact ⟨74923, by norm_num, bridge 1777 74923 (by norm_num) (by norm_num)⟩
  · exact ⟨75011, by norm_num, bridge 1778 75011 (by norm_num) (by norm_num)⟩
  · exact ⟨75037, by norm_num, bridge 1779 75037 (by norm_num) (by norm_num)⟩
  · exact ⟨75109, by norm_num, bridge 1780 75109 (by norm_num) (by norm_num)⟩
  · exact ⟨75167, by norm_num, bridge 1781 75167 (by norm_num) (by norm_num)⟩
  · exact ⟨75227, by norm_num, bridge 1782 75227 (by norm_num) (by norm_num)⟩
  · exact ⟨75289, by norm_num, bridge 1783 75289 (by norm_num) (by norm_num)⟩
  · exact ⟨75353, by norm_num, bridge 1784 75353 (by norm_num) (by norm_num)⟩
  · exact ⟨75431, by norm_num, bridge 1785 75431 (by norm_num) (by norm_num)⟩
  · exact ⟨75479, by norm_num, bridge 1786 75479 (by norm_num) (by norm_num)⟩
  · exact ⟨75553, by norm_num, bridge 1787 75553 (by norm_num) (by norm_num)⟩
  · exact ⟨75611, by norm_num, bridge 1788 75611 (by norm_num) (by norm_num)⟩
  · exact ⟨75679, by norm_num, bridge 1789 75679 (by norm_num) (by norm_num)⟩
  · exact ⟨75743, by norm_num, bridge 1790 75743 (by norm_num) (by norm_num)⟩
  · exact ⟨75797, by norm_num, bridge 1791 75797 (by norm_num) (by norm_num)⟩
  · exact ⟨75869, by norm_num, bridge 1792 75869 (by norm_num) (by norm_num)⟩
  · exact ⟨75931, by norm_num, bridge 1793 75931 (by norm_num) (by norm_num)⟩
  · exact ⟨75989, by norm_num, bridge 1794 75989 (by norm_num) (by norm_num)⟩
  · exact ⟨76079, by norm_num, bridge 1795 76079 (by norm_num) (by norm_num)⟩
  · exact ⟨76123, by norm_num, bridge 1796 76123 (by norm_num) (by norm_num)⟩
  · exact ⟨76207, by norm_num, bridge 1797 76207 (by norm_num) (by norm_num)⟩
  · exact ⟨76243, by norm_num, bridge 1798 76243 (by norm_num) (by norm_num)⟩
  · exact ⟨76333, by norm_num, bridge 1799 76333 (by norm_num) (by norm_num)⟩
  · exact ⟨76369, by norm_num, bridge 1800 76369 (by norm_num) (by norm_num)⟩
  · exact ⟨76441, by norm_num, bridge 1801 76441 (by norm_num) (by norm_num)⟩
  · exact ⟨76507, by norm_num, bridge 1802 76507 (by norm_num) (by norm_num)⟩
  · exact ⟨76561, by norm_num, bridge 1803 76561 (by norm_num) (by norm_num)⟩
  · exact ⟨76631, by norm_num, bridge 1804 76631 (by norm_num) (by norm_num)⟩
  · exact ⟨76697, by norm_num, bridge 1805 76697 (by norm_num) (by norm_num)⟩
  · exact ⟨76753, by norm_num, bridge 1806 76753 (by norm_num) (by norm_num)⟩
  · exact ⟨76819, by norm_num, bridge 1807 76819 (by norm_num) (by norm_num)⟩
  · exact ⟨76883, by norm_num, bridge 1808 76883 (by norm_num) (by norm_num)⟩
  · exact ⟨76943, by norm_num, bridge 1809 76943 (by norm_num) (by norm_num)⟩
  · exact ⟨77017, by norm_num, bridge 1810 77017 (by norm_num) (by norm_num)⟩
  · exact ⟨77069, by norm_num, bridge 1811 77069 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1812 ≤ n ≤ 1851` (explicit witnesses). -/
lemma blk_1812 : ∀ n : ℕ, 1812 ≤ n → n ≤ 1851 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨77137, by norm_num, bridge 1812 77137 (by norm_num) (by norm_num)⟩
  · exact ⟨77201, by norm_num, bridge 1813 77201 (by norm_num) (by norm_num)⟩
  · exact ⟨77261, by norm_num, bridge 1814 77261 (by norm_num) (by norm_num)⟩
  · exact ⟨77339, by norm_num, bridge 1815 77339 (by norm_num) (by norm_num)⟩
  · exact ⟨77417, by norm_num, bridge 1816 77417 (by norm_num) (by norm_num)⟩
  · exact ⟨77471, by norm_num, bridge 1817 77471 (by norm_num) (by norm_num)⟩
  · exact ⟨77521, by norm_num, bridge 1818 77521 (by norm_num) (by norm_num)⟩
  · exact ⟨77587, by norm_num, bridge 1819 77587 (by norm_num) (by norm_num)⟩
  · exact ⟨77647, by norm_num, bridge 1820 77647 (by norm_num) (by norm_num)⟩
  · exact ⟨77711, by norm_num, bridge 1821 77711 (by norm_num) (by norm_num)⟩
  · exact ⟨77773, by norm_num, bridge 1822 77773 (by norm_num) (by norm_num)⟩
  · exact ⟨77839, by norm_num, bridge 1823 77839 (by norm_num) (by norm_num)⟩
  · exact ⟨77929, by norm_num, bridge 1824 77929 (by norm_num) (by norm_num)⟩
  · exact ⟨77969, by norm_num, bridge 1825 77969 (by norm_num) (by norm_num)⟩
  · exact ⟨78031, by norm_num, bridge 1826 78031 (by norm_num) (by norm_num)⟩
  · exact ⟨78101, by norm_num, bridge 1827 78101 (by norm_num) (by norm_num)⟩
  · exact ⟨78157, by norm_num, bridge 1828 78157 (by norm_num) (by norm_num)⟩
  · exact ⟨78229, by norm_num, bridge 1829 78229 (by norm_num) (by norm_num)⟩
  · exact ⟨78301, by norm_num, bridge 1830 78301 (by norm_num) (by norm_num)⟩
  · exact ⟨78367, by norm_num, bridge 1831 78367 (by norm_num) (by norm_num)⟩
  · exact ⟨78427, by norm_num, bridge 1832 78427 (by norm_num) (by norm_num)⟩
  · exact ⟨78479, by norm_num, bridge 1833 78479 (by norm_num) (by norm_num)⟩
  · exact ⟨78553, by norm_num, bridge 1834 78553 (by norm_num) (by norm_num)⟩
  · exact ⟨78607, by norm_num, bridge 1835 78607 (by norm_num) (by norm_num)⟩
  · exact ⟨78691, by norm_num, bridge 1836 78691 (by norm_num) (by norm_num)⟩
  · exact ⟨78737, by norm_num, bridge 1837 78737 (by norm_num) (by norm_num)⟩
  · exact ⟨78803, by norm_num, bridge 1838 78803 (by norm_num) (by norm_num)⟩
  · exact ⟨78877, by norm_num, bridge 1839 78877 (by norm_num) (by norm_num)⟩
  · exact ⟨78929, by norm_num, bridge 1840 78929 (by norm_num) (by norm_num)⟩
  · exact ⟨79031, by norm_num, bridge 1841 79031 (by norm_num) (by norm_num)⟩
  · exact ⟨79063, by norm_num, bridge 1842 79063 (by norm_num) (by norm_num)⟩
  · exact ⟨79133, by norm_num, bridge 1843 79133 (by norm_num) (by norm_num)⟩
  · exact ⟨79187, by norm_num, bridge 1844 79187 (by norm_num) (by norm_num)⟩
  · exact ⟨79259, by norm_num, bridge 1845 79259 (by norm_num) (by norm_num)⟩
  · exact ⟨79319, by norm_num, bridge 1846 79319 (by norm_num) (by norm_num)⟩
  · exact ⟨79379, by norm_num, bridge 1847 79379 (by norm_num) (by norm_num)⟩
  · exact ⟨79451, by norm_num, bridge 1848 79451 (by norm_num) (by norm_num)⟩
  · exact ⟨79531, by norm_num, bridge 1849 79531 (by norm_num) (by norm_num)⟩
  · exact ⟨79579, by norm_num, bridge 1850 79579 (by norm_num) (by norm_num)⟩
  · exact ⟨79657, by norm_num, bridge 1851 79657 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1852 ≤ n ≤ 1891` (explicit witnesses). -/
lemma blk_1852 : ∀ n : ℕ, 1852 ≤ n → n ≤ 1891 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨79757, by norm_num, bridge 1852 79757 (by norm_num) (by norm_num)⟩
  · exact ⟨79769, by norm_num, bridge 1853 79769 (by norm_num) (by norm_num)⟩
  · exact ⟨79841, by norm_num, bridge 1854 79841 (by norm_num) (by norm_num)⟩
  · exact ⟨79901, by norm_num, bridge 1855 79901 (by norm_num) (by norm_num)⟩
  · exact ⟨79967, by norm_num, bridge 1856 79967 (by norm_num) (by norm_num)⟩
  · exact ⟨80039, by norm_num, bridge 1857 80039 (by norm_num) (by norm_num)⟩
  · exact ⟨80107, by norm_num, bridge 1858 80107 (by norm_num) (by norm_num)⟩
  · exact ⟨80153, by norm_num, bridge 1859 80153 (by norm_num) (by norm_num)⟩
  · exact ⟨80221, by norm_num, bridge 1860 80221 (by norm_num) (by norm_num)⟩
  · exact ⟨80287, by norm_num, bridge 1861 80287 (by norm_num) (by norm_num)⟩
  · exact ⟨80347, by norm_num, bridge 1862 80347 (by norm_num) (by norm_num)⟩
  · exact ⟨80429, by norm_num, bridge 1863 80429 (by norm_num) (by norm_num)⟩
  · exact ⟨80489, by norm_num, bridge 1864 80489 (by norm_num) (by norm_num)⟩
  · exact ⟨80557, by norm_num, bridge 1865 80557 (by norm_num) (by norm_num)⟩
  · exact ⟨80611, by norm_num, bridge 1866 80611 (by norm_num) (by norm_num)⟩
  · exact ⟨80671, by norm_num, bridge 1867 80671 (by norm_num) (by norm_num)⟩
  · exact ⟨80737, by norm_num, bridge 1868 80737 (by norm_num) (by norm_num)⟩
  · exact ⟨80803, by norm_num, bridge 1869 80803 (by norm_num) (by norm_num)⟩
  · exact ⟨80897, by norm_num, bridge 1870 80897 (by norm_num) (by norm_num)⟩
  · exact ⟨80933, by norm_num, bridge 1871 80933 (by norm_num) (by norm_num)⟩
  · exact ⟨81001, by norm_num, bridge 1872 81001 (by norm_num) (by norm_num)⟩
  · exact ⟨81071, by norm_num, bridge 1873 81071 (by norm_num) (by norm_num)⟩
  · exact ⟨81131, by norm_num, bridge 1874 81131 (by norm_num) (by norm_num)⟩
  · exact ⟨81197, by norm_num, bridge 1875 81197 (by norm_num) (by norm_num)⟩
  · exact ⟨81281, by norm_num, bridge 1876 81281 (by norm_num) (by norm_num)⟩
  · exact ⟨81331, by norm_num, bridge 1877 81331 (by norm_num) (by norm_num)⟩
  · exact ⟨81401, by norm_num, bridge 1878 81401 (by norm_num) (by norm_num)⟩
  · exact ⟨81457, by norm_num, bridge 1879 81457 (by norm_num) (by norm_num)⟩
  · exact ⟨81517, by norm_num, bridge 1880 81517 (by norm_num) (by norm_num)⟩
  · exact ⟨81611, by norm_num, bridge 1881 81611 (by norm_num) (by norm_num)⟩
  · exact ⟨81647, by norm_num, bridge 1882 81647 (by norm_num) (by norm_num)⟩
  · exact ⟨81727, by norm_num, bridge 1883 81727 (by norm_num) (by norm_num)⟩
  · exact ⟨81799, by norm_num, bridge 1884 81799 (by norm_num) (by norm_num)⟩
  · exact ⟨81847, by norm_num, bridge 1885 81847 (by norm_num) (by norm_num)⟩
  · exact ⟨81919, by norm_num, bridge 1886 81919 (by norm_num) (by norm_num)⟩
  · exact ⟨81971, by norm_num, bridge 1887 81971 (by norm_num) (by norm_num)⟩
  · exact ⟨82037, by norm_num, bridge 1888 82037 (by norm_num) (by norm_num)⟩
  · exact ⟨82129, by norm_num, bridge 1889 82129 (by norm_num) (by norm_num)⟩
  · exact ⟨82171, by norm_num, bridge 1890 82171 (by norm_num) (by norm_num)⟩
  · exact ⟨82237, by norm_num, bridge 1891 82237 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1892 ≤ n ≤ 1931` (explicit witnesses). -/
lemma blk_1892 : ∀ n : ℕ, 1892 ≤ n → n ≤ 1931 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨82301, by norm_num, bridge 1892 82301 (by norm_num) (by norm_num)⟩
  · exact ⟨82373, by norm_num, bridge 1893 82373 (by norm_num) (by norm_num)⟩
  · exact ⟨82457, by norm_num, bridge 1894 82457 (by norm_num) (by norm_num)⟩
  · exact ⟨82493, by norm_num, bridge 1895 82493 (by norm_num) (by norm_num)⟩
  · exact ⟨82559, by norm_num, bridge 1896 82559 (by norm_num) (by norm_num)⟩
  · exact ⟨82633, by norm_num, bridge 1897 82633 (by norm_num) (by norm_num)⟩
  · exact ⟨82699, by norm_num, bridge 1898 82699 (by norm_num) (by norm_num)⟩
  · exact ⟨82757, by norm_num, bridge 1899 82757 (by norm_num) (by norm_num)⟩
  · exact ⟨82837, by norm_num, bridge 1900 82837 (by norm_num) (by norm_num)⟩
  · exact ⟨82889, by norm_num, bridge 1901 82889 (by norm_num) (by norm_num)⟩
  · exact ⟨82963, by norm_num, bridge 1902 82963 (by norm_num) (by norm_num)⟩
  · exact ⟨83023, by norm_num, bridge 1903 83023 (by norm_num) (by norm_num)⟩
  · exact ⟨83089, by norm_num, bridge 1904 83089 (by norm_num) (by norm_num)⟩
  · exact ⟨83177, by norm_num, bridge 1905 83177 (by norm_num) (by norm_num)⟩
  · exact ⟨83219, by norm_num, bridge 1906 83219 (by norm_num) (by norm_num)⟩
  · exact ⟨83299, by norm_num, bridge 1907 83299 (by norm_num) (by norm_num)⟩
  · exact ⟨83357, by norm_num, bridge 1908 83357 (by norm_num) (by norm_num)⟩
  · exact ⟨83417, by norm_num, bridge 1909 83417 (by norm_num) (by norm_num)⟩
  · exact ⟨83477, by norm_num, bridge 1910 83477 (by norm_num) (by norm_num)⟩
  · exact ⟨83557, by norm_num, bridge 1911 83557 (by norm_num) (by norm_num)⟩
  · exact ⟨83609, by norm_num, bridge 1912 83609 (by norm_num) (by norm_num)⟩
  · exact ⟨83689, by norm_num, bridge 1913 83689 (by norm_num) (by norm_num)⟩
  · exact ⟨83737, by norm_num, bridge 1914 83737 (by norm_num) (by norm_num)⟩
  · exact ⟨83813, by norm_num, bridge 1915 83813 (by norm_num) (by norm_num)⟩
  · exact ⟨83869, by norm_num, bridge 1916 83869 (by norm_num) (by norm_num)⟩
  · exact ⟨83939, by norm_num, bridge 1917 83939 (by norm_num) (by norm_num)⟩
  · exact ⟨84011, by norm_num, bridge 1918 84011 (by norm_num) (by norm_num)⟩
  · exact ⟨84067, by norm_num, bridge 1919 84067 (by norm_num) (by norm_num)⟩
  · exact ⟨84131, by norm_num, bridge 1920 84131 (by norm_num) (by norm_num)⟩
  · exact ⟨84199, by norm_num, bridge 1921 84199 (by norm_num) (by norm_num)⟩
  · exact ⟨84263, by norm_num, bridge 1922 84263 (by norm_num) (by norm_num)⟩
  · exact ⟨84347, by norm_num, bridge 1923 84347 (by norm_num) (by norm_num)⟩
  · exact ⟨84401, by norm_num, bridge 1924 84401 (by norm_num) (by norm_num)⟩
  · exact ⟨84463, by norm_num, bridge 1925 84463 (by norm_num) (by norm_num)⟩
  · exact ⟨84533, by norm_num, bridge 1926 84533 (by norm_num) (by norm_num)⟩
  · exact ⟨84629, by norm_num, bridge 1927 84629 (by norm_num) (by norm_num)⟩
  · exact ⟨84659, by norm_num, bridge 1928 84659 (by norm_num) (by norm_num)⟩
  · exact ⟨84731, by norm_num, bridge 1929 84731 (by norm_num) (by norm_num)⟩
  · exact ⟨84793, by norm_num, bridge 1930 84793 (by norm_num) (by norm_num)⟩
  · exact ⟨84857, by norm_num, bridge 1931 84857 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1932 ≤ n ≤ 1971` (explicit witnesses). -/
lemma blk_1932 : ∀ n : ℕ, 1932 ≤ n → n ≤ 1971 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨84947, by norm_num, bridge 1932 84947 (by norm_num) (by norm_num)⟩
  · exact ⟨84991, by norm_num, bridge 1933 84991 (by norm_num) (by norm_num)⟩
  · exact ⟨85061, by norm_num, bridge 1934 85061 (by norm_num) (by norm_num)⟩
  · exact ⟨85121, by norm_num, bridge 1935 85121 (by norm_num) (by norm_num)⟩
  · exact ⟨85193, by norm_num, bridge 1936 85193 (by norm_num) (by norm_num)⟩
  · exact ⟨85259, by norm_num, bridge 1937 85259 (by norm_num) (by norm_num)⟩
  · exact ⟨85331, by norm_num, bridge 1938 85331 (by norm_num) (by norm_num)⟩
  · exact ⟨85411, by norm_num, bridge 1939 85411 (by norm_num) (by norm_num)⟩
  · exact ⟨85451, by norm_num, bridge 1940 85451 (by norm_num) (by norm_num)⟩
  · exact ⟨85517, by norm_num, bridge 1941 85517 (by norm_num) (by norm_num)⟩
  · exact ⟨85597, by norm_num, bridge 1942 85597 (by norm_num) (by norm_num)⟩
  · exact ⟨85661, by norm_num, bridge 1943 85661 (by norm_num) (by norm_num)⟩
  · exact ⟨85717, by norm_num, bridge 1944 85717 (by norm_num) (by norm_num)⟩
  · exact ⟨85781, by norm_num, bridge 1945 85781 (by norm_num) (by norm_num)⟩
  · exact ⟨85847, by norm_num, bridge 1946 85847 (by norm_num) (by norm_num)⟩
  · exact ⟨85931, by norm_num, bridge 1947 85931 (by norm_num) (by norm_num)⟩
  · exact ⟨85991, by norm_num, bridge 1948 85991 (by norm_num) (by norm_num)⟩
  · exact ⟨86069, by norm_num, bridge 1949 86069 (by norm_num) (by norm_num)⟩
  · exact ⟨86111, by norm_num, bridge 1950 86111 (by norm_num) (by norm_num)⟩
  · exact ⟨86179, by norm_num, bridge 1951 86179 (by norm_num) (by norm_num)⟩
  · exact ⟨86243, by norm_num, bridge 1952 86243 (by norm_num) (by norm_num)⟩
  · exact ⟨86311, by norm_num, bridge 1953 86311 (by norm_num) (by norm_num)⟩
  · exact ⟨86381, by norm_num, bridge 1954 86381 (by norm_num) (by norm_num)⟩
  · exact ⟨86453, by norm_num, bridge 1955 86453 (by norm_num) (by norm_num)⟩
  · exact ⟨86509, by norm_num, bridge 1956 86509 (by norm_num) (by norm_num)⟩
  · exact ⟨86579, by norm_num, bridge 1957 86579 (by norm_num) (by norm_num)⟩
  · exact ⟨86677, by norm_num, bridge 1958 86677 (by norm_num) (by norm_num)⟩
  · exact ⟨86711, by norm_num, bridge 1959 86711 (by norm_num) (by norm_num)⟩
  · exact ⟨86783, by norm_num, bridge 1960 86783 (by norm_num) (by norm_num)⟩
  · exact ⟨86843, by norm_num, bridge 1961 86843 (by norm_num) (by norm_num)⟩
  · exact ⟨86923, by norm_num, bridge 1962 86923 (by norm_num) (by norm_num)⟩
  · exact ⟨86981, by norm_num, bridge 1963 86981 (by norm_num) (by norm_num)⟩
  · exact ⟨87041, by norm_num, bridge 1964 87041 (by norm_num) (by norm_num)⟩
  · exact ⟨87107, by norm_num, bridge 1965 87107 (by norm_num) (by norm_num)⟩
  · exact ⟨87179, by norm_num, bridge 1966 87179 (by norm_num) (by norm_num)⟩
  · exact ⟨87251, by norm_num, bridge 1967 87251 (by norm_num) (by norm_num)⟩
  · exact ⟨87313, by norm_num, bridge 1968 87313 (by norm_num) (by norm_num)⟩
  · exact ⟨87383, by norm_num, bridge 1969 87383 (by norm_num) (by norm_num)⟩
  · exact ⟨87443, by norm_num, bridge 1970 87443 (by norm_num) (by norm_num)⟩
  · exact ⟨87509, by norm_num, bridge 1971 87509 (by norm_num) (by norm_num)⟩

/-- The interval contains a prime for every `n` with `1972 ≤ n ≤ 2000` (explicit witnesses). -/
lemma blk_1972 : ∀ n : ℕ, 1972 ≤ n → n ≤ 2000 → (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  intro n h1 h2
  interval_cases n
  · exact ⟨87583, by norm_num, bridge 1972 87583 (by norm_num) (by norm_num)⟩
  · exact ⟨87641, by norm_num, bridge 1973 87641 (by norm_num) (by norm_num)⟩
  · exact ⟨87719, by norm_num, bridge 1974 87719 (by norm_num) (by norm_num)⟩
  · exact ⟨87793, by norm_num, bridge 1975 87793 (by norm_num) (by norm_num)⟩
  · exact ⟨87853, by norm_num, bridge 1976 87853 (by norm_num) (by norm_num)⟩
  · exact ⟨87911, by norm_num, bridge 1977 87911 (by norm_num) (by norm_num)⟩
  · exact ⟨87973, by norm_num, bridge 1978 87973 (by norm_num) (by norm_num)⟩
  · exact ⟨88069, by norm_num, bridge 1979 88069 (by norm_num) (by norm_num)⟩
  · exact ⟨88117, by norm_num, bridge 1980 88117 (by norm_num) (by norm_num)⟩
  · exact ⟨88177, by norm_num, bridge 1981 88177 (by norm_num) (by norm_num)⟩
  · exact ⟨88241, by norm_num, bridge 1982 88241 (by norm_num) (by norm_num)⟩
  · exact ⟨88321, by norm_num, bridge 1983 88321 (by norm_num) (by norm_num)⟩
  · exact ⟨88379, by norm_num, bridge 1984 88379 (by norm_num) (by norm_num)⟩
  · exact ⟨88463, by norm_num, bridge 1985 88463 (by norm_num) (by norm_num)⟩
  · exact ⟨88513, by norm_num, bridge 1986 88513 (by norm_num) (by norm_num)⟩
  · exact ⟨88589, by norm_num, bridge 1987 88589 (by norm_num) (by norm_num)⟩
  · exact ⟨88643, by norm_num, bridge 1988 88643 (by norm_num) (by norm_num)⟩
  · exact ⟨88721, by norm_num, bridge 1989 88721 (by norm_num) (by norm_num)⟩
  · exact ⟨88789, by norm_num, bridge 1990 88789 (by norm_num) (by norm_num)⟩
  · exact ⟨88843, by norm_num, bridge 1991 88843 (by norm_num) (by norm_num)⟩
  · exact ⟨88919, by norm_num, bridge 1992 88919 (by norm_num) (by norm_num)⟩
  · exact ⟨88993, by norm_num, bridge 1993 88993 (by norm_num) (by norm_num)⟩
  · exact ⟨89041, by norm_num, bridge 1994 89041 (by norm_num) (by norm_num)⟩
  · exact ⟨89113, by norm_num, bridge 1995 89113 (by norm_num) (by norm_num)⟩
  · exact ⟨89189, by norm_num, bridge 1996 89189 (by norm_num) (by norm_num)⟩
  · exact ⟨89261, by norm_num, bridge 1997 89261 (by norm_num) (by norm_num)⟩
  · exact ⟨89317, by norm_num, bridge 1998 89317 (by norm_num) (by norm_num)⟩
  · exact ⟨89381, by norm_num, bridge 1999 89381 (by norm_num) (by norm_num)⟩
  · exact ⟨89443, by norm_num, bridge 2000 89443 (by norm_num) (by norm_num)⟩

/-- The finite base segment of Conjecture 1: `1052 ≤ n ≤ 2000`. -/
lemma fin (n : ℕ) (h1 : 1051 < n) (h2 : n ≤ 2000) :
    (OMA.S_oeis_a078508.primesBetween n).Nonempty := by
  by_cases h : n ≤ 1091
  · exact blk_1052 n (by omega) h
  by_cases h : n ≤ 1131
  · exact blk_1092 n (by omega) h
  by_cases h : n ≤ 1171
  · exact blk_1132 n (by omega) h
  by_cases h : n ≤ 1211
  · exact blk_1172 n (by omega) h
  by_cases h : n ≤ 1251
  · exact blk_1212 n (by omega) h
  by_cases h : n ≤ 1291
  · exact blk_1252 n (by omega) h
  by_cases h : n ≤ 1331
  · exact blk_1292 n (by omega) h
  by_cases h : n ≤ 1371
  · exact blk_1332 n (by omega) h
  by_cases h : n ≤ 1411
  · exact blk_1372 n (by omega) h
  by_cases h : n ≤ 1451
  · exact blk_1412 n (by omega) h
  by_cases h : n ≤ 1491
  · exact blk_1452 n (by omega) h
  by_cases h : n ≤ 1531
  · exact blk_1492 n (by omega) h
  by_cases h : n ≤ 1571
  · exact blk_1532 n (by omega) h
  by_cases h : n ≤ 1611
  · exact blk_1572 n (by omega) h
  by_cases h : n ≤ 1651
  · exact blk_1612 n (by omega) h
  by_cases h : n ≤ 1691
  · exact blk_1652 n (by omega) h
  by_cases h : n ≤ 1731
  · exact blk_1692 n (by omega) h
  by_cases h : n ≤ 1771
  · exact blk_1732 n (by omega) h
  by_cases h : n ≤ 1811
  · exact blk_1772 n (by omega) h
  by_cases h : n ≤ 1851
  · exact blk_1812 n (by omega) h
  by_cases h : n ≤ 1891
  · exact blk_1852 n (by omega) h
  by_cases h : n ≤ 1931
  · exact blk_1892 n (by omega) h
  by_cases h : n ≤ 1971
  · exact blk_1932 n (by omega) h
  exact blk_1972 n (by omega) h2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078508.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases h : n ≤ 2000
    · exact fin n hn h
    · exact h1 n (by omega)
  · intro n hn
    exact h2 n hn

end OMA.R_oeis_a078508_R1
