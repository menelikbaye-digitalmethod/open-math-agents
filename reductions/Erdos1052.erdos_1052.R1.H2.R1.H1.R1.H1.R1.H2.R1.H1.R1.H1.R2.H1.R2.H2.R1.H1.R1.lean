import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

/-!
Reduction R1 of R2.H1.R2.H2.R1.H1:
1. Eliminates all seed primes `t < 6449` satisfying `t + 1 = 10 * u` and `t ∣ 2 ^ d + 1`
   when `d` is odd with all prime factors congruent to `1` modulo `3`:
   - Composite `10 * j + 9 < 6449` are certified by an explicit proper factor.
   - Prime `t ≠ 1699` with `t < 6449` have multiplicative order of `2` modulo `t` either odd,
     divisible by `4`, or divisible by `2 * q` for an odd prime `q` with `q % 3 ≠ 1`
     (verified via 14-step binary modular exponentiation), forcing contradiction via `orderOf` and `Nat.gcd`.
   - For `t = 1699`, `u = 170` is divisible by the excluded prime `17`, contradicting `ledger_data`.
2. Uses the reciprocal-loss and leaf-potential machinery (`loss_sum`, `six_caps`, `paid_options`,
   `pure_tail`) with `6449 ≤ t` and ternary budget `≤ 4` to prove `11 ∈ U ∨ (23 ∈ U ∧ 31 ∈ U)`,
   splitting the remaining problem into three disjoint regimes `H1, H2, H3`.
-/

namespace R2H1R2H2R1H1Helper

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1

private def bpow2 : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | fuel + 1, e, m =>
    if e == 0 then 1 % m
    else
      let half := bpow2 fuel (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (2 * sq) % m else sq

private lemma bpow2_eq : ∀ (fuel e m : ℕ), e < 2 ^ fuel → (bpow2 fuel e m : ZMod m) = (2 : ZMod m) ^ e
  | 0, e, m, hlt => by
    have he0 : e = 0 := by omega
    subst he0
    simp [bpow2, ZMod.natCast_mod]
  | fuel + 1, e, m, hlt => by
    unfold bpow2
    by_cases he0 : e = 0
    · subst he0
      simp [ZMod.natCast_mod]
    · have hlt2 : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at hlt
        omega
      have ih := bpow2_eq fuel (e / 2) m hlt2
      simp only [beq_iff_eq, he0, ↓reduceIte]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_ofNat, ih]
        rw [← pow_add]
        have he_eq : e / 2 + e / 2 + 1 = e := by omega
        rw [← pow_succ', he_eq]
      · have heven : e % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih]
        rw [← pow_add]
        have he_eq : e / 2 + e / 2 = e := by omega
        rw [he_eq]

private inductive WTree where
  | leaf
  | node (key : ℕ) (val : ℕ × ℕ × ℕ × ℕ) (left right : WTree)

private def wLookup : WTree → ℕ → ℕ × ℕ × ℕ × ℕ
  | WTree.leaf, _ => (0, 0, 0, 0)
  | WTree.node k v l r, x =>
    if x < k then wLookup l x
    else if k < x then wLookup r x
    else v

private def wSub20 : WTree :=
  (WTree.node 20 (1, 11, 0, 0) (WTree.node 10 (3, 36, 18, 0) (WTree.node 5 (4, 29, 1, 2) (WTree.node 2 (3, 28, 14, 0) (WTree.node 1 (4, 3, 2, 2) (WTree.node 0 (0, 0, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 4 (1, 7, 0, 0) (WTree.node 3 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf)) (WTree.node 8 (2, 11, 0, 0) (WTree.node 7 (2, 39, 0, 0) (WTree.node 6 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 9 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 15 (1, 3, 0, 0) (WTree.node 13 (4, 3, 1, 46) (WTree.node 12 (1, 3, 0, 0) (WTree.node 11 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 14 (3, 148, 74, 0) WTree.leaf WTree.leaf)) (WTree.node 18 (1, 3, 0, 0) (WTree.node 17 (4, 89, 1, 2) (WTree.node 16 (1, 13, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 19 (2, 99, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 30 (1, 3, 0, 0) (WTree.node 25 (1, 7, 0, 0) (WTree.node 23 (2, 119, 0, 0) (WTree.node 22 (3, 76, 38, 0) (WTree.node 21 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 24 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 28 (1, 17, 0, 0) (WTree.node 27 (1, 3, 0, 0) (WTree.node 26 (3, 268, 134, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 29 (1, 13, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 35 (2, 179, 0, 0) (WTree.node 33 (1, 3, 0, 0) (WTree.node 32 (1, 7, 0, 0) (WTree.node 31 (1, 11, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 34 (3, 348, 174, 0) WTree.leaf WTree.leaf)) (WTree.node 38 (3, 388, 194, 0) (WTree.node 37 (4, 3, 3, 14) (WTree.node 36 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 39 (1, 3, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub60 : WTree :=
  (WTree.node 60 (1, 3, 0, 0) (WTree.node 50 (3, 508, 254, 0) (WTree.node 45 (1, 3, 0, 0) (WTree.node 43 (2, 73, 0, 0) (WTree.node 42 (1, 3, 0, 0) (WTree.node 41 (4, 11, 1, 38) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 44 (3, 224, 112, 0) WTree.leaf WTree.leaf)) (WTree.node 48 (1, 3, 0, 0) (WTree.node 47 (2, 239, 0, 0) (WTree.node 46 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 49 (4, 83, 1, 2) WTree.leaf WTree.leaf))) (WTree.node 55 (1, 13, 0, 0) (WTree.node 53 (1, 7, 0, 0) (WTree.node 52 (1, 23, 0, 0) (WTree.node 51 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 54 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 58 (1, 19, 0, 0) (WTree.node 57 (1, 3, 0, 0) (WTree.node 56 (3, 284, 142, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 59 (2, 299, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 70 (3, 708, 354, 0) (WTree.node 65 (4, 47, 1, 14) (WTree.node 63 (1, 3, 0, 0) (WTree.node 62 (1, 17, 0, 0) (WTree.node 61 (4, 3, 1, 206) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 64 (1, 11, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 68 (1, 13, 0, 0) (WTree.node 67 (1, 7, 0, 0) (WTree.node 66 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 69 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 75 (1, 3, 0, 0) (WTree.node 73 (4, 3, 1, 82) (WTree.node 72 (1, 3, 0, 0) (WTree.node 71 (2, 359, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 74 (1, 7, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 78 (1, 3, 0, 0) (WTree.node 77 (1, 19, 0, 0) (WTree.node 76 (3, 384, 192, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 79 (1, 17, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub101 : WTree :=
  (WTree.node 101 (4, 509, 1, 2) (WTree.node 91 (2, 153, 0, 0) (WTree.node 86 (1, 11, 0, 0) (WTree.node 83 (2, 419, 0, 0) (WTree.node 82 (3, 828, 414, 0) (WTree.node 81 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 85 (4, 3, 1, 286) (WTree.node 84 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf)) (WTree.node 89 (1, 29, 0, 0) (WTree.node 88 (1, 7, 0, 0) (WTree.node 87 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 90 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 96 (1, 3, 0, 0) (WTree.node 94 (1, 13, 0, 0) (WTree.node 93 (1, 3, 0, 0) (WTree.node 92 (3, 464, 232, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 95 (1, 7, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 99 (1, 3, 0, 0) (WTree.node 98 (1, 23, 0, 0) (WTree.node 97 (1, 11, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 100 (3, 504, 252, 0) WTree.leaf WTree.leaf)))) (WTree.node 111 (1, 3, 0, 0) (WTree.node 106 (3, 356, 178, 0) (WTree.node 104 (4, 131, 1, 2) (WTree.node 103 (2, 519, 0, 0) (WTree.node 102 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 105 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 109 (1, 7, 0, 0) (WTree.node 108 (1, 3, 0, 0) (WTree.node 107 (1, 13, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 110 (3, 1108, 554, 0) WTree.leaf WTree.leaf))) (WTree.node 116 (1, 7, 0, 0) (WTree.node 114 (1, 3, 0, 0) (WTree.node 113 (1, 17, 0, 0) (WTree.node 112 (3, 564, 282, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 115 (1, 19, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 119 (1, 11, 0, 0) (WTree.node 118 (1, 29, 0, 0) (WTree.node 117 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 120 (1, 3, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub141 : WTree :=
  (WTree.node 141 (1, 3, 0, 0) (WTree.node 131 (2, 659, 0, 0) (WTree.node 126 (1, 3, 0, 0) (WTree.node 124 (3, 156, 78, 0) (WTree.node 123 (1, 3, 0, 0) (WTree.node 122 (3, 1228, 614, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 125 (4, 17, 1, 74) WTree.leaf WTree.leaf)) (WTree.node 129 (1, 3, 0, 0) (WTree.node 128 (2, 161, 0, 0) (WTree.node 127 (2, 639, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 130 (1, 7, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 136 (1, 37, 0, 0) (WTree.node 134 (1, 19, 0, 0) (WTree.node 133 (1, 13, 0, 0) (WTree.node 132 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 135 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 139 (2, 233, 0, 0) (WTree.node 138 (1, 3, 0, 0) (WTree.node 137 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 140 (3, 704, 352, 0) WTree.leaf WTree.leaf)))) (WTree.node 151 (1, 7, 0, 0) (WTree.node 146 (1, 13, 0, 0) (WTree.node 144 (1, 3, 0, 0) (WTree.node 143 (2, 719, 0, 0) (WTree.node 142 (3, 84, 42, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 145 (4, 3, 5, 2) WTree.leaf WTree.leaf)) (WTree.node 149 (4, 107, 1, 14) (WTree.node 148 (3, 744, 372, 0) (WTree.node 147 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 150 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 156 (1, 3, 0, 0) (WTree.node 154 (3, 1548, 774, 0) (WTree.node 153 (1, 3, 0, 0) (WTree.node 152 (1, 11, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 155 (2, 779, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 159 (1, 3, 0, 0) (WTree.node 158 (1, 7, 0, 0) (WTree.node 157 (4, 263, 1, 2) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 160 (2, 201, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub182 : WTree :=
  (WTree.node 182 (1, 31, 0, 0) (WTree.node 172 (1, 7, 0, 0) (WTree.node 167 (1, 23, 0, 0) (WTree.node 164 (1, 17, 0, 0) (WTree.node 163 (1, 11, 0, 0) (WTree.node 162 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 166 (3, 1668, 834, 0) (WTree.node 165 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf)) (WTree.node 170 (3, 244, 122, 0) (WTree.node 169 (0, 0, 0, 0) (WTree.node 168 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 171 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 177 (1, 3, 0, 0) (WTree.node 175 (2, 879, 0, 0) (WTree.node 174 (1, 3, 0, 0) (WTree.node 173 (1, 37, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 176 (1, 29, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 180 (1, 3, 0, 0) (WTree.node 179 (1, 7, 0, 0) (WTree.node 178 (3, 596, 298, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 181 (1, 17, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 192 (1, 3, 0, 0) (WTree.node 187 (2, 939, 0, 0) (WTree.node 185 (1, 11, 0, 0) (WTree.node 184 (1, 43, 0, 0) (WTree.node 183 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 186 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 190 (1, 23, 0, 0) (WTree.node 189 (1, 3, 0, 0) (WTree.node 188 (3, 472, 236, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 191 (1, 19, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 197 (4, 23, 1, 86) (WTree.node 195 (1, 3, 0, 0) (WTree.node 194 (3, 1948, 974, 0) (WTree.node 193 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 196 (1, 11, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 200 (1, 7, 0, 0) (WTree.node 199 (2, 333, 0, 0) (WTree.node 198 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 201 (1, 3, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub222 : WTree :=
  (WTree.node 222 (1, 3, 0, 0) (WTree.node 212 (3, 532, 266, 0) (WTree.node 207 (1, 3, 0, 0) (WTree.node 205 (1, 29, 0, 0) (WTree.node 204 (1, 3, 0, 0) (WTree.node 203 (2, 1019, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 206 (3, 2068, 1034, 0) WTree.leaf WTree.leaf)) (WTree.node 210 (1, 3, 0, 0) (WTree.node 209 (4, 1049, 1, 2) (WTree.node 208 (2, 29, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 211 (1, 13, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 217 (4, 3, 1, 242) (WTree.node 215 (1, 17, 0, 0) (WTree.node 214 (1, 7, 0, 0) (WTree.node 213 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 216 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 220 (1, 47, 0, 0) (WTree.node 219 (1, 3, 0, 0) (WTree.node 218 (1, 11, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 221 (1, 7, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 232 (1, 17, 0, 0) (WTree.node 227 (1, 43, 0, 0) (WTree.node 225 (1, 3, 0, 0) (WTree.node 224 (1, 13, 0, 0) (WTree.node 223 (2, 1119, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 226 (3, 2268, 1134, 0) WTree.leaf WTree.leaf)) (WTree.node 230 (3, 2308, 1154, 0) (WTree.node 229 (1, 11, 0, 0) (WTree.node 228 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 231 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 237 (1, 3, 0, 0) (WTree.node 235 (1, 7, 0, 0) (WTree.node 234 (1, 3, 0, 0) (WTree.node 233 (4, 167, 1, 14) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 236 (1, 23, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 240 (1, 3, 0, 0) (WTree.node 239 (2, 1199, 0, 0) (WTree.node 238 (3, 2388, 1194, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 241 (1, 41, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub262 : WTree :=
  (WTree.node 262 (1, 11, 0, 0) (WTree.node 252 (1, 3, 0, 0) (WTree.node 247 (1, 37, 0, 0) (WTree.node 245 (4, 1229, 1, 2) (WTree.node 244 (1, 31, 0, 0) (WTree.node 243 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 246 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 250 (1, 13, 0, 0) (WTree.node 249 (1, 3, 0, 0) (WTree.node 248 (1, 19, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 251 (1, 11, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 257 (4, 1289, 1, 2) (WTree.node 255 (1, 3, 0, 0) (WTree.node 254 (3, 2548, 1274, 0) (WTree.node 253 (4, 3, 3, 94) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 256 (1, 7, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 260 (3, 1304, 652, 0) (WTree.node 259 (1, 23, 0, 0) (WTree.node 258 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 261 (1, 3, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 272 (3, 1364, 682, 0) (WTree.node 267 (1, 3, 0, 0) (WTree.node 265 (4, 3, 1, 886) (WTree.node 264 (1, 3, 0, 0) (WTree.node 263 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 266 (1, 17, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 270 (1, 3, 0, 0) (WTree.node 269 (4, 71, 1, 38) (WTree.node 268 (3, 224, 112, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 271 (2, 1359, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 277 (1, 7, 0, 0) (WTree.node 275 (1, 31, 0, 0) (WTree.node 274 (3, 916, 458, 0) (WTree.node 273 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 276 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 280 (1, 53, 0, 0) (WTree.node 279 (1, 3, 0, 0) (WTree.node 278 (3, 2788, 1394, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 281 (4, 1409, 1, 2) WTree.leaf WTree.leaf)))))

private def wSub302 : WTree :=
  (WTree.node 302 (1, 13, 0, 0) (WTree.node 292 (1, 29, 0, 0) (WTree.node 287 (2, 1439, 0, 0) (WTree.node 285 (1, 3, 0, 0) (WTree.node 284 (1, 7, 0, 0) (WTree.node 283 (1, 17, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 286 (1, 19, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 290 (3, 2908, 1454, 0) (WTree.node 289 (1, 13, 0, 0) (WTree.node 288 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 291 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 297 (1, 3, 0, 0) (WTree.node 295 (1, 11, 0, 0) (WTree.node 294 (1, 3, 0, 0) (WTree.node 293 (4, 113, 1, 26) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 296 (2, 371, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 300 (1, 3, 0, 0) (WTree.node 299 (2, 1499, 0, 0) (WTree.node 298 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 301 (4, 3, 1, 1006) WTree.leaf WTree.leaf)))) (WTree.node 312 (1, 3, 0, 0) (WTree.node 307 (2, 1539, 0, 0) (WTree.node 305 (1, 7, 0, 0) (WTree.node 304 (4, 3, 1, 254) (WTree.node 303 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 306 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 310 (3, 444, 222, 0) (WTree.node 309 (1, 3, 0, 0) (WTree.node 308 (3, 772, 386, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 311 (2, 1559, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 317 (1, 11, 0, 0) (WTree.node 315 (1, 3, 0, 0) (WTree.node 314 (1, 47, 0, 0) (WTree.node 313 (1, 43, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 316 (3, 1584, 792, 0) WTree.leaf WTree.leaf)) (WTree.node 320 (3, 1604, 802, 0) (WTree.node 319 (1, 7, 0, 0) (WTree.node 318 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 321 (1, 3, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub343 : WTree :=
  (WTree.node 343 (1, 19, 0, 0) (WTree.node 333 (1, 3, 0, 0) (WTree.node 328 (1, 11, 0, 0) (WTree.node 325 (4, 3, 1, 362) (WTree.node 324 (1, 3, 0, 0) (WTree.node 323 (1, 41, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 327 (1, 3, 0, 0) (WTree.node 326 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf)) (WTree.node 331 (2, 1659, 0, 0) (WTree.node 330 (1, 3, 0, 0) (WTree.node 329 (4, 17, 1, 194) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 332 (3, 1664, 832, 0) WTree.leaf WTree.leaf))) (WTree.node 338 (3, 484, 242, 0) (WTree.node 336 (1, 3, 0, 0) (WTree.node 335 (2, 1679, 0, 0) (WTree.node 334 (1, 17, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 337 (1, 31, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 341 (1, 13, 0, 0) (WTree.node 340 (1, 7, 0, 0) (WTree.node 339 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 342 (1, 3, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 353 (4, 29, 1, 122) (WTree.node 348 (1, 3, 0, 0) (WTree.node 346 (3, 3468, 1734, 0) (WTree.node 345 (1, 3, 0, 0) (WTree.node 344 (2, 431, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 347 (1, 7, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 351 (1, 3, 0, 0) (WTree.node 350 (1, 11, 0, 0) (WTree.node 349 (4, 3, 1, 1166) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 352 (4, 3, 2, 98) WTree.leaf WTree.leaf))) (WTree.node 358 (1, 37, 0, 0) (WTree.node 356 (1, 43, 0, 0) (WTree.node 355 (2, 1779, 0, 0) (WTree.node 354 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 357 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 361 (1, 7, 0, 0) (WTree.node 360 (1, 3, 0, 0) (WTree.node 359 (1, 59, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 362 (1, 19, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub383 : WTree :=
  (WTree.node 383 (1, 11, 0, 0) (WTree.node 373 (4, 3, 1, 178) (WTree.node 368 (1, 7, 0, 0) (WTree.node 366 (1, 3, 0, 0) (WTree.node 365 (4, 59, 1, 62) (WTree.node 364 (1, 41, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 367 (1, 13, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 371 (2, 1859, 0, 0) (WTree.node 370 (3, 3708, 1854, 0) (WTree.node 369 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 372 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 378 (1, 3, 0, 0) (WTree.node 376 (3, 1884, 942, 0) (WTree.node 375 (1, 3, 0, 0) (WTree.node 374 (1, 23, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 377 (4, 1889, 1, 2) WTree.leaf WTree.leaf)) (WTree.node 381 (1, 3, 0, 0) (WTree.node 380 (1, 13, 0, 0) (WTree.node 379 (1, 29, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 382 (1, 7, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 393 (1, 3, 0, 0) (WTree.node 388 (3, 648, 324, 0) (WTree.node 386 (1, 53, 0, 0) (WTree.node 385 (1, 17, 0, 0) (WTree.node 384 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 387 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 391 (2, 1959, 0, 0) (WTree.node 390 (1, 3, 0, 0) (WTree.node 389 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 392 (3, 1964, 982, 0) WTree.leaf WTree.leaf))) (WTree.node 398 (3, 3988, 1994, 0) (WTree.node 396 (1, 3, 0, 0) (WTree.node 395 (1, 37, 0, 0) (WTree.node 394 (1, 11, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 397 (1, 23, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 401 (4, 41, 1, 98) (WTree.node 400 (1, 19, 0, 0) (WTree.node 399 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 402 (1, 3, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub423 : WTree :=
  (WTree.node 423 (1, 3, 0, 0) (WTree.node 413 (4, 2069, 1, 2) (WTree.node 408 (1, 3, 0, 0) (WTree.node 406 (1, 13, 0, 0) (WTree.node 405 (1, 3, 0, 0) (WTree.node 404 (4, 11, 1, 46) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 407 (2, 2039, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 411 (1, 3, 0, 0) (WTree.node 410 (1, 7, 0, 0) (WTree.node 409 (4, 3, 1, 1366) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 412 (3, 688, 344, 0) WTree.leaf WTree.leaf))) (WTree.node 418 (1, 59, 0, 0) (WTree.node 416 (1, 11, 0, 0) (WTree.node 415 (2, 2079, 0, 0) (WTree.node 414 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 417 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 421 (4, 3, 1, 1406) (WTree.node 420 (1, 3, 0, 0) (WTree.node 419 (1, 13, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 422 (3, 4228, 2114, 0) WTree.leaf WTree.leaf)))) (WTree.node 433 (4, 3, 1, 482) (WTree.node 428 (3, 1072, 536, 0) (WTree.node 426 (1, 3, 0, 0) (WTree.node 425 (4, 2129, 1, 2) (WTree.node 424 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 427 (1, 11, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 431 (1, 7, 0, 0) (WTree.node 430 (1, 31, 0, 0) (WTree.node 429 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 432 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 438 (1, 3, 0, 0) (WTree.node 436 (1, 17, 0, 0) (WTree.node 435 (1, 3, 0, 0) (WTree.node 434 (3, 4348, 2174, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 437 (1, 29, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 441 (1, 3, 0, 0) (WTree.node 440 (2, 551, 0, 0) (WTree.node 439 (1, 53, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 442 (1, 43, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub463 : WTree :=
  (WTree.node 463 (2, 2319, 0, 0) (WTree.node 453 (1, 3, 0, 0) (WTree.node 448 (1, 67, 0, 0) (WTree.node 446 (1, 41, 0, 0) (WTree.node 445 (1, 7, 0, 0) (WTree.node 444 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 447 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 451 (2, 753, 0, 0) (WTree.node 450 (1, 3, 0, 0) (WTree.node 449 (1, 11, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 452 (1, 7, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 458 (1, 13, 0, 0) (WTree.node 456 (1, 3, 0, 0) (WTree.node 455 (1, 47, 0, 0) (WTree.node 454 (3, 1516, 758, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 457 (1, 19, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 461 (1, 31, 0, 0) (WTree.node 460 (1, 11, 0, 0) (WTree.node 459 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 462 (1, 3, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 473 (1, 7, 0, 0) (WTree.node 468 (1, 3, 0, 0) (WTree.node 466 (1, 7, 0, 0) (WTree.node 465 (1, 3, 0, 0) (WTree.node 464 (3, 2324, 1162, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 467 (2, 2339, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 471 (1, 3, 0, 0) (WTree.node 470 (1, 17, 0, 0) (WTree.node 469 (1, 37, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 472 (3, 788, 394, 0) WTree.leaf WTree.leaf))) (WTree.node 478 (3, 4788, 2394, 0) (WTree.node 476 (1, 19, 0, 0) (WTree.node 475 (2, 793, 0, 0) (WTree.node 474 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 477 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 481 (1, 61, 0, 0) (WTree.node 480 (1, 3, 0, 0) (WTree.node 479 (2, 2399, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 482 (1, 11, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub504 : WTree :=
  (WTree.node 504 (1, 3, 0, 0) (WTree.node 494 (1, 7, 0, 0) (WTree.node 489 (1, 3, 0, 0) (WTree.node 486 (1, 3, 0, 0) (WTree.node 485 (1, 43, 0, 0) (WTree.node 484 (1, 13, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 488 (3, 2444, 1222, 0) (WTree.node 487 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf)) (WTree.node 492 (1, 3, 0, 0) (WTree.node 491 (2, 2459, 0, 0) (WTree.node 490 (3, 1636, 818, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 493 (1, 11, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 499 (2, 357, 0, 0) (WTree.node 497 (1, 13, 0, 0) (WTree.node 496 (3, 2484, 1242, 0) (WTree.node 495 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 498 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 502 (1, 47, 0, 0) (WTree.node 501 (1, 3, 0, 0) (WTree.node 500 (3, 2504, 1252, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 503 (2, 2519, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 514 (1, 19, 0, 0) (WTree.node 509 (4, 2549, 1, 2) (WTree.node 507 (1, 3, 0, 0) (WTree.node 506 (1, 37, 0, 0) (WTree.node 505 (4, 3, 2, 562) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 508 (1, 7, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 512 (1, 23, 0, 0) (WTree.node 511 (2, 2559, 0, 0) (WTree.node 510 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 513 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 519 (1, 3, 0, 0) (WTree.node 517 (4, 3, 1, 1726) (WTree.node 516 (1, 3, 0, 0) (WTree.node 515 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 518 (3, 5188, 2594, 0) WTree.leaf WTree.leaf)) (WTree.node 522 (1, 3, 0, 0) (WTree.node 521 (1, 17, 0, 0) (WTree.node 520 (2, 217, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 523 (1, 13, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub544 : WTree :=
  (WTree.node 544 (3, 908, 454, 0) (WTree.node 534 (1, 3, 0, 0) (WTree.node 529 (1, 7, 0, 0) (WTree.node 527 (2, 377, 0, 0) (WTree.node 526 (1, 11, 0, 0) (WTree.node 525 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 528 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 532 (1, 73, 0, 0) (WTree.node 531 (1, 3, 0, 0) (WTree.node 530 (3, 5308, 2654, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 533 (1, 19, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 539 (2, 2699, 0, 0) (WTree.node 537 (1, 3, 0, 0) (WTree.node 536 (1, 7, 0, 0) (WTree.node 535 (1, 23, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 538 (1, 17, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 542 (1, 61, 0, 0) (WTree.node 541 (4, 3, 1, 14) (WTree.node 540 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 543 (1, 3, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 554 (1, 31, 0, 0) (WTree.node 549 (1, 3, 0, 0) (WTree.node 547 (2, 2739, 0, 0) (WTree.node 546 (1, 3, 0, 0) (WTree.node 545 (1, 53, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 548 (1, 11, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 552 (1, 3, 0, 0) (WTree.node 551 (2, 2759, 0, 0) (WTree.node 550 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 553 (1, 29, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 559 (1, 11, 0, 0) (WTree.node 557 (1, 7, 0, 0) (WTree.node 556 (3, 464, 232, 0) (WTree.node 555 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 558 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 562 (1, 13, 0, 0) (WTree.node 561 (1, 3, 0, 0) (WTree.node 560 (1, 71, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 563 (2, 2819, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub584 : WTree :=
  (WTree.node 584 (3, 2924, 1462, 0) (WTree.node 574 (3, 5748, 2874, 0) (WTree.node 569 (1, 41, 0, 0) (WTree.node 567 (1, 3, 0, 0) (WTree.node 566 (3, 436, 218, 0) (WTree.node 565 (4, 3, 1, 1886) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 568 (2, 711, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 572 (1, 17, 0, 0) (WTree.node 571 (1, 7, 0, 0) (WTree.node 570 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 573 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 579 (1, 3, 0, 0) (WTree.node 577 (4, 3, 3, 214) (WTree.node 576 (1, 3, 0, 0) (WTree.node 575 (1, 13, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 578 (1, 7, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 582 (1, 3, 0, 0) (WTree.node 581 (1, 11, 0, 0) (WTree.node 580 (1, 37, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 583 (2, 2919, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 594 (1, 3, 0, 0) (WTree.node 589 (1, 17, 0, 0) (WTree.node 587 (2, 2939, 0, 0) (WTree.node 586 (3, 5868, 2934, 0) (WTree.node 585 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 588 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 592 (1, 7, 0, 0) (WTree.node 591 (1, 3, 0, 0) (WTree.node 590 (1, 19, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 593 (4, 2969, 1, 2) WTree.leaf WTree.leaf))) (WTree.node 599 (1, 7, 0, 0) (WTree.node 597 (1, 3, 0, 0) (WTree.node 596 (1, 47, 0, 0) (WTree.node 595 (1, 59, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 598 (1, 53, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 602 (3, 6028, 3014, 0) (WTree.node 601 (1, 13, 0, 0) (WTree.node 600 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 603 (1, 3, 0, 0) WTree.leaf WTree.leaf)))))

private def wSub624 : WTree :=
  (WTree.node 624 (1, 3, 0, 0) (WTree.node 614 (1, 11, 0, 0) (WTree.node 609 (1, 3, 0, 0) (WTree.node 607 (2, 1013, 0, 0) (WTree.node 606 (1, 3, 0, 0) (WTree.node 605 (1, 73, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 608 (2, 761, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 612 (1, 3, 0, 0) (WTree.node 611 (1, 29, 0, 0) (WTree.node 610 (1, 41, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 613 (1, 7, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 619 (2, 3099, 0, 0) (WTree.node 617 (1, 37, 0, 0) (WTree.node 616 (1, 31, 0, 0) (WTree.node 615 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 618 (1, 3, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 622 (3, 6228, 3114, 0) (WTree.node 621 (1, 3, 0, 0) (WTree.node 620 (1, 7, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 623 (1, 17, 0, 0) WTree.leaf WTree.leaf)))) (WTree.node 634 (1, 7, 0, 0) (WTree.node 629 (4, 47, 1, 134) (WTree.node 627 (1, 3, 0, 0) (WTree.node 626 (3, 6268, 3134, 0) (WTree.node 625 (1, 11, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 628 (1, 19, 0, 0) WTree.leaf WTree.leaf)) (WTree.node 632 (3, 3164, 1582, 0) (WTree.node 631 (1, 71, 0, 0) (WTree.node 630 (1, 3, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 633 (1, 3, 0, 0) WTree.leaf WTree.leaf))) (WTree.node 639 (1, 3, 0, 0) (WTree.node 637 (4, 3, 1, 2126) (WTree.node 636 (1, 3, 0, 0) (WTree.node 635 (2, 3179, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 638 (3, 6388, 3194, 0) WTree.leaf WTree.leaf)) (WTree.node 642 (1, 3, 0, 0) (WTree.node 641 (1, 7, 0, 0) (WTree.node 640 (1, 13, 0, 0) WTree.leaf WTree.leaf) WTree.leaf) (WTree.node 643 (1, 47, 0, 0) WTree.leaf WTree.leaf)))))

private def wTree : WTree :=
  (WTree.node 322 (3, 1076, 538, 0) (WTree.node 161 (4, 809, 1, 2) (WTree.node 80 (3, 404, 202, 0) (WTree.node 40 (3, 204, 102, 0) wSub20 wSub60) (WTree.node 121 (1, 23, 0, 0) wSub101 wSub141)) (WTree.node 242 (1, 7, 0, 0) (WTree.node 202 (3, 2028, 1014, 0) wSub182 wSub222) (WTree.node 282 (1, 3, 0, 0) wSub262 wSub302))) (WTree.node 483 (1, 3, 0, 0) (WTree.node 403 (1, 7, 0, 0) (WTree.node 363 (1, 3, 0, 0) wSub343 wSub383) (WTree.node 443 (1, 23, 0, 0) wSub423 wSub463)) (WTree.node 564 (1, 3, 0, 0) (WTree.node 524 (1, 29, 0, 0) wSub504 wSub544) (WTree.node 604 (1, 23, 0, 0) wSub584 wSub624))))

private def checkSmallPrime (q : ℕ) : Bool :=
  q ≥ 3 && q % 2 == 1 && (List.range 40).all (fun i =>
    let d := 2 * i + 3
    !(d * d ≤ q) || q % d != 0)

private lemma prime_of_checkSmallPrime {q : ℕ} (hq : checkSmallPrime q = true) (hlt : q < 6500) :
    q.Prime ∧ 3 ≤ q := by
  unfold checkSmallPrime at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne] at hq
  obtain ⟨⟨hq3, hqodd⟩, hall⟩ := hq
  refine ⟨?_, hq3⟩
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun m hm2 hmlt hmdvd => ?_⟩
  obtain ⟨k, hk⟩ := hmdvd
  have hk2 : 2 ≤ k := by nlinarith
  have hle_m : q.minFac ≤ m := Nat.minFac_le_of_dvd hm2 ⟨k, hk⟩
  have hle_k : q.minFac ≤ k := Nat.minFac_le_of_dvd hk2 ⟨m, by linarith⟩
  have hmin_sq : q.minFac * q.minFac ≤ q := by
    calc
      q.minFac * q.minFac ≤ m * k := Nat.mul_le_mul hle_m hle_k
      _ = q := hk.symm
  have hmin_p : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : q.minFac ∣ q := Nat.minFac_dvd q
  have hmin_ne2 : q.minFac ≠ 2 := by
    intro h2
    rw [h2] at hmin_dvd
    omega
  have hmin_odd := hmin_p.odd_of_ne_two hmin_ne2
  obtain ⟨i, hi⟩ := hmin_odd
  have hi0 : i ≠ 0 := by
    intro h0
    rw [h0] at hi
    have := hmin_p.two_le
    omega
  have hi_le : i ≤ 40 := by nlinarith
  have hi_lt : i - 1 < 40 := by omega
  have hd_eq : 2 * (i - 1) + 3 = q.minFac := by omega
  rcases hall (i - 1) hi_lt with hnsq | hndvd
  · rw [hd_eq] at hnsq
    exact hnsq hmin_sq
  · rw [hd_eq] at hndvd
    exact hndvd (Nat.mod_eq_zero_of_dvd hmin_dvd)

private def checkIdx (j : ℕ) : Bool :=
  let t := 10 * j + 9
  if j == 0 || j == 169 then true
  else
    let w := wLookup wTree j
    let tag := w.1
    let a := w.2.1
    let b := w.2.2.1
    let c := w.2.2.2
    if tag == 1 then
      decide (1 < a ∧ a < t ∧ t % a == 0)
    else if tag == 2 then
      decide (a < 8192 ∧ a % 2 == 1 ∧ bpow2 13 a t == 1)
    else if tag == 3 then
      decide (a < 8192 ∧ b < 8192 ∧ a == 2 * b ∧ b % 2 == 0 ∧ bpow2 13 a t == 1 ∧ bpow2 13 b t != 1)
    else if tag == 4 then
      checkSmallPrime a && decide (a < 6500 ∧ a % 3 != 1 ∧ a ^ b * c < 8192 ∧ c < 8192 ∧
        bpow2 13 (a ^ b * c) t == 1 ∧ bpow2 13 c t != 1)
    else
      false

private def allChecked_box : { _u : Unit // (List.range 644).all checkIdx = true } :=
  ⟨(), by decide +kernel⟩

private theorem not_dvd_two_pow_add_one {d t : ℕ} (hodd : Odd d)
    (spec : ∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1)
    (htp : t.Prime) (ht19 : 19 ≤ t) (htmod : t % 10 = 9) (ht1699 : t ≠ 1699)
    (hlt : t < 6449) : ¬ t ∣ 2 ^ d + 1 := by
  intro hdvd
  let j : ℕ := t / 10
  have hj_lt : j < 644 := by dsimp [j]; omega
  have htj : 10 * j + 9 = t := by dsimp [j]; omega
  have hj0 : j ≠ 0 := by dsimp [j]; omega
  have hj169 : j ≠ 169 := by dsimp [j]; omega
  have hchk := (List.all_eq_true.mp allChecked_box.2) j (List.mem_range.mpr hj_lt)
  unfold checkIdx at hchk
  have hj_or : (j == 0 || j == 169) = false := by
    simp [hj0, hj169]
  rw [hj_or] at hchk
  simp only [htj, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hchk
  let _ : Fact t.Prime := ⟨htp⟩
  have hneg : (2 : ZMod t) ^ d = -1 := by
    have hz : ((2 ^ d + 1 : ℕ) : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff _ t).mpr hdvd
    push_cast at hz
    linear_combination hz
  have h2d : (2 : ZMod t) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hne1 : (-1 : ZMod t) ≠ 1 := by
    intro heq
    have h20 : ((2 : ℕ) : ZMod t) = 0 := by push_cast; linear_combination -heq
    have htd2 : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp h20
    have := Nat.le_of_dvd (by decide) htd2
    omega
  set w := wLookup wTree j
  set tag := w.1
  set a := w.2.1
  set b := w.2.2.1
  set c := w.2.2.2
  have pow1_of_bpow {n : ℕ} (hn : n < 8192) (hp : bpow2 13 n t = 1) : (2 : ZMod t) ^ n = 1 := by
    have hc := bpow2_eq 13 n t (by simpa using hn)
    rw [hp, Nat.cast_one] at hc
    exact hc.symm
  have pow_ne1_of_bpow {n : ℕ} (hn : n < 8192) (hp : bpow2 13 n t ≠ 1) : (2 : ZMod t) ^ n ≠ 1 := by
    intro h1
    have hc := (bpow2_eq 13 n t (by simpa using hn)).trans h1
    have hlt_t : bpow2 13 n t < t := by
      unfold bpow2
      split_ifs <;> exact Nat.mod_lt _ (by omega)
    have h1lt : 1 < t := by omega
    have hmod := (ZMod.natCast_eq_natCast_iff' (bpow2 13 n t) 1 t).mp (by simpa using hc)
    rw [Nat.mod_eq_of_lt hlt_t, Nat.mod_eq_of_lt h1lt] at hmod
    exact hp hmod
  have pow_gcd_one {o : ℕ} (ho1 : (2 : ZMod t) ^ o = 1) : (2 : ZMod t) ^ Nat.gcd (2 * d) o = 1 := by
    have hd1 : orderOf (2 : ZMod t) ∣ 2 * d := orderOf_dvd_of_pow_eq_one h2d
    have hd2 : orderOf (2 : ZMod t) ∣ o := orderOf_dvd_of_pow_eq_one ho1
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hd1 hd2)
  by_cases htag1 : tag = 1
  · rw [if_pos htag1] at hchk
    simp only [decide_eq_true_eq] at hchk
    obtain ⟨ha1, hat, hmod0⟩ := hchk
    have hdvd_a : a ∣ t := Nat.dvd_of_mod_eq_zero hmod0
    rcases htp.eq_one_or_self_of_dvd a hdvd_a with ha_eq | ha_eq <;> omega
  · by_cases htag2 : tag = 2
    · rw [if_neg htag1, if_pos htag2] at hchk
      simp only [decide_eq_true_eq] at hchk
      obtain ⟨ha_lt, ha_odd, hp1⟩ := hchk
      have ho1 : (2 : ZMod t) ^ a = 1 := pow1_of_bpow ha_lt hp1
      have hodd_a : Odd a := Nat.odd_iff.mpr ha_odd
      have lhs : ((2 : ZMod t) ^ d) ^ a = -1 := by rw [hneg, hodd_a.neg_pow, one_pow]
      have rhs : ((2 : ZMod t) ^ d) ^ a = 1 := by rw [← pow_mul, mul_comm, pow_mul, ho1, one_pow]
      exact hne1 (lhs.symm.trans rhs)
    · by_cases htag3 : tag = 3
      · rw [if_neg htag1, if_neg htag2, if_pos htag3] at hchk
        simp only [decide_eq_true_eq, bne_iff_ne] at hchk
        obtain ⟨ha_lt, hb_lt, ha_eq, hb_even, hp1, hp_ne⟩ := hchk
        have ho1 : (2 : ZMod t) ^ a = 1 := pow1_of_bpow ha_lt hp1
        have hs_ne1 : (2 : ZMod t) ^ b ≠ 1 := pow_ne1_of_bpow hb_lt hp_ne
        have hgcd_dvd : Nat.gcd (2 * d) a ∣ b := by
          obtain ⟨u2, hu2⟩ := (show 2 ∣ b by omega)
          obtain ⟨m, rfl⟩ := hodd
          rw [ha_eq, hu2, Nat.gcd_mul_left 2 (2 * m + 1) (2 * u2)]
          refine Nat.mul_dvd_mul_left 2 ?_
          have hcop : Nat.Coprime (2 * m + 1) 2 := by simp [Nat.coprime_two_right]
          exact (hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
        obtain ⟨z, hz⟩ := hgcd_dvd
        apply hs_ne1
        rw [hz, pow_mul, pow_gcd_one ho1, one_pow]
      · by_cases htag4 : tag = 4
        · rw [if_neg htag1, if_neg htag2, if_neg htag3, if_pos htag4] at hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
          obtain ⟨hq_sm, ha_65, ha_mod3, habc_lt, hc_lt, hp1, hp_ne⟩ := hchk
          obtain ⟨hqp, ha3⟩ := prime_of_checkSmallPrime hq_sm ha_65
          have ho1 : (2 : ZMod t) ^ (a ^ b * c) = 1 := pow1_of_bpow habc_lt hp1
          have hs_ne1 : (2 : ZMod t) ^ c ≠ 1 := pow_ne1_of_bpow hc_lt hp_ne
          have hnd_d : ¬ a ∣ d := fun hqd => ha_mod3 (spec a hqp hqd)
          have ha_ne2 : a ≠ 2 := by omega
          have hcop2 : Nat.Coprime (a ^ b) 2 :=
            ((Nat.coprime_primes hqp Nat.prime_two).mpr ha_ne2).pow_left b
          have hcopd : Nat.Coprime (a ^ b) d :=
            (hqp.coprime_iff_not_dvd.mpr hnd_d).pow_left b
          have hcop2d : Nat.Coprime (2 * d) (a ^ b) := (hcop2.mul_right hcopd).symm
          have hgcd_dvd : Nat.gcd (2 * d) (a ^ b * c) ∣ c :=
            (hcop2d.coprime_dvd_left (Nat.gcd_dvd_left _ _)).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
          obtain ⟨z, hz⟩ := hgcd_dvd
          apply hs_ne1
          rw [hz, pow_mul, pow_gcd_one ho1, one_pow]
        · rw [if_neg htag1, if_neg htag2, if_neg htag3, if_neg htag4] at hchk
          cases hchk

theorem seed_prime_ge_6449 {d t u M : ℕ} {U : Finset ℕ}
    (_hd19 : 19 ≤ d) (hodd : Odd d) (spec : ∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1)
    (htp : t.Prime) (ht19 : 19 ≤ t) (hu0 : 0 < u) (htu : t + 1 = 10 * u) (hM : 2 ^ d + 1 = t * M)
    (hU : ∀ r ∈ U, r.Prime ∧ 11 ≤ r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) ∧ r ≠ t ∧ ¬ 5 ∣ r + 1)
    (hbal : M * u * (∏ r ∈ U, (r + 1)) = 2 ^ (d - 11) * 243 * (∏ r ∈ U, r)) :
    6449 ≤ t := by
  by_contra! hlt
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hM
    have hpos : 0 < 2 ^ d + 1 := by positivity
    omega
  have hMu0 : M * u ≠ 0 := mul_ne_zero hM0 hu0.ne'
  have hprU : ∀ r ∈ U, r.Prime ∧ 3 < r := fun r hr =>
    ⟨(hU r hr).1, by have := (hU r hr).2.1; omega⟩
  have hbal3 : (M * u) * (∏ r ∈ U, (r + 1)) = 2 ^ (d - 11) * 3 ^ 5 * (∏ r ∈ U, r) := by
    simpa only [show (3 : ℕ) ^ 5 = 243 by decide] using hbal
  obtain ⟨hroot, -, -, -⟩ := ledger_data hMu0 hprU hbal3
  by_cases ht1699 : t = 1699
  · subst ht1699
    have hu170 : u = 170 := by omega
    have h17_dvd : 17 ∣ M * u := by rw [hu170]; exact dvd_mul_of_dvd_right (by decide) M
    have h17_in : 17 ∈ U := hroot 17 (by decide) (by decide) h17_dvd
    exact (hU 17 h17_in).2.2.1 (by decide)
  · have htmod : t % 10 = 9 := by omega
    exact not_dvd_two_pow_add_one hodd spec htp ht19 htmod ht1699 hlt ⟨M, hM⟩

theorem forced_small_branch {d t u M : ℕ} {U : Finset ℕ}
    (hd19 : 19 ≤ d) (ht6449 : 6449 ≤ t) (hu0 : 0 < u) (htu : t + 1 = 10 * u) (hM : 2 ^ d + 1 = t * M)
    (hU : ∀ r ∈ U, r.Prime ∧ 11 ≤ r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) ∧ r ≠ t ∧ ¬ 5 ∣ r + 1)
    (hbud : (t + 1).factorization 3 + (∑ r ∈ U, (r + 1).factorization 3) = 4)
    (hbal : M * u * (∏ r ∈ U, (r + 1)) = 2 ^ (d - 11) * 243 * (∏ r ∈ U, r)) :
    11 ∈ U ∨ (23 ∈ U ∧ 31 ∈ U) := by
  classical
  by_contra! hmiss
  obtain ⟨hn11, hn23_31⟩ := hmiss
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hM
    have hpos : 0 < 2 ^ d + 1 := by positivity
    omega
  have hMu0 : M * u ≠ 0 := mul_ne_zero hM0 hu0.ne'
  have hpr3 : ∀ r ∈ U, r.Prime ∧ 3 < r := fun r hr =>
    ⟨(hU r hr).1, by have := (hU r hr).2.1; omega⟩
  have hpr7 : ∀ r ∈ U, r.Prime ∧ 7 < r := fun r hr =>
    ⟨(hU r hr).1, by have := (hU r hr).2.1; omega⟩
  have hbal3 : (M * u) * (∏ r ∈ U, (r + 1)) = 2 ^ (d - 11) * 3 ^ 5 * (∏ r ∈ U, r) := by
    simpa only [show (3 : ℕ) ^ 5 = 243 by decide] using hbal
  obtain ⟨-, hedge, hunique, -⟩ := ledger_data hMu0 hpr3 hbal3
  have hbud4 : (∑ r ∈ U, (r + 1).factorization 3) ≤ 4 := by omega
  let E := U.filter (fun r => ¬ ∃ q ∈ U, q ∣ r + 1)
  have hsub : E ⊆ U := Finset.filter_subset _ _
  have hterm (r : ℕ) (hr : r ∈ E) (q : ℕ) (qp : q.Prime) (hq3 : 3 < q) (dv : q ∣ r + 1) : False :=
    (Finset.mem_filter.mp hr).2 ⟨q, hedge r (hsub hr) q qp hq3 dv, dv⟩
  have hchild : ∀ i ∈ U \ E, ∃ q ∈ U, q ∣ i + 1 := by
    intro i hi
    obtain ⟨hiU, hiE⟩ := Finset.mem_sdiff.mp hi
    by_contra hno
    exact hiE (Finset.mem_filter.mpr ⟨hiU, hno⟩)
  obtain ⟨w, hcharge, hpot, hw11, hw23, hw47, hw53, hw71, hw127⟩ :=
    six_caps U E hsub hpr7 hchild hunique
  let H := E.filter (fun r => ¬ 3 ∣ r + 1 ∧ r ≠ 31 ∧ r ≠ 127)
  let tail := fun r => if r ∈ H then 4 / ((r : ℚ) + 1) else 0
  have htb : (∑ r ∈ E, tail r) ≤ 1 / 1024 := by
    have hinter : E.filter (fun r => r ∈ H) = H := by
      ext r
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    simp only [tail, ← Finset.sum_filter, hinter]
    apply (pure_tail H 13 _).trans (by norm_num)
    intro r hr
    obtain ⟨he, n3, n31, n127⟩ := Finset.mem_filter.mp hr
    obtain ⟨e, ep⟩ := plain_leaf (r := r) (fun q qp ne dv => by
      by_cases h3 : q = 3
      · exact n3 (h3 ▸ dv)
      · exact hterm r he q qp (by have := qp.two_le; omega) dv)
    refine ⟨e, ?_, ep⟩
    by_contra! bad
    have small : ∀ i : Fin 13, ∀ x : ℕ, 7 < x → x ≠ 31 → x ≠ 127 → x + 1 = 2 ^ i.val → ¬ x.Prime := by
      intro i x hx a b h
      fin_cases i <;> norm_num at h <;> first | omega | (have k := Nat.eq_sub_of_add_eq h; subst x; norm_num)
    exact small ⟨e, bad⟩ r (hpr7 r (hsub he)).2 n31 n127 ep (hpr7 r (hsub he)).1
  let v := fun r : ℕ => (11 / 1000 : ℚ) * (r + 1).factorization 3
  have hvb : (∑ r ∈ E, v r) ≤ 44 / 1000 := by
    have e := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => (r + 1).factorization 3) hsub (by simp)
    have ei : (∑ r ∈ E, ((r + 1).factorization 3 : ℚ)) ≤ 4 := by exact_mod_cast e.trans hbud4
    simp only [v, ← Finset.mul_sum]; linarith
  have indicator (s : ℕ) (c : ℚ) (hc : 0 ≤ c) : (∑ r ∈ E, if r = s then c else 0) ≤ c := by
    simp only [Finset.sum_ite_eq']; split <;> simp_all
  have indicator_out (s : ℕ) (hs : s ∉ U) (c : ℚ) : (∑ r ∈ E, if r = s then c else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hrs : r ≠ s := fun heq => hs (heq ▸ hsub hr)
    simp [hrs]
  let extra := fun r : ℕ => (if r = 23 then (42 : ℚ) / 1000 else 0) +
    (if r = 47 then 17 / 1000 else 0) + (if r = 31 then 1 / 15 else 0) +
    (if r = 127 then 21 / 2000 else 0)
  have extra0 (r : ℕ) : 0 ≤ extra r := by dsimp [extra]; positivity
  have each : ∀ r ∈ E, w r ≤ v r + extra r + tail r := by
    intro r hr
    have mem := hsub hr
    have hr11 : r ≠ 11 := fun heq => hn11 (heq ▸ mem)
    have h7 := (hpr7 r mem).2
    have ht0 : 0 ≤ tail r := by dsimp [tail]; split <;> positivity
    have hv0 : 0 ≤ v r := by dsimp [v]; positivity
    have hx0 := extra0 r
    by_cases paid : 3 ∣ r + 1
    · have u1 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero r) paid
      have uq : (1 : ℚ) ≤ (r + 1).factorization 3 := by exact_mod_cast u1
      have vv : 11 / 1000 ≤ v r := by dsimp [v]; linarith
      by_cases big : 191 ≤ r
      · have rq : (191 : ℚ) ≤ r := by exact_mod_cast big
        have b : 2 / ((r : ℚ) - 1) ≤ 11 / 1000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
        linarith [hpot r hr]
      have cases := paid_options (hU r mem).1 h7 (by omega) (hU r mem).2.2.1 paid (hterm r hr)
      simp only [Finset.mem_insert, Finset.mem_singleton] at cases
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hr11
      · norm_num [extra]; linarith
      · norm_num [extra]; linarith
      · have u3 : 3 ≤ (54 : ℕ).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 54 ≠ 0)).mp (by decide)
        have q3 : (3 : ℚ) ≤ (54 : ℕ).factorization 3 := by exact_mod_cast u3
        have vq : 33 / 1000 ≤ v 53 := by change _ ≤ (11 / 1000 : ℚ) * ((54 : ℕ).factorization 3 : ℚ); linarith
        linarith
      · have u2 : 2 ≤ (72 : ℕ).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 72 ≠ 0)).mp (by decide)
        have q2 : (2 : ℚ) ≤ (72 : ℕ).factorization 3 := by exact_mod_cast u2
        have vq : 22 / 1000 ≤ v 71 := by change _ ≤ (11 / 1000 : ℚ) * ((72 : ℕ).factorization 3 : ℚ); linarith
        linarith
      · have u3 : 3 ≤ (108 : ℕ).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 108 ≠ 0)).mp (by decide)
        have q3 : (3 : ℚ) ≤ (108 : ℕ).factorization 3 := by exact_mod_cast u3
        have vq : 33 / 1000 ≤ v 107 := by change _ ≤ (11 / 1000 : ℚ) * ((108 : ℕ).factorization 3 : ℚ); linarith
        have z := hpot 107 hr
        norm_num at z
        linarith
    · by_cases a : r = 31
      · subst r; have b := hpot 31 hr; norm_num [extra] at b ⊢; linarith
      by_cases b : r = 127
      · subst r; norm_num [extra]; linarith
      have he : r ∈ H := Finset.mem_filter.mpr ⟨hr, paid, a, b⟩
      have t_eq : tail r = 4 / ((r : ℚ) + 1) := if_pos he
      linarith [(hpot r hr).trans (pot_four h7)]
  have total := Finset.sum_le_sum each
  simp only [extra, Finset.sum_add_distrib] at total
  have hupper : (∑ r ∈ U, 1 / ((r : ℚ) + 1)) < 157 / 1000 := by
    by_cases h23 : 23 ∈ U
    · have hn31 : 31 ∉ U := hn23_31 h23
      have z31 := indicator_out 31 hn31 (1 / 15)
      linarith [indicator 23 (42 / 1000) (by norm_num), indicator 47 (17 / 1000) (by norm_num),
        indicator 127 (21 / 2000) (by norm_num)]
    · have z23 := indicator_out 23 h23 (42 / 1000)
      linarith [indicator 47 (17 / 1000) (by norm_num), indicator 31 (1 / 15) (by norm_num),
        indicator 127 (21 / 2000) (by norm_num)]
  -- Lower bound on ∑ r ∈ U, 1 / (r + 1) via loss_sum
  have hfull_nat : (2 ^ d + 1) * (t + 1) * (∏ r ∈ U, (r + 1)) =
      2 ^ (d - 11) * 2430 * t * (∏ r ∈ U, r) := by
    calc
      (2 ^ d + 1) * (t + 1) * (∏ r ∈ U, (r + 1))
        = 10 * t * (M * u * (∏ r ∈ U, (r + 1))) := by rw [hM, htu]; ring
      _ = 10 * t * (2 ^ (d - 11) * 243 * (∏ r ∈ U, r)) := by rw [hbal]
      _ = 2 ^ (d - 11) * 2430 * t * (∏ r ∈ U, r) := by ring
  have hshift : (2 : ℚ) ^ d = 2 ^ (d - 11) * 2048 := by
    have hs_nat : 2 ^ d = 2 ^ (d - 11) * 2 ^ 11 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 11 ≤ d)]
    exact_mod_cast hs_nat
  have hfull_q : ((2 : ℚ) ^ d + 1) * ((t : ℚ) + 1) * (∏ r ∈ U, ((r : ℚ) + 1)) =
      (2 : ℚ) ^ (d - 11) * 2430 * (t : ℚ) * (∏ r ∈ U, (r : ℚ)) := by
    have hq_cast := congrArg (Nat.cast : ℕ → ℚ) hfull_nat
    push_cast at hq_cast
    exact hq_cast
  have hpos_prod : 0 < (∏ r ∈ U, ((r : ℚ) + 1)) := Finset.prod_pos (fun _ _ => by positivity)
  have htq_pos : (0 : ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  have hprod_eq : (∏ r ∈ U, (r : ℚ) / (r + 1)) =
      (2048 * ((2 : ℚ) ^ d + 1) * ((t : ℚ) + 1)) / (2430 * (2 : ℚ) ^ d * (t : ℚ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hpos_prod.ne' (by positivity)]
    calc
      (∏ r ∈ U, (r : ℚ)) * (2430 * (2 : ℚ) ^ d * (t : ℚ))
        = 2048 * ((2 : ℚ) ^ (d - 11) * 2430 * (t : ℚ) * (∏ r ∈ U, (r : ℚ))) := by rw [hshift]; ring
      _ = 2048 * (((2 : ℚ) ^ d + 1) * ((t : ℚ) + 1) * (∏ r ∈ U, ((r : ℚ) + 1))) := by rw [← hfull_q]
      _ = 2048 * ((2 : ℚ) ^ d + 1) * ((t : ℚ) + 1) * (∏ r ∈ U, ((r : ℚ) + 1)) := by ring
  have hd_lo : (524288 : ℚ) ≤ (2 : ℚ) ^ d := by
    have : 2 ^ 19 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd19
    exact_mod_cast this
  have ht_lo : (6449 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht6449
  have hprod_lt : (∏ r ∈ U, (r : ℚ) / (r + 1)) < 843 / 1000 := by
    rw [hprod_eq]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h1 : 2048000 * (2 : ℚ) ^ d ≤ 480 * (2 : ℚ) ^ d * (t : ℚ) := by nlinarith
    have h2 : 2048000 * (t : ℚ) + 2048000 < 10 * (2 : ℚ) ^ d * (t : ℚ) := by nlinarith
    linarith
  have hloss := loss_sum U
  linarith

end R2H1R2H2R1H1Helper

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H1_R1

open scoped BigOperators

/-- Dense small-anchor regime with `6449 ≤ t`, `11 ∈ U`, and `23 ∈ U`. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ d t u M : ℕ, 19 ≤ d → Odd d → (∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1) →
    t.Prime → 6449 ≤ t → 0 < u → t + 1 = 10 * u → 2 ^ d + 1 = t * M →
    ∀ U : Finset ℕ, (∀ r ∈ U, r.Prime ∧ 11 ≤ r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) ∧ r ≠ t ∧ ¬ 5 ∣ r + 1) →
    (t + 1).factorization 3 + (∑ r ∈ U, (r + 1).factorization 3) = 4 →
    M * u * (∏ r ∈ U, (r + 1)) = 2 ^ (d - 11) * 243 * (∏ r ∈ U, r) →
    11 ∈ U → 23 ∈ U → d ≤ L

/-- Solo-11 regime with `6449 ≤ t`, `11 ∈ U`, and `23 ∉ U`. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ d t u M : ℕ, 19 ≤ d → Odd d → (∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1) →
    t.Prime → 6449 ≤ t → 0 < u → t + 1 = 10 * u → 2 ^ d + 1 = t * M →
    ∀ U : Finset ℕ, (∀ r ∈ U, r.Prime ∧ 11 ≤ r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) ∧ r ≠ t ∧ ¬ 5 ∣ r + 1) →
    (t + 1).factorization 3 + (∑ r ∈ U, (r + 1).factorization 3) = 4 →
    M * u * (∏ r ∈ U, (r + 1)) = 2 ^ (d - 11) * 243 * (∏ r ∈ U, r) →
    11 ∈ U → 23 ∉ U → d ≤ L

/-- `11 ∉ U` regime with `6449 ≤ t`, `23 ∈ U`, and `31 ∈ U`. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ d t u M : ℕ, 19 ≤ d → Odd d → (∀ q : ℕ, q.Prime → q ∣ d → q % 3 = 1) →
    t.Prime → 6449 ≤ t → 0 < u → t + 1 = 10 * u → 2 ^ d + 1 = t * M →
    ∀ U : Finset ℕ, (∀ r ∈ U, r.Prime ∧ 11 ≤ r ∧ r ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) ∧ r ≠ t ∧ ¬ 5 ∣ r + 1) →
    (t + 1).factorization 3 + (∑ r ∈ U, (r + 1).factorization 3) = 4 →
    M * u * (∏ r ∈ U, (r + 1)) = 2 ^ (d - 11) * 243 * (∏ r ∈ U, r) →
    11 ∉ U → 23 ∈ U → 31 ∈ U → d ≤ L

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1.H1 := by
  rintro ⟨L1, h1⟩ ⟨L2, h2⟩ ⟨L3, h3⟩
  refine ⟨max L1 (max L2 L3), ?_⟩
  intro d t u M hd19 hodd spec htp ht19 hu0 htu hM U hU hbud hbal
  have ht6449 : 6449 ≤ t :=
    R2H1R2H2R1H1Helper.seed_prime_ge_6449 hd19 hodd spec htp ht19 hu0 htu hM hU hbal
  have hbranch :=
    R2H1R2H2R1H1Helper.forced_small_branch hd19 ht6449 hu0 htu hM hU hbud hbal
  by_cases h11 : 11 ∈ U
  · by_cases h23 : 23 ∈ U
    · exact (h1 d t u M hd19 hodd spec htp ht6449 hu0 htu hM U hU hbud hbal h11 h23).trans
        (le_max_left _ _)
    · exact (h2 d t u M hd19 hodd spec htp ht6449 hu0 htu hM U hU hbud hbal h11 h23).trans
        (le_trans (le_max_left _ _) (le_max_right _ _))
  · rcases hbranch with h11' | ⟨h23, h31⟩
    · exact absurd h11' h11
    · exact (h3 d t u M hd19 hodd spec htp ht6449 hu0 htu hM U hU hbud hbal h11 h23 h31).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H1_R1
