import OMAReductions.R_OeisA191004_conjecture_2_R1_H2_R1
import Mathlib

/-! Each odd `3003 < m ≤ 5000`: explicit primes `p, q` with `m = p + 2q`; the prime factors of `m` are read off an
explicit factorisation and each Jacobi symbol is evaluated by `norm_num`. -/

theorem OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac (m q : ℕ) (l : List ℕ) (hl : l.prod = m) (hpr : ∀ a ∈ l, a.Prime)
    (hj : ∀ a ∈ l, jacobiSym (q : ℤ) a = 1) : ∀ p' ∈ m.primeFactors, jacobiSym (q : ℤ) p' = 1 := by
  intro p' hp'
  have hp := Nat.prime_of_mem_primeFactors hp'
  have hd : p' ∣ l.prod := hl ▸ Nat.dvd_of_mem_primeFactors hp'
  obtain ⟨a, ha, hda⟩ := (Nat.prime_iff.mp hp).dvd_prod_iff.mp hd
  have := (Nat.prime_dvd_prime_iff_eq hp (hpr a ha)).mp hda
  subst this
  exact hj p' ha

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA191004_conjecture_2_R1_H2_R1.H1 := by
  intro m h0 h1 h2 hN
  interval_cases m
  · exfalso; revert h1; decide
  · exact ⟨2803, 101, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3005 101 [5, 601] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2801, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3007 103 [31, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2971, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3009 19 [3, 17, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3001, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3011 5 [3011] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2711, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3013 151 [23, 131] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2713, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3015 151 [3, 3, 5, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2971, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3017 23 [7, 431] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3019 31 [3019] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2287, 367, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3021 367 [3, 19, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3019, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3023 2 [3023] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2963, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3025 31 [5, 5, 11, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2953, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3027 37 [3, 1009] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2971, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3029 29 [13, 233] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3031 37 [7, 433] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3019, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3033 7 [3, 3, 337] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2953, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3035 41 [5, 607] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2999, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3037 19 [3037] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3001, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3039 19 [3, 1013] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3037, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3041 2 [3041] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3043 43 [17, 179] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨1783, 631, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3045 631 [3, 5, 7, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3041, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3047 3 [11, 277] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3011, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3049 19 [3049] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3037, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3051 7 [3, 3, 3, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2887, 83, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3053 83 [43, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2897, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3055 79 [5, 13, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3019, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3057 19 [3, 1019] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2593, 233, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3059 233 [7, 19, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2843, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3061 109 [3061] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2917, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3063 73 [3, 1021] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2887, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3065 89 [5, 613] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3041, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3067 13 [3067] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2311, 379, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3069 379 [3, 3, 11, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3049, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3071 11 [37, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2819, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3073 127 [7, 439] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2953, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3075 61 [3, 5, 5, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2803, 137, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3077 137 [17, 181] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2861, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3079 109 [3079] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2719, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3081 181 [3, 13, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3001, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3083 41 [3083] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3023, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3085 31 [5, 617] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3001, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3087 43 [3, 3, 7, 7, 7] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3079, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3089 5 [3089] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2777, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3091 157 [11, 281] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3067, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3093 13 [3, 1031] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2953, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3095 71 [5, 619] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3011, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3097 43 [19, 163] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3061, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3099 19 [3, 1033] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2887, 107, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3101 107 [7, 443] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2801, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3103 151 [29, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2803, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3105 151 [3, 3, 3, 5, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3049, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3107 29 [13, 239] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3023, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3109 43 [3109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2857, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3111 127 [3, 17, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3067, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3113 23 [11, 283] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3115 79 [5, 7, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3079, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3117 19 [3, 1039] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3109, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3119 5 [3119] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3083, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3121 19 [3121] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3061, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3123 31 [3, 3, 347] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3067, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3125 29 [5, 5, 5, 5, 5] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2801, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3127 163 [53, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2467, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3129 331 [3, 7, 149] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3121, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3131 5 [31, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3011, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3133 61 [13, 241] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2677, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3135 229 [3, 5, 11, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3079, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3137 29 [3137] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2777, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3139 181 [43, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3079, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3141 31 [3, 3, 349] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3121, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3143 11 [7, 449] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2843, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3145 151 [5, 17, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3121, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3147 13 [3, 1049] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2971, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3149 89 [47, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2729, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3151 211 [23, 137] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3067, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3153 43 [3, 1051] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2953, 101, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3155 101 [5, 631] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3083, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3157 37 [7, 11, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3037, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3159 61 [3, 3, 3, 3, 3, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3019, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3161 71 [29, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3137, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3163 13 [3163] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2887, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3165 139 [3, 5, 211] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3167 2 [3167] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3169 3 [3169] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2917, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3171 127 [3, 7, 151] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3079, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3173 47 [19, 167] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3137, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3175 19 [5, 5, 127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2731, 223, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3177 223 [3, 3, 353] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3061, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3179 59 [11, 17, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3119, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3181 31 [3181] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3169, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3183 7 [3, 1061] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2803, 191, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3185 191 [5, 7, 7, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3041, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3187 73 [3187] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3189 13 [3, 1063] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3187, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3191 2 [3191] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2999, 97, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3193 97 [31, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3037, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3195 79 [3, 3, 5, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2851, 173, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3197 173 [23, 139] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3041, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3199 79 [7, 457] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨1879, 661, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3201 661 [3, 11, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3181, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3203 11 [3203] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2903, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3205 151 [5, 641] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3181, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3207 13 [3, 1069] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3209 23 [3209] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3089, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3211 61 [13, 13, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3079, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3213 67 [3, 3, 3, 7, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3037, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3215 89 [5, 643] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3203, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3217 7 [3217] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2917, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3219 151 [3, 29, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3187, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3221 17 [3221] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3089, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3223 67 [11, 293] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3225 31 [3, 5, 5, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3181, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3227 23 [7, 461] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3167, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3229 31 [3229] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2749, 241, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3231 241 [3, 3, 359] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3019, 107, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3233 107 [53, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2693, 271, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3235 271 [5, 647] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2683, 277, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3237 277 [3, 13, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3229, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3239 5 [41, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3083, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3241 79 [7, 463] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2689, 277, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3243 277 [3, 23, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2467, 389, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3245 389 [5, 11, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3221, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3247 13 [17, 191] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3249 43 [3, 3, 19, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3229, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3251 11 [3251] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3119, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3253 67 [3253] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3037, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3255 109 [3, 5, 7, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3253, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3257 2 [3257] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3221, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3259 19 [3259] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2803, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3261 229 [3, 1087] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3257, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3263 3 [13, 251] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3203, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3265 31 [5, 653] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3061, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3267 103 [3, 3, 3, 11, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3269 53 [7, 467] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2909, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3271 181 [3271] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3259, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3273 7 [3, 1091] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3253, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3275 11 [5, 5, 131] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3251, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3277 13 [29, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3253, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3279 13 [3, 1093] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3281 59 [17, 193] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3209, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3283 37 [7, 7, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3285 61 [3, 3, 5, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3121, 83, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3287 83 [19, 173] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨1571, 859, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3289 859 [11, 13, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3169, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3291 61 [3, 1097] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3271, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3293 11 [37, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3257, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3295 19 [5, 659] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3297 67 [3, 7, 157] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3253, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3299 23 [3299] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3083, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3301 109 [3301] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3229, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3303 37 [3, 3, 367] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3187, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3305 59 [5, 661] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3221, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3307 43 [3307] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3187, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3309 61 [3, 1103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2677, 317, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3311 317 [7, 11, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3307, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3313 3 [3313] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨1657, 829, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3315 829 [3, 5, 13, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3019, 149, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3317 149 [31, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2753, 283, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3319 283 [3319] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3259, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3321 31 [3, 3, 3, 3, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3229, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3323 47 [3323] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2243, 541, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3325 541 [5, 5, 7, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3301, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3327 13 [3, 1109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3319, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3329 5 [3329] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3257, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3331 37 [3331] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3271, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3333 31 [3, 11, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3217, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3335 59 [5, 23, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3331, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3337 3 [47, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3253, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3339 43 [3, 3, 7, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3307, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3341 17 [13, 257] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3257, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3343 43 [3343] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3307, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3345 19 [3, 5, 223] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3347 17 [3347] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2903, 223, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3349 223 [17, 197] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3229, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3351 61 [3, 1117] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3331, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3353 11 [7, 479] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 199, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3355 199 [5, 11, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3343, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3357 7 [3, 3, 373] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3301, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3359 29 [3359] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3347, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3361 7 [3361] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3037, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3363 163 [3, 19, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3307, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3365 29 [5, 673] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2693, 337, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3367 337 [7, 13, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3331, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3369 19 [3, 1123] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3361, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3371 5 [3371] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3119, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3373 127 [3373] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3375 31 [3, 3, 3, 5, 5, 5] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3271, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3377 53 [11, 307] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3379 211 [31, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3079, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3381 151 [3, 7, 7, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2857, 263, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3383 263 [17, 199] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2963, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3385 211 [5, 677] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3373, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3387 7 [3, 1129] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3343, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3389 23 [3389] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3329, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3391 31 [3391] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3187, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3393 103 [3, 3, 13, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3373, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3395 11 [5, 7, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3371, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3397 13 [43, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2953, 223, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3399 223 [3, 11, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3391, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3401 5 [19, 179] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3329, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3403 37 [41, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3187, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3405 109 [3, 5, 227] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3407 47 [3407] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3023, 193, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3409 193 [7, 487] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3373, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3411 19 [3, 3, 379] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3391, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3413 11 [3413] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3415 229 [5, 683] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3417 127 [3, 17, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3413, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3419 3 [13, 263] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2963, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3421 229 [11, 311] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3121, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3423 151 [3, 7, 163] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3307, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3425 59 [5, 5, 137] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2333, 547, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3427 547 [23, 149] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3391, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3429 19 [3, 3, 3, 127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3253, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3431 89 [47, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3407, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3433 13 [3433] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3435 61 [3, 5, 229] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3079, 179, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3437 179 [7, 491] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2741, 349, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3439 349 [19, 181] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3307, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3441 67 [3, 31, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3301, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3443 71 [11, 313] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3023, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3445 211 [5, 13, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3433, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3447 7 [3, 3, 383] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3343, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3449 53 [3449] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨1613, 919, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3451 919 [7, 17, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3319, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3453 67 [3, 1151] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3455 71 [5, 691] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3371, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3457 43 [3457] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3433, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3459 13 [3, 1153] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3187, 137, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3461 137 [3461] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3449, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3463 7 [3463] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2803, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3465 331 [3, 3, 5, 7, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3461, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3467 3 [3467] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3469 3 [3469] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3471 79 [3, 13, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3469, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3473 2 [23, 151] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3413, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3475 31 [5, 5, 139] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3331, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3477 73 [3, 19, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3121, 179, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3479 179 [7, 7, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3467, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3481 7 [59, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3457, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3483 13 [3, 3, 3, 3, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2767, 359, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3485 359 [5, 17, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3413, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3487 37 [11, 317] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3331, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3489 79 [3, 1163] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3373, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3491 59 [3491] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3407, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3493 43 [7, 499] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3457, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3495 19 [3, 5, 233] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3391, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3497 53 [13, 269] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3461, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3499 19 [3499] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3501 19 [3, 3, 389] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3499, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3503 2 [31, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3467, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3505 19 [5, 701] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3253, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3507 127 [3, 7, 167] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3499, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3509 5 [11, 11, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3389, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3511 61 [3511] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3391, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3513 61 [3, 1171] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 101, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3515 101 [5, 19, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3511, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3517 3 [3517] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3217, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3519 151 [3, 3, 17, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3521 2 [7, 503] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2657, 433, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3523 433 [13, 271] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2767, 379, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3525 379 [3, 5, 5, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 107, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3527 107 [3527] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3407, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3529 61 [3529] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3457, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3531 37 [3, 11, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3391, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3533 71 [3533] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2777, 379, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3535 379 [5, 7, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3511, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3537 13 [3, 3, 3, 131] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3533, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3539 3 [3539] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3467, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3541 37 [3541] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3469, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3543 37 [3, 1181] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3187, 179, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3545 179 [5, 709] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3533, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3547 7 [3547] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3549 43 [3, 7, 13, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3551 17 [53, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2399, 577, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3553 577 [11, 17, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3555 19 [3, 3, 5, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3557 47 [3557] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3533, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3559 13 [3559] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3343, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3561 109 [3, 1187] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3541, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3563 11 [7, 509] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2687, 439, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3565 439 [5, 23, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3361, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3567 103 [3, 29, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3547, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3569 11 [43, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3533, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3571 19 [3571] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3511, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3573 31 [3, 3, 397] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3217, 179, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3575 179 [5, 5, 11, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3359, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3577 109 [7, 7, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3457, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3579 61 [3, 1193] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3571, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3581 5 [3581] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3461, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3583 61 [3583] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3585 61 [3, 5, 239] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3469, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3587 59 [17, 211] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3589 3 [37, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3037, 277, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3591 277 [3, 3, 3, 7, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3499, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3593 47 [3593] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3533, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3595 31 [5, 719] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2731, 433, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3597 433 [3, 11, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3593, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3599 3 [59, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2399, 601, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3601 601 [13, 277] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3603 43 [3, 1201] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3547, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3605 29 [5, 7, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3413, 97, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3607 97 [3607] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3609 73 [3, 3, 401] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3611 47 [23, 157] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3613 3 [3613] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3457, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3615 79 [3, 5, 241] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3613, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3617 2 [3617] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3619 331 [7, 11, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3621 19 [3, 17, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3617, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3623 3 [3623] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3407, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3625 109 [5, 5, 5, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3627 157 [3, 3, 13, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3629 23 [19, 191] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3617, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3631 7 [3631] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3559, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3633 37 [3, 7, 173] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3433, 101, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3635 101 [5, 727] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3631, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3637 3 [3637] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3613, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3639 13 [3, 1213] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3631, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3641 5 [11, 331] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3617, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3643 13 [3643] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3645 19 [3, 3, 3, 3, 3, 3, 5] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3643, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3647 2 [7, 521] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3371, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3649 139 [41, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3613, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3651 19 [3, 1217] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3547, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3653 53 [13, 281] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2333, 661, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3655 661 [5, 17, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3631, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3657 13 [3, 23, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3637, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3659 11 [3659] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3359, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3661 151 [7, 523] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3529, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3663 67 [3, 3, 11, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3665 41 [5, 733] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3581, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3667 43 [19, 193] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3643, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3669 13 [3, 1223] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3637, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3671 17 [3671] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3539, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3673 67 [3673] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3675 79 [3, 5, 5, 7, 7] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3559, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3677 59 [3677] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3557, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3679 61 [13, 283] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3681 109 [3, 3, 409] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3541, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3683 71 [29, 127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3323, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3685 181 [5, 11, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3687 7 [3, 1229] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3391, 149, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3689 149 [7, 17, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3617, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3691 37 [3691] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3631, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3693 31 [3, 1231] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3695 11 [5, 739] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3691, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3697 3 [3697] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3313, 193, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3699 193 [3, 3, 3, 137] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3691, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3701 5 [3701] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3449, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3703 127 [7, 23, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3705 61 [3, 5, 13, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3701, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3707 3 [11, 337] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3671, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3709 19 [3709] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3637, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3711 37 [3, 1237] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3709, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3713 2 [47, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3677, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3715 19 [5, 743] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3559, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3717 79 [3, 3, 7, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3709, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3719 5 [3719] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3527, 97, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3721 97 [61, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3469, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3723 127 [3, 17, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3343, 191, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3725 191 [5, 5, 149] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3701, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3727 13 [3727] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3067, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3729 331 [3, 11, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 107, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3731 107 [7, 13, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3733 3 [3733] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3735 31 [3, 3, 5, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3643, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3737 47 [37, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3701, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3739 19 [3739] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3741 67 [3, 29, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3697, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3743 23 [19, 197] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3083, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3745 331 [5, 7, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3747 37 [3, 1249] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3749 71 [23, 163] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3617, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3751 67 [11, 11, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3739, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3753 7 [3, 3, 3, 139] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3637, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3755 59 [5, 751] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3671, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3757 43 [13, 17, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3759 43 [3, 7, 179] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3761 17 [3761] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3677, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3763 43 [53, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3765 79 [3, 5, 251] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3761, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3767 3 [3767] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3623, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3769 73 [3769] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3697, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3771 37 [3, 3, 419] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3773 23 [7, 7, 7, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2897, 439, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3775 439 [5, 5, 151] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3691, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3777 43 [3, 1259] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3769, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3779 5 [3779] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3767, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3781 7 [19, 199] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3697, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3783 43 [3, 13, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3785 89 [5, 757] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3701, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3787 43 [7, 541] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3789 31 [3, 3, 421] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3697, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3791 47 [17, 223] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3767, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3793 13 [3793] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3733, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3795 31 [3, 5, 11, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 107, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3797 107 [3797] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3581, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3799 109 [29, 131] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3801 37 [3, 7, 181] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3797, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3803 3 [3803] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3767, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3805 19 [5, 761] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3807 7 [3, 3, 3, 3, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3343, 233, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3809 233 [13, 293] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3797, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3811 7 [37, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3813 103 [3, 31, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3815 71 [5, 7, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3359, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3817 229 [11, 347] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3819 73 [3, 19, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3739, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3821 41 [3821] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3797, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3823 13 [3823] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3163, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3825 331 [3, 3, 5, 5, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3827 17 [43, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2687, 571, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3829 571 [7, 547] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3831 19 [3, 1277] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3833 53 [3833] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3677, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3835 79 [5, 13, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3823, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3837 7 [3, 1279] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3833, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3839 3 [11, 349] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3779, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3841 31 [23, 167] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3843 163 [3, 3, 7, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 131, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3845 131 [5, 769] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3821, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3847 13 [3847] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3823, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3849 13 [3, 1283] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3851 29 [3851] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3847, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3853 3 [3853] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3855 31 [3, 5, 257] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3559, 149, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3857 149 [7, 19, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3821, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3859 19 [17, 227] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3547, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3861 157 [3, 3, 3, 11, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3697, 83, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3863 83 [3863] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3203, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3865 331 [5, 773] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3853, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3867 7 [3, 1289] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3691, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3869 89 [53, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 457, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3871 457 [7, 7, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3847, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3873 13 [3, 1291] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3875 41 [5, 5, 5, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3851, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3877 13 [3877] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3433, 223, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3879 223 [3, 3, 431] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3881 2 [3881] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3221, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3883 331 [11, 353] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3885 151 [3, 5, 7, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3881, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3887 3 [13, 13, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3767, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3889 61 [3889] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3891 7 [3, 1297] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 83, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3893 83 [17, 229] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3617, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3895 139 [5, 19, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3823, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3897 37 [3, 3, 433] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 113, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3899 113 [7, 557] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3779, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3901 61 [47, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3903 13 [3, 1301] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3905 89 [5, 11, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3821, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3907 43 [3907] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3691, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3909 109 [3, 1303] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3907, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3911 2 [3911] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3659, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3913 127 [7, 13, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3697, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3915 109 [3, 3, 3, 5, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3823, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3917 47 [3917] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3797, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3919 61 [3919] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3907, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3921 7 [3, 1307] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3917, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3923 3 [3923] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3863, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3925 31 [5, 5, 157] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3927 67 [3, 7, 11, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3919, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3929 5 [3929] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3797, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3931 67 [3931] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3933 163 [3, 3, 19, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3935 29 [5, 787] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3623, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3937 157 [31, 127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3853, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3939 43 [3, 13, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3919, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3941 11 [7, 563] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3917, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3943 13 [3943] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3823, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3945 61 [3, 5, 263] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3853, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3947 47 [3947] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3943, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3949 3 [11, 359] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3733, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3951 109 [3, 3, 439] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3919, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3953 17 [59, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3533, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3955 211 [5, 7, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3943, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3957 7 [3, 1319] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3959 41 [37, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3923, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3961 19 [17, 233] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3889, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3963 37 [3, 1321] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 179, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3965 179 [5, 13, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3929, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3967 19 [3967] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3643, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3969 163 [3, 3, 3, 3, 7, 7] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3971 47 [11, 19, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3767, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3973 103 [29, 137] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3517, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3975 229 [3, 5, 5, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 197, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3977 197 [41, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3917, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3979 31 [23, 173] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3823, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3981 79 [3, 1327] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3769, 107, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3983 107 [7, 569] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3863, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3985 61 [5, 797] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3853, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3987 67 [3, 3, 443] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3931, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3989 29 [3989] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3833, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3991 79 [13, 307] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3931, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3993 31 [3, 11, 11, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3995 59 [5, 17, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3923, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3997 37 [7, 571] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 3999 103 [3, 31, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3943, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4001 29 [4001] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3989, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4003 7 [4003] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3847, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4005 79 [3, 3, 5, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4003, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4007 2 [4007] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3923, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4009 43 [19, 211] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4011 67 [3, 7, 191] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3931, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4013 41 [4013] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2777, 619, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4015 619 [5, 11, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3739, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4017 139 [3, 13, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4013, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4019 3 [4019] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3947, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4021 37 [4021] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3889, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4023 67 [3, 3, 3, 149] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3967, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4025 29 [5, 5, 7, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4001, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4027 13 [4027] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4003, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4029 13 [3, 17, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4021, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4031 5 [29, 139] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4027, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4033 3 [37, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4035 79 [3, 5, 269] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3943, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4037 47 [11, 367] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2957, 541, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4039 541 [7, 577] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4027, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4041 7 [3, 3, 449] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3697, 173, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4043 173 [13, 311] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4007, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4045 19 [5, 809] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3733, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4047 157 [3, 19, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4027, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4049 11 [4049] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3989, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4051 31 [4051] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3967, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4053 43 [3, 7, 193] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3877, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4055 89 [5, 811] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4057 3 [4057] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3853, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4059 103 [3, 3, 11, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4061 5 [31, 131] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3929, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4063 67 [17, 239] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4003, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4065 31 [3, 5, 271] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4021, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4067 23 [7, 7, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3911, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4069 79 [13, 313] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4071 139 [3, 23, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4073 11 [4073] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3677, 199, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4075 199 [5, 5, 163] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4003, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4077 37 [3, 3, 3, 151] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4073, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4079 3 [4079] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4007, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4081 37 [7, 11, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4057, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4083 13 [3, 1361] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 239, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4085 239 [5, 19, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4049, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4087 19 [61, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 241, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4089 241 [3, 29, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 149, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4091 149 [4091] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3779, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4093 157 [4093] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3673, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4095 211 [3, 3, 5, 7, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4097 2 [17, 241] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4073, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4099 13 [4099] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3967, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4101 67 [3, 1367] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3301, 401, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4103 401 [11, 373] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3947, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4105 79 [5, 821] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4107 7 [3, 37, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4109 29 [7, 587] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3413, 349, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4111 349 [4111] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4099, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4113 7 [3, 3, 457] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3853, 131, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4115 131 [5, 823] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4111, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4117 3 [23, 179] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4057, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4119 31 [3, 1373] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3919, 101, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4121 101 [13, 317] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3797, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4123 163 [7, 19, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3727, 199, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4125 199 [3, 5, 5, 5, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4127 17 [4127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4091, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4129 19 [4129] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4131 19 [3, 3, 3, 3, 3, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4099, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4133 17 [4133] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4073, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4135 31 [5, 827] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4137 43 [3, 7, 197] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4133, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4139 3 [4139] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4079, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4141 31 [41, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4129, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4143 7 [3, 1381] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4027, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4145 59 [5, 829] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2381, 883, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4147 883 [11, 13, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4111, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4149 19 [3, 3, 461] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4151 29 [7, 593] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4139, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4153 7 [4153] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3733, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4155 211 [3, 5, 277] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3691, 233, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4157 233 [4157] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4133, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4159 13 [4159] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 349, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4161 349 [3, 19, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4157, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4163 3 [23, 181] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3863, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4165 151 [5, 7, 7, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4021, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4167 73 [3, 3, 463] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4159, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4169 5 [11, 379] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4013, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4171 79 [43, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4173 61 [3, 13, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4153, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4175 11 [5, 5, 167] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4139, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4177 19 [4177] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4179 43 [3, 7, 199] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4159, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4181 11 [37, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3989, 97, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4183 97 [47, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3967, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4185 109 [3, 3, 3, 5, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3253, 467, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4187 467 [53, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3191, 499, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4189 499 [59, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4129, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4191 31 [3, 11, 127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4193 71 [7, 599] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4157, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4195 19 [5, 839] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4159, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4197 19 [3, 1399] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3697, 251, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4199 251 [13, 17, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4139, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4201 31 [4201] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4177, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4203 13 [3, 3, 467] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3907, 149, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4205 149 [5, 29, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4133, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4207 37 [7, 601] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3331, 439, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4209 439 [3, 23, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4201, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4211 5 [4211] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4079, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4213 67 [11, 383] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4153, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4215 31 [3, 5, 281] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4099, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4217 59 [4217] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4157, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4219 31 [4219] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3967, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4221 127 [3, 3, 7, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4219, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4223 2 [41, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3947, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4225 139 [5, 5, 13, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4153, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4227 37 [3, 1409] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4219, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4229 5 [4229] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4217, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4231 7 [4231] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3931, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4233 151 [3, 17, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4235 71 [5, 7, 11, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4091, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4237 73 [19, 223] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4201, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4239 19 [3, 3, 3, 157] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4231, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4241 5 [4241] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4157, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4243 43 [4243] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3943, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4245 151 [3, 5, 283] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4243, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4247 2 [31, 137] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4091, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4249 79 [7, 607] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4129, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4251 61 [3, 13, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4111, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4253 71 [4253] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3833, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4255 211 [5, 23, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4257 103 [3, 3, 11, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4253, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4259 3 [4259] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4139, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4261 61 [4261] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4129, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4263 67 [3, 7, 7, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3547, 359, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4265 359 [5, 853] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4241, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4267 13 [17, 251] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3907, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4269 181 [3, 1423] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4261, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4271 5 [4271] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4019, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4273 127 [4273] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4153, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4275 61 [3, 3, 5, 5, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 347, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4277 347 [7, 13, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3917, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4279 181 [11, 389] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4243, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4281 19 [3, 1427] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4177, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4283 53 [4283] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4127, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4285 79 [5, 857] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4273, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4287 7 [3, 1429] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4111, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4289 89 [4289] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4217, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4291 37 [7, 613] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4219, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4293 37 [3, 3, 3, 3, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4177, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4295 59 [5, 859] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4211, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4297 43 [4297] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4273, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4299 13 [3, 1433] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3943, 179, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4301 179 [11, 17, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4217, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4303 43 [13, 331] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3547, 379, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4305 379 [3, 5, 7, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3793, 257, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4307 257 [59, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3923, 193, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4309 193 [31, 139] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4311 7 [3, 3, 479] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4219, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4313 47 [19, 227] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4253, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4315 31 [5, 863] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4243, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4317 37 [3, 1439] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4319 11 [7, 617] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2939, 691, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4321 691 [29, 149] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3529, 397, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4323 397 [3, 11, 131] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4243, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4325 41 [5, 5, 173] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4289, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4327 19 [4327] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4329 139 [3, 3, 13, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3469, 431, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4331 431 [61, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4259, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4333 37 [7, 619] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4335 19 [3, 5, 17, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4231, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4337 53 [4337] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4253, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4339 43 [4339] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4327, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4341 7 [3, 1447] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4343 23 [43, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4283, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4345 31 [5, 11, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4347 127 [3, 3, 3, 7, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4339, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4349 5 [4349] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4229, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4351 61 [19, 229] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4231, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4353 61 [3, 1451] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4355 29 [5, 13, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4283, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4357 37 [4357] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4201, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4359 79 [3, 1453] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4361 2 [7, 7, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4289, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4363 37 [4363] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4243, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4365 61 [3, 3, 5, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4273, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4367 47 [11, 397] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3923, 223, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4369 223 [17, 257] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4371 7 [3, 31, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4339, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4373 17 [4373] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4217, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4375 79 [5, 5, 5, 5, 7] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4363, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4377 7 [3, 1459] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4261, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4379 59 [29, 151] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4019, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4381 181 [13, 337] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4261, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4383 61 [3, 3, 487] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4327, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4385 29 [5, 877] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3821, 283, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4387 283 [41, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3463, 463, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4389 463 [3, 7, 11, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4391 47 [4391] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4007, 193, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4393 193 [23, 191] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4273, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4395 61 [3, 5, 293] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4231, 83, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4397 83 [4397] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4001, 199, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4399 199 [53, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4099, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4401 151 [3, 3, 3, 163] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4403 53 [7, 17, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4283, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4405 61 [5, 881] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4153, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4407 127 [3, 13, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4363, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4409 23 [4409] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4049, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4411 181 [11, 401] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4339, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4413 37 [3, 1471] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4415 29 [5, 883] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4283, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4417 67 [7, 631] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4419 31 [3, 3, 491] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4363, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4421 29 [4421] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4409, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4423 7 [4423] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4027, 199, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4425 199 [3, 5, 5, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3709, 359, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4427 359 [19, 233] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4271, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4429 79 [43, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4431 37 [3, 7, 211] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4051, 191, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4433 191 [11, 13, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4397, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4435 19 [5, 887] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4231, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4437 103 [3, 3, 17, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4177, 131, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4439 131 [23, 193] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4139, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4441 151 [4441] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4129, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4443 157 [3, 1481] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4423, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4445 11 [5, 7, 127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4421, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4447 13 [4447] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4423, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4449 13 [3, 1483] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4441, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4451 5 [4451] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4447, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4453 3 [61, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4455 181 [3, 3, 3, 3, 5, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4231, 113, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4457 113 [4457] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4373, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4459 43 [7, 7, 7, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4447, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4461 7 [3, 1487] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4457, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4463 3 [4463] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3923, 271, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4465 271 [5, 19, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4153, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4467 157 [3, 1489] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4243, 113, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4469 113 [41, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4157, 157, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4471 157 [17, 263] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3919, 277, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4473 277 [3, 3, 7, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4475 59 [5, 5, 179] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4019, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4477 229 [11, 11, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4441, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4479 19 [3, 1493] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4339, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4481 71 [4481] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4349, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4483 67 [4483] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 439, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4485 439 [3, 5, 13, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4483, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4487 2 [7, 641] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4451, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4489 19 [67, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4491 67 [3, 3, 499] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4447, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4493 23 [4493] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3797, 349, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4495 349 [5, 29, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4339, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4497 79 [3, 1499] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4493, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4499 3 [11, 409] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4079, 211, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4501 211 [7, 643] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4503 73 [3, 19, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4327, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4505 89 [5, 17, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4493, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4507 7 [4507] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4447, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4509 31 [3, 3, 3, 167] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 107, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4511 107 [13, 347] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4507, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4513 3 [4513] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4515 79 [3, 5, 7, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4339, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4517 89 [4517] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4457, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4519 31 [4519] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4447, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4521 37 [3, 11, 137] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4517, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4523 3 [4523] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3527, 499, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4525 499 [5, 5, 181] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4513, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4527 7 [3, 3, 503] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4423, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4529 53 [7, 647] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3557, 487, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4531 487 [23, 197] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4519, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4533 7 [3, 1511] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4535 89 [5, 907] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4259, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4537 139 [13, 349] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 223, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4539 223 [3, 17, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4519, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4541 11 [19, 239] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4217, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4543 163 [7, 11, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4507, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4545 19 [3, 3, 5, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4513, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4547 17 [4547] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4523, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4549 13 [4549] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4551 127 [3, 37, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4219, 167, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4553 167 [29, 157] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4517, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4555 19 [5, 911] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4423, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4557 67 [3, 7, 7, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 101, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4559 101 [47, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4547, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4561 7 [4561] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4441, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4563 61 [3, 3, 3, 13, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4447, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4565 59 [5, 11, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4493, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4567 37 [4567] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4483, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4569 43 [3, 1523] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4549, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4571 11 [7, 653] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4547, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4573 13 [17, 269] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4575 109 [3, 5, 5, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4519, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4577 29 [23, 199] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4457, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4579 61 [19, 241] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4507, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4581 37 [3, 3, 509] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4561, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4583 11 [4583] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4283, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4585 151 [5, 7, 131] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4513, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4587 37 [3, 11, 139] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4363, 113, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4589 113 [13, 353] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4517, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4591 37 [4591] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4567, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4593 13 [3, 1531] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 149, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4595 149 [5, 919] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4591, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4597 3 [4597] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4441, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4599 79 [3, 3, 7, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4519, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4601 41 [43, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4517, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4603 43 [4603] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4567, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4605 19 [3, 5, 307] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4603, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4607 2 [17, 271] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4603, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4609 3 [11, 419] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4611 7 [3, 29, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4591, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4613 11 [7, 659] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4457, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4615 79 [5, 13, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4603, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4617 7 [3, 3, 3, 3, 3, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4273, 173, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4619 173 [31, 149] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4583, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4621 19 [4621] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4623 163 [3, 23, 67] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4603, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4625 11 [5, 5, 5, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4409, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4627 109 [7, 661] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4603, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4629 13 [3, 1543] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4621, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4631 5 [11, 421] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4079, 277, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4633 277 [41, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4635 19 [3, 3, 5, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4603, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4637 17 [4637] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4517, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4639 61 [4639] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨2803, 919, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4641 919 [3, 7, 13, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4637, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4643 3 [4643] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4523, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4645 61 [5, 929] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4561, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4647 43 [3, 1549] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4639, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4649 5 [4649] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4637, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4651 7 [4651] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4447, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4653 103 [3, 3, 11, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 149, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4655 149 [5, 7, 7, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4651, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4657 3 [4657] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4441, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4659 109 [3, 1553] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4651, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4661 5 [59, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4637, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4663 13 [4663] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4507, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4665 79 [3, 5, 311] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4621, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4667 23 [13, 359] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3671, 499, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4669 499 [7, 23, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4671 37 [3, 3, 3, 173] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4651, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4673 11 [4673] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4217, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4675 229 [5, 5, 11, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4663, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4677 7 [3, 1559] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4673, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4679 3 [4679] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4643, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4681 19 [31, 151] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4683 43 [3, 7, 223] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4507, 89, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4685 89 [5, 937] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4493, 97, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4687 97 [43, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4663, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4689 13 [3, 3, 521] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4657, 17, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4691 17 [4691] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4139, 277, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4693 277 [13, 19, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4657, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4695 19 [3, 5, 313] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4423, 137, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4697 137 [7, 11, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4157, 271, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4699 271 [37, 127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4639, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4701 31 [3, 1567] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4657, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4703 23 [4703] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4547, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4705 79 [5, 941] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4621, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4707 43 [3, 3, 523] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4591, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4709 59 [17, 277] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4637, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4711 37 [7, 673] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4651, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4713 31 [3, 1571] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4715 59 [5, 23, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4523, 97, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4717 97 [53, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4513, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4719 103 [3, 11, 11, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4663, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4721 29 [4721] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4517, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4723 103 [4723] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4567, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4725 79 [3, 3, 3, 5, 5, 7] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4621, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4727 53 [29, 163] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4729 3 [4729] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4273, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4731 229 [3, 19, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4651, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4733 41 [4733] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4673, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4735 31 [5, 947] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4663, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4737 37 [3, 1579] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4739 71 [7, 677] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4547, 97, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4741 97 [11, 431] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4129, 307, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4743 307 [3, 3, 17, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4243, 251, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4745 251 [5, 13, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4673, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4747 37 [47, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4749 13 [3, 1583] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4729, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4751 11 [4751] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4451, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4753 151 [7, 7, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4755 79 [3, 5, 317] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4591, 83, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4757 83 [67, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4733, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4759 13 [4759] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4507, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4761 127 [3, 3, 23, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4657, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4763 53 [11, 433] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4547, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4765 109 [5, 953] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4549, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4767 109 [3, 7, 227] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4759, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4769 5 [19, 251] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4649, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4771 61 [13, 367] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4639, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4773 67 [3, 37, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4657, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4775 59 [5, 5, 191] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4691, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4777 43 [17, 281] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4621, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4779 79 [3, 3, 3, 3, 59] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 29, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4781 29 [7, 683] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4637, 73, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4783 73 [4783] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4423, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4785 181 [3, 5, 11, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4621, 83, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4787 83 [4787] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4783, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4789 3 [4789] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4729, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4791 31 [3, 1597] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4789, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4793 2 [4793] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4493, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4795 151 [5, 7, 137] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4591, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4797 103 [3, 3, 13, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4793, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4799 3 [4799] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4583, 109, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4801 109 [4801] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4729, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4803 37 [3, 1601] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 41, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4805 41 [5, 31, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4481, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4807 163 [11, 19, 23] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4809 43 [3, 7, 229] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 257, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4811 257 [17, 283] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4799, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4813 7 [4813] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4657, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4815 79 [3, 3, 5, 107] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4813, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4817 2 [4817] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4793, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4819 13 [61, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4759, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4821 31 [3, 1607] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 113, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4823 113 [7, 13, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4547, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4825 139 [5, 5, 193] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4801, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4827 13 [3, 1609] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4829 53 [11, 439] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4673, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4831 79 [4831] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4447, 193, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4833 193 [3, 3, 3, 179] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4813, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4835 11 [5, 967] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4751, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4837 43 [7, 691] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4813, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4839 13 [3, 1613] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4841 59 [47, 103] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4481, 181, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4843 181 [29, 167] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3583, 631, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4845 631 [3, 5, 17, 19] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3529, 659, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4847 659 [37, 131] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4643, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4849 103 [13, 373] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4093, 379, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4851 379 [3, 3, 7, 7, 11] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4759, 47, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4853 47 [23, 211] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4817, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4855 19 [5, 971] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4783, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4857 37 [3, 1619] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4513, 173, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4859 173 [43, 113] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4799, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4861 31 [4861] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4801, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4863 31 [3, 1621] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4865 71 [5, 7, 139] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4733, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4867 67 [31, 157] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4831, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4869 19 [3, 3, 541] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4861, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4871 5 [4871] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4799, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4873 37 [11, 443] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 139, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4875 139 [3, 5, 5, 5, 13] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4831, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4877 23 [4877] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4793, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4879 43 [7, 17, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4759, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4881 61 [3, 1627] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4861, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4883 11 [19, 257] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4127, 379, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4885 379 [5, 977] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4861, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4887 13 [3, 3, 3, 181] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4783, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4889 53 [4889] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4817, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4891 37 [67, 73] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4231, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4893 331 [3, 7, 233] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4357, 269, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4895 269 [5, 11, 89] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4643, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4897 127 [59, 83] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4597, 151, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4899 151 [3, 23, 71] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3607, 647, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4901 647 [13, 13, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4889, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4903 7 [4903] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4783, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4905 61 [3, 3, 5, 109] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4441, 233, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4907 233 [7, 701] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4903, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4909 3 [4909] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4657, 127, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4911 127 [3, 1637] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4909, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4913 2 [17, 17, 17] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4877, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4915 19 [5, 983] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4783, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4917 67 [3, 11, 149] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4909, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4919 5 [4919] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3779, 571, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4921 571 [7, 19, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4789, 67, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4923 67 [3, 3, 547] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4723, 101, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4925 101 [5, 5, 197] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4721, 103, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4927 103 [13, 379] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4603, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4929 163 [3, 31, 53] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4813, 59, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4931 59 [4931] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4871, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4933 31 [4933] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4273, 331, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4935 331 [3, 5, 7, 47] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4933, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4937 2 [4937] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4481, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4939 229 [11, 449] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4903, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4941 19 [3, 3, 3, 3, 61] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4937, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4943 3 [4943] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨3863, 541, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4945 541 [5, 23, 43] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4861, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4947 43 [3, 17, 97] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4903, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4949 23 [7, 7, 101] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4889, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4951 31 [4951] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4831, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4953 61 [3, 13, 127] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4813, 71, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4955 71 [5, 991] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4951, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4957 3 [4957] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4561, 199, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4959 199 [3, 3, 19, 29] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4951, 5, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4961 5 [11, 11, 41] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4877, 43, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4963 43 [7, 709] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4903, 31, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4965 31 [3, 5, 331] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4861, 53, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4967 53 [4967] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4943, 13, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4969 13 [4969] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4933, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4971 19 [3, 1657] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4951, 11, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4973 11 [4973] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4817, 79, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4975 79 [5, 5, 199] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4651, 163, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4977 163 [3, 3, 7, 79] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4973, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4979 3 [13, 383] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4523, 229, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4981 229 [17, 293] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4909, 37, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4983 37 [3, 11, 151] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4783, 101, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4985 101 [5, 997] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4973, 7, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4987 7 [4987] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4951, 19, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4989 19 [3, 1663] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4987, 2, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4991 2 [7, 23, 31] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4987, 3, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4993 3 [4993] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4297, 349, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4995 349 [3, 3, 3, 5, 37] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4951, 23, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4997 23 [19, 263] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
  · exact ⟨4877, 61, by norm_num, by norm_num, by norm_num,
      OMA.R_OeisA191004_conjecture_2_R1_H2_R1.jac 4999 61 [4999] (by norm_num) (by norm_num) (by norm_num)⟩
  · exfalso; revert h1; decide
