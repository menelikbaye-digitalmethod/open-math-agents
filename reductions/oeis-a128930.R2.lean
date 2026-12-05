import OMAStatements.S_oeis_a128930

namespace OMA.R_oeis_a128930_R2

open OMA.S_oeis_a128930

private lemma nthP_0 : Nat.nth Nat.Prime 0 = 2 := by simp
private lemma nthP_1 : Nat.nth Nat.Prime 1 = 3 := by simp
private lemma nthP_2 : Nat.nth Nat.Prime 2 = 5 := by simp
private lemma nthP_3 : Nat.nth Nat.Prime 3 = 7 := by simp
private lemma nthP_4 : Nat.nth Nat.Prime 4 = 11 := by simp
set_option maxRecDepth 10000 in
private lemma nthP_5 : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_6 : Nat.nth Nat.Prime 6 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_7 : Nat.nth Nat.Prime 7 = 19 := by
  have h : Nat.count Nat.Prime 19 = 7 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_8 : Nat.nth Nat.Prime 8 = 23 := by
  have h : Nat.count Nat.Prime 23 = 8 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_9 : Nat.nth Nat.Prime 9 = 29 := by
  have h : Nat.count Nat.Prime 29 = 9 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_10 : Nat.nth Nat.Prime 10 = 31 := by
  have h : Nat.count Nat.Prime 31 = 10 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_11 : Nat.nth Nat.Prime 11 = 37 := by
  have h : Nat.count Nat.Prime 37 = 11 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_12 : Nat.nth Nat.Prime 12 = 41 := by
  have h : Nat.count Nat.Prime 41 = 12 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_13 : Nat.nth Nat.Prime 13 = 43 := by
  have h : Nat.count Nat.Prime 43 = 13 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_14 : Nat.nth Nat.Prime 14 = 47 := by
  have h : Nat.count Nat.Prime 47 = 14 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_15 : Nat.nth Nat.Prime 15 = 53 := by
  have h : Nat.count Nat.Prime 53 = 15 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_16 : Nat.nth Nat.Prime 16 = 59 := by
  have h : Nat.count Nat.Prime 59 = 16 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_17 : Nat.nth Nat.Prime 17 = 61 := by
  have h : Nat.count Nat.Prime 61 = 17 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_18 : Nat.nth Nat.Prime 18 = 67 := by
  have h : Nat.count Nat.Prime 67 = 18 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_19 : Nat.nth Nat.Prime 19 = 71 := by
  have h : Nat.count Nat.Prime 71 = 19 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_20 : Nat.nth Nat.Prime 20 = 73 := by
  have h : Nat.count Nat.Prime 73 = 20 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_21 : Nat.nth Nat.Prime 21 = 79 := by
  have h : Nat.count Nat.Prime 79 = 21 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_22 : Nat.nth Nat.Prime 22 = 83 := by
  have h : Nat.count Nat.Prime 83 = 22 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_23 : Nat.nth Nat.Prime 23 = 89 := by
  have h : Nat.count Nat.Prime 89 = 23 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_24 : Nat.nth Nat.Prime 24 = 97 := by
  have h : Nat.count Nat.Prime 97 = 24 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_25 : Nat.nth Nat.Prime 25 = 101 := by
  have h : Nat.count Nat.Prime 101 = 25 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_26 : Nat.nth Nat.Prime 26 = 103 := by
  have h : Nat.count Nat.Prime 103 = 26 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_27 : Nat.nth Nat.Prime 27 = 107 := by
  have h : Nat.count Nat.Prime 107 = 27 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_28 : Nat.nth Nat.Prime 28 = 109 := by
  have h : Nat.count Nat.Prime 109 = 28 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_29 : Nat.nth Nat.Prime 29 = 113 := by
  have h : Nat.count Nat.Prime 113 = 29 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_30 : Nat.nth Nat.Prime 30 = 127 := by
  have h : Nat.count Nat.Prime 127 = 30 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_31 : Nat.nth Nat.Prime 31 = 131 := by
  have h : Nat.count Nat.Prime 131 = 31 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_32 : Nat.nth Nat.Prime 32 = 137 := by
  have h : Nat.count Nat.Prime 137 = 32 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_33 : Nat.nth Nat.Prime 33 = 139 := by
  have h : Nat.count Nat.Prime 139 = 33 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_34 : Nat.nth Nat.Prime 34 = 149 := by
  have h : Nat.count Nat.Prime 149 = 34 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_35 : Nat.nth Nat.Prime 35 = 151 := by
  have h : Nat.count Nat.Prime 151 = 35 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_36 : Nat.nth Nat.Prime 36 = 157 := by
  have h : Nat.count Nat.Prime 157 = 36 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_37 : Nat.nth Nat.Prime 37 = 163 := by
  have h : Nat.count Nat.Prime 163 = 37 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_38 : Nat.nth Nat.Prime 38 = 167 := by
  have h : Nat.count Nat.Prime 167 = 38 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_39 : Nat.nth Nat.Prime 39 = 173 := by
  have h : Nat.count Nat.Prime 173 = 39 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_40 : Nat.nth Nat.Prime 40 = 179 := by
  have h : Nat.count Nat.Prime 179 = 40 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_41 : Nat.nth Nat.Prime 41 = 181 := by
  have h : Nat.count Nat.Prime 181 = 41 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_42 : Nat.nth Nat.Prime 42 = 191 := by
  have h : Nat.count Nat.Prime 191 = 42 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_43 : Nat.nth Nat.Prime 43 = 193 := by
  have h : Nat.count Nat.Prime 193 = 43 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_44 : Nat.nth Nat.Prime 44 = 197 := by
  have h : Nat.count Nat.Prime 197 = 44 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_45 : Nat.nth Nat.Prime 45 = 199 := by
  have h : Nat.count Nat.Prime 199 = 45 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_46 : Nat.nth Nat.Prime 46 = 211 := by
  have h : Nat.count Nat.Prime 211 = 46 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_47 : Nat.nth Nat.Prime 47 = 223 := by
  have h : Nat.count Nat.Prime 223 = 47 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_48 : Nat.nth Nat.Prime 48 = 227 := by
  have h : Nat.count Nat.Prime 227 = 48 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_49 : Nat.nth Nat.Prime 49 = 229 := by
  have h : Nat.count Nat.Prime 229 = 49 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_50 : Nat.nth Nat.Prime 50 = 233 := by
  have h : Nat.count Nat.Prime 233 = 50 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_51 : Nat.nth Nat.Prime 51 = 239 := by
  have h : Nat.count Nat.Prime 239 = 51 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_52 : Nat.nth Nat.Prime 52 = 241 := by
  have h : Nat.count Nat.Prime 241 = 52 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_53 : Nat.nth Nat.Prime 53 = 251 := by
  have h : Nat.count Nat.Prime 251 = 53 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_54 : Nat.nth Nat.Prime 54 = 257 := by
  have h : Nat.count Nat.Prime 257 = 54 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_55 : Nat.nth Nat.Prime 55 = 263 := by
  have h : Nat.count Nat.Prime 263 = 55 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_56 : Nat.nth Nat.Prime 56 = 269 := by
  have h : Nat.count Nat.Prime 269 = 56 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_57 : Nat.nth Nat.Prime 57 = 271 := by
  have h : Nat.count Nat.Prime 271 = 57 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_58 : Nat.nth Nat.Prime 58 = 277 := by
  have h : Nat.count Nat.Prime 277 = 58 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_59 : Nat.nth Nat.Prime 59 = 281 := by
  have h : Nat.count Nat.Prime 281 = 59 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_60 : Nat.nth Nat.Prime 60 = 283 := by
  have h : Nat.count Nat.Prime 283 = 60 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_61 : Nat.nth Nat.Prime 61 = 293 := by
  have h : Nat.count Nat.Prime 293 = 61 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_62 : Nat.nth Nat.Prime 62 = 307 := by
  have h : Nat.count Nat.Prime 307 = 62 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_63 : Nat.nth Nat.Prime 63 = 311 := by
  have h : Nat.count Nat.Prime 311 = 63 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_64 : Nat.nth Nat.Prime 64 = 313 := by
  have h : Nat.count Nat.Prime 313 = 64 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_65 : Nat.nth Nat.Prime 65 = 317 := by
  have h : Nat.count Nat.Prime 317 = 65 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_66 : Nat.nth Nat.Prime 66 = 331 := by
  have h : Nat.count Nat.Prime 331 = 66 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_67 : Nat.nth Nat.Prime 67 = 337 := by
  have h : Nat.count Nat.Prime 337 = 67 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_68 : Nat.nth Nat.Prime 68 = 347 := by
  have h : Nat.count Nat.Prime 347 = 68 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_69 : Nat.nth Nat.Prime 69 = 349 := by
  have h : Nat.count Nat.Prime 349 = 69 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_70 : Nat.nth Nat.Prime 70 = 353 := by
  have h : Nat.count Nat.Prime 353 = 70 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_71 : Nat.nth Nat.Prime 71 = 359 := by
  have h : Nat.count Nat.Prime 359 = 71 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_72 : Nat.nth Nat.Prime 72 = 367 := by
  have h : Nat.count Nat.Prime 367 = 72 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_73 : Nat.nth Nat.Prime 73 = 373 := by
  have h : Nat.count Nat.Prime 373 = 73 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_74 : Nat.nth Nat.Prime 74 = 379 := by
  have h : Nat.count Nat.Prime 379 = 74 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_75 : Nat.nth Nat.Prime 75 = 383 := by
  have h : Nat.count Nat.Prime 383 = 75 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_76 : Nat.nth Nat.Prime 76 = 389 := by
  have h : Nat.count Nat.Prime 389 = 76 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_77 : Nat.nth Nat.Prime 77 = 397 := by
  have h : Nat.count Nat.Prime 397 = 77 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_78 : Nat.nth Nat.Prime 78 = 401 := by
  have h : Nat.count Nat.Prime 401 = 78 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_79 : Nat.nth Nat.Prime 79 = 409 := by
  have h : Nat.count Nat.Prime 409 = 79 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_80 : Nat.nth Nat.Prime 80 = 419 := by
  have h : Nat.count Nat.Prime 419 = 80 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_81 : Nat.nth Nat.Prime 81 = 421 := by
  have h : Nat.count Nat.Prime 421 = 81 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_82 : Nat.nth Nat.Prime 82 = 431 := by
  have h : Nat.count Nat.Prime 431 = 82 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_83 : Nat.nth Nat.Prime 83 = 433 := by
  have h : Nat.count Nat.Prime 433 = 83 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_84 : Nat.nth Nat.Prime 84 = 439 := by
  have h : Nat.count Nat.Prime 439 = 84 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_85 : Nat.nth Nat.Prime 85 = 443 := by
  have h : Nat.count Nat.Prime 443 = 85 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_86 : Nat.nth Nat.Prime 86 = 449 := by
  have h : Nat.count Nat.Prime 449 = 86 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_87 : Nat.nth Nat.Prime 87 = 457 := by
  have h : Nat.count Nat.Prime 457 = 87 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_88 : Nat.nth Nat.Prime 88 = 461 := by
  have h : Nat.count Nat.Prime 461 = 88 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_89 : Nat.nth Nat.Prime 89 = 463 := by
  have h : Nat.count Nat.Prime 463 = 89 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_90 : Nat.nth Nat.Prime 90 = 467 := by
  have h : Nat.count Nat.Prime 467 = 90 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_91 : Nat.nth Nat.Prime 91 = 479 := by
  have h : Nat.count Nat.Prime 479 = 91 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_92 : Nat.nth Nat.Prime 92 = 487 := by
  have h : Nat.count Nat.Prime 487 = 92 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_93 : Nat.nth Nat.Prime 93 = 491 := by
  have h : Nat.count Nat.Prime 491 = 93 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_94 : Nat.nth Nat.Prime 94 = 499 := by
  have h : Nat.count Nat.Prime 499 = 94 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_95 : Nat.nth Nat.Prime 95 = 503 := by
  have h : Nat.count Nat.Prime 503 = 95 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_96 : Nat.nth Nat.Prime 96 = 509 := by
  have h : Nat.count Nat.Prime 509 = 96 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_97 : Nat.nth Nat.Prime 97 = 521 := by
  have h : Nat.count Nat.Prime 521 = 97 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_98 : Nat.nth Nat.Prime 98 = 523 := by
  have h : Nat.count Nat.Prime 523 = 98 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_99 : Nat.nth Nat.Prime 99 = 541 := by
  have h : Nat.count Nat.Prime 541 = 99 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)
set_option maxRecDepth 10000 in
private lemma nthP_100 : Nat.nth Nat.Prime 100 = 547 := by
  have h : Nat.count Nat.Prime 547 = 100 := by decide
  rw [← h]; exact Nat.nth_count (by norm_num)

set_option maxRecDepth 10000 in
private lemma a_eq_1 : a 1 = 0 := by
  unfold a prime
  rw [show 1 - 1 = 0 by norm_num, nthP_0]
  rw [show Nat.primeCounting 1 = 0 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_2 : a 2 = 3 := by
  unfold a prime
  rw [show 2 - 1 = 1 by norm_num, nthP_1]
  rw [show Nat.primeCounting 2 = 1 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_3 : a 3 = 10 := by
  unfold a prime
  rw [show 3 - 1 = 2 by norm_num, nthP_2]
  rw [show Nat.primeCounting 3 = 2 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_4 : a 4 = 14 := by
  unfold a prime
  rw [show 4 - 1 = 3 by norm_num, nthP_3]
  rw [show Nat.primeCounting 4 = 2 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_5 : a 5 = 33 := by
  unfold a prime
  rw [show 5 - 1 = 4 by norm_num, nthP_4]
  rw [show Nat.primeCounting 5 = 3 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_6 : a 6 = 39 := by
  unfold a prime
  rw [show 6 - 1 = 5 by norm_num, nthP_5]
  rw [show Nat.primeCounting 6 = 3 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_7 : a 7 = 68 := by
  unfold a prime
  rw [show 7 - 1 = 6 by norm_num, nthP_6]
  rw [show Nat.primeCounting 7 = 4 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_8 : a 8 = 76 := by
  unfold a prime
  rw [show 8 - 1 = 7 by norm_num, nthP_7]
  rw [show Nat.primeCounting 8 = 4 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_9 : a 9 = 92 := by
  unfold a prime
  rw [show 9 - 1 = 8 by norm_num, nthP_8]
  rw [show Nat.primeCounting 9 = 4 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_10 : a 10 = 116 := by
  unfold a prime
  rw [show 10 - 1 = 9 by norm_num, nthP_9]
  rw [show Nat.primeCounting 10 = 4 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_11 : a 11 = 155 := by
  unfold a prime
  rw [show 11 - 1 = 10 by norm_num, nthP_10]
  rw [show Nat.primeCounting 11 = 5 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_12 : a 12 = 185 := by
  unfold a prime
  rw [show 12 - 1 = 11 by norm_num, nthP_11]
  rw [show Nat.primeCounting 12 = 5 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_13 : a 13 = 246 := by
  unfold a prime
  rw [show 13 - 1 = 12 by norm_num, nthP_12]
  rw [show Nat.primeCounting 13 = 6 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_14 : a 14 = 258 := by
  unfold a prime
  rw [show 14 - 1 = 13 by norm_num, nthP_13]
  rw [show Nat.primeCounting 14 = 6 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_15 : a 15 = 282 := by
  unfold a prime
  rw [show 15 - 1 = 14 by norm_num, nthP_14]
  rw [show Nat.primeCounting 15 = 6 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_16 : a 16 = 318 := by
  unfold a prime
  rw [show 16 - 1 = 15 by norm_num, nthP_15]
  rw [show Nat.primeCounting 16 = 6 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_17 : a 17 = 413 := by
  unfold a prime
  rw [show 17 - 1 = 16 by norm_num, nthP_16]
  rw [show Nat.primeCounting 17 = 7 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_18 : a 18 = 427 := by
  unfold a prime
  rw [show 18 - 1 = 17 by norm_num, nthP_17]
  rw [show Nat.primeCounting 18 = 7 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_19 : a 19 = 536 := by
  unfold a prime
  rw [show 19 - 1 = 18 by norm_num, nthP_18]
  rw [show Nat.primeCounting 19 = 8 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_20 : a 20 = 568 := by
  unfold a prime
  rw [show 20 - 1 = 19 by norm_num, nthP_19]
  rw [show Nat.primeCounting 20 = 8 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_21 : a 21 = 584 := by
  unfold a prime
  rw [show 21 - 1 = 20 by norm_num, nthP_20]
  rw [show Nat.primeCounting 21 = 8 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_22 : a 22 = 632 := by
  unfold a prime
  rw [show 22 - 1 = 21 by norm_num, nthP_21]
  rw [show Nat.primeCounting 22 = 8 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_23 : a 23 = 747 := by
  unfold a prime
  rw [show 23 - 1 = 22 by norm_num, nthP_22]
  rw [show Nat.primeCounting 23 = 9 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_24 : a 24 = 801 := by
  unfold a prime
  rw [show 24 - 1 = 23 by norm_num, nthP_23]
  rw [show Nat.primeCounting 24 = 9 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_25 : a 25 = 873 := by
  unfold a prime
  rw [show 25 - 1 = 24 by norm_num, nthP_24]
  rw [show Nat.primeCounting 25 = 9 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_26 : a 26 = 909 := by
  unfold a prime
  rw [show 26 - 1 = 25 by norm_num, nthP_25]
  rw [show Nat.primeCounting 26 = 9 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_27 : a 27 = 927 := by
  unfold a prime
  rw [show 27 - 1 = 26 by norm_num, nthP_26]
  rw [show Nat.primeCounting 27 = 9 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_28 : a 28 = 963 := by
  unfold a prime
  rw [show 28 - 1 = 27 by norm_num, nthP_27]
  rw [show Nat.primeCounting 28 = 9 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_29 : a 29 = 1090 := by
  unfold a prime
  rw [show 29 - 1 = 28 by norm_num, nthP_28]
  rw [show Nat.primeCounting 29 = 10 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_30 : a 30 = 1130 := by
  unfold a prime
  rw [show 30 - 1 = 29 by norm_num, nthP_29]
  rw [show Nat.primeCounting 30 = 10 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_31 : a 31 = 1397 := by
  unfold a prime
  rw [show 31 - 1 = 30 by norm_num, nthP_30]
  rw [show Nat.primeCounting 31 = 11 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_32 : a 32 = 1441 := by
  unfold a prime
  rw [show 32 - 1 = 31 by norm_num, nthP_31]
  rw [show Nat.primeCounting 32 = 11 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_33 : a 33 = 1507 := by
  unfold a prime
  rw [show 33 - 1 = 32 by norm_num, nthP_32]
  rw [show Nat.primeCounting 33 = 11 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_34 : a 34 = 1529 := by
  unfold a prime
  rw [show 34 - 1 = 33 by norm_num, nthP_33]
  rw [show Nat.primeCounting 34 = 11 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_35 : a 35 = 1639 := by
  unfold a prime
  rw [show 35 - 1 = 34 by norm_num, nthP_34]
  rw [show Nat.primeCounting 35 = 11 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_36 : a 36 = 1661 := by
  unfold a prime
  rw [show 36 - 1 = 35 by norm_num, nthP_35]
  rw [show Nat.primeCounting 36 = 11 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_37 : a 37 = 1884 := by
  unfold a prime
  rw [show 37 - 1 = 36 by norm_num, nthP_36]
  rw [show Nat.primeCounting 37 = 12 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_38 : a 38 = 1956 := by
  unfold a prime
  rw [show 38 - 1 = 37 by norm_num, nthP_37]
  rw [show Nat.primeCounting 38 = 12 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_39 : a 39 = 2004 := by
  unfold a prime
  rw [show 39 - 1 = 38 by norm_num, nthP_38]
  rw [show Nat.primeCounting 39 = 12 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_40 : a 40 = 2076 := by
  unfold a prime
  rw [show 40 - 1 = 39 by norm_num, nthP_39]
  rw [show Nat.primeCounting 40 = 12 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_41 : a 41 = 2327 := by
  unfold a prime
  rw [show 41 - 1 = 40 by norm_num, nthP_40]
  rw [show Nat.primeCounting 41 = 13 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_42 : a 42 = 2353 := by
  unfold a prime
  rw [show 42 - 1 = 41 by norm_num, nthP_41]
  rw [show Nat.primeCounting 42 = 13 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_43 : a 43 = 2674 := by
  unfold a prime
  rw [show 43 - 1 = 42 by norm_num, nthP_42]
  rw [show Nat.primeCounting 43 = 14 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_44 : a 44 = 2702 := by
  unfold a prime
  rw [show 44 - 1 = 43 by norm_num, nthP_43]
  rw [show Nat.primeCounting 44 = 14 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_45 : a 45 = 2758 := by
  unfold a prime
  rw [show 45 - 1 = 44 by norm_num, nthP_44]
  rw [show Nat.primeCounting 45 = 14 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_46 : a 46 = 2786 := by
  unfold a prime
  rw [show 46 - 1 = 45 by norm_num, nthP_45]
  rw [show Nat.primeCounting 46 = 14 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_47 : a 47 = 3165 := by
  unfold a prime
  rw [show 47 - 1 = 46 by norm_num, nthP_46]
  rw [show Nat.primeCounting 47 = 15 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_48 : a 48 = 3345 := by
  unfold a prime
  rw [show 48 - 1 = 47 by norm_num, nthP_47]
  rw [show Nat.primeCounting 48 = 15 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_49 : a 49 = 3405 := by
  unfold a prime
  rw [show 49 - 1 = 48 by norm_num, nthP_48]
  rw [show Nat.primeCounting 49 = 15 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_50 : a 50 = 3435 := by
  unfold a prime
  rw [show 50 - 1 = 49 by norm_num, nthP_49]
  rw [show Nat.primeCounting 50 = 15 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_51 : a 51 = 3495 := by
  unfold a prime
  rw [show 51 - 1 = 50 by norm_num, nthP_50]
  rw [show Nat.primeCounting 51 = 15 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_52 : a 52 = 3585 := by
  unfold a prime
  rw [show 52 - 1 = 51 by norm_num, nthP_51]
  rw [show Nat.primeCounting 52 = 15 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_53 : a 53 = 3856 := by
  unfold a prime
  rw [show 53 - 1 = 52 by norm_num, nthP_52]
  rw [show Nat.primeCounting 53 = 16 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_54 : a 54 = 4016 := by
  unfold a prime
  rw [show 54 - 1 = 53 by norm_num, nthP_53]
  rw [show Nat.primeCounting 54 = 16 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_55 : a 55 = 4112 := by
  unfold a prime
  rw [show 55 - 1 = 54 by norm_num, nthP_54]
  rw [show Nat.primeCounting 55 = 16 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_56 : a 56 = 4208 := by
  unfold a prime
  rw [show 56 - 1 = 55 by norm_num, nthP_55]
  rw [show Nat.primeCounting 56 = 16 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_57 : a 57 = 4304 := by
  unfold a prime
  rw [show 57 - 1 = 56 by norm_num, nthP_56]
  rw [show Nat.primeCounting 57 = 16 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_58 : a 58 = 4336 := by
  unfold a prime
  rw [show 58 - 1 = 57 by norm_num, nthP_57]
  rw [show Nat.primeCounting 58 = 16 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_59 : a 59 = 4709 := by
  unfold a prime
  rw [show 59 - 1 = 58 by norm_num, nthP_58]
  rw [show Nat.primeCounting 59 = 17 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_60 : a 60 = 4777 := by
  unfold a prime
  rw [show 60 - 1 = 59 by norm_num, nthP_59]
  rw [show Nat.primeCounting 60 = 17 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_61 : a 61 = 5094 := by
  unfold a prime
  rw [show 61 - 1 = 60 by norm_num, nthP_60]
  rw [show Nat.primeCounting 61 = 18 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_62 : a 62 = 5274 := by
  unfold a prime
  rw [show 62 - 1 = 61 by norm_num, nthP_61]
  rw [show Nat.primeCounting 62 = 18 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_63 : a 63 = 5526 := by
  unfold a prime
  rw [show 63 - 1 = 62 by norm_num, nthP_62]
  rw [show Nat.primeCounting 63 = 18 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_64 : a 64 = 5598 := by
  unfold a prime
  rw [show 64 - 1 = 63 by norm_num, nthP_63]
  rw [show Nat.primeCounting 64 = 18 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_65 : a 65 = 5634 := by
  unfold a prime
  rw [show 65 - 1 = 64 by norm_num, nthP_64]
  rw [show Nat.primeCounting 65 = 18 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_66 : a 66 = 5706 := by
  unfold a prime
  rw [show 66 - 1 = 65 by norm_num, nthP_65]
  rw [show Nat.primeCounting 66 = 18 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_67 : a 67 = 6289 := by
  unfold a prime
  rw [show 67 - 1 = 66 by norm_num, nthP_66]
  rw [show Nat.primeCounting 67 = 19 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_68 : a 68 = 6403 := by
  unfold a prime
  rw [show 68 - 1 = 67 by norm_num, nthP_67]
  rw [show Nat.primeCounting 68 = 19 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_69 : a 69 = 6593 := by
  unfold a prime
  rw [show 69 - 1 = 68 by norm_num, nthP_68]
  rw [show Nat.primeCounting 69 = 19 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_70 : a 70 = 6631 := by
  unfold a prime
  rw [show 70 - 1 = 69 by norm_num, nthP_69]
  rw [show Nat.primeCounting 70 = 19 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_71 : a 71 = 7060 := by
  unfold a prime
  rw [show 71 - 1 = 70 by norm_num, nthP_70]
  rw [show Nat.primeCounting 71 = 20 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_72 : a 72 = 7180 := by
  unfold a prime
  rw [show 72 - 1 = 71 by norm_num, nthP_71]
  rw [show Nat.primeCounting 72 = 20 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_73 : a 73 = 7707 := by
  unfold a prime
  rw [show 73 - 1 = 72 by norm_num, nthP_72]
  rw [show Nat.primeCounting 73 = 21 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_74 : a 74 = 7833 := by
  unfold a prime
  rw [show 74 - 1 = 73 by norm_num, nthP_73]
  rw [show Nat.primeCounting 74 = 21 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_75 : a 75 = 7959 := by
  unfold a prime
  rw [show 75 - 1 = 74 by norm_num, nthP_74]
  rw [show Nat.primeCounting 75 = 21 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_76 : a 76 = 8043 := by
  unfold a prime
  rw [show 76 - 1 = 75 by norm_num, nthP_75]
  rw [show Nat.primeCounting 76 = 21 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_77 : a 77 = 8169 := by
  unfold a prime
  rw [show 77 - 1 = 76 by norm_num, nthP_76]
  rw [show Nat.primeCounting 77 = 21 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_78 : a 78 = 8337 := by
  unfold a prime
  rw [show 78 - 1 = 77 by norm_num, nthP_77]
  rw [show Nat.primeCounting 78 = 21 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_79 : a 79 = 8822 := by
  unfold a prime
  rw [show 79 - 1 = 78 by norm_num, nthP_78]
  rw [show Nat.primeCounting 79 = 22 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_80 : a 80 = 8998 := by
  unfold a prime
  rw [show 80 - 1 = 79 by norm_num, nthP_79]
  rw [show Nat.primeCounting 80 = 22 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_81 : a 81 = 9218 := by
  unfold a prime
  rw [show 81 - 1 = 80 by norm_num, nthP_80]
  rw [show Nat.primeCounting 81 = 22 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_82 : a 82 = 9262 := by
  unfold a prime
  rw [show 82 - 1 = 81 by norm_num, nthP_81]
  rw [show Nat.primeCounting 82 = 22 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_83 : a 83 = 9913 := by
  unfold a prime
  rw [show 83 - 1 = 82 by norm_num, nthP_82]
  rw [show Nat.primeCounting 83 = 23 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_84 : a 84 = 9959 := by
  unfold a prime
  rw [show 84 - 1 = 83 by norm_num, nthP_83]
  rw [show Nat.primeCounting 84 = 23 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_85 : a 85 = 10097 := by
  unfold a prime
  rw [show 85 - 1 = 84 by norm_num, nthP_84]
  rw [show Nat.primeCounting 85 = 23 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_86 : a 86 = 10189 := by
  unfold a prime
  rw [show 86 - 1 = 85 by norm_num, nthP_85]
  rw [show Nat.primeCounting 86 = 23 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_87 : a 87 = 10327 := by
  unfold a prime
  rw [show 87 - 1 = 86 by norm_num, nthP_86]
  rw [show Nat.primeCounting 87 = 23 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_88 : a 88 = 10511 := by
  unfold a prime
  rw [show 88 - 1 = 87 by norm_num, nthP_87]
  rw [show Nat.primeCounting 88 = 23 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_89 : a 89 = 11064 := by
  unfold a prime
  rw [show 89 - 1 = 88 by norm_num, nthP_88]
  rw [show Nat.primeCounting 89 = 24 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_90 : a 90 = 11112 := by
  unfold a prime
  rw [show 90 - 1 = 89 by norm_num, nthP_89]
  rw [show Nat.primeCounting 90 = 24 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_91 : a 91 = 11208 := by
  unfold a prime
  rw [show 91 - 1 = 90 by norm_num, nthP_90]
  rw [show Nat.primeCounting 91 = 24 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_92 : a 92 = 11496 := by
  unfold a prime
  rw [show 92 - 1 = 91 by norm_num, nthP_91]
  rw [show Nat.primeCounting 92 = 24 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_93 : a 93 = 11688 := by
  unfold a prime
  rw [show 93 - 1 = 92 by norm_num, nthP_92]
  rw [show Nat.primeCounting 93 = 24 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_94 : a 94 = 11784 := by
  unfold a prime
  rw [show 94 - 1 = 93 by norm_num, nthP_93]
  rw [show Nat.primeCounting 94 = 24 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_95 : a 95 = 11976 := by
  unfold a prime
  rw [show 95 - 1 = 94 by norm_num, nthP_94]
  rw [show Nat.primeCounting 95 = 24 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_96 : a 96 = 12072 := by
  unfold a prime
  rw [show 96 - 1 = 95 by norm_num, nthP_95]
  rw [show Nat.primeCounting 96 = 24 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_97 : a 97 = 12725 := by
  unfold a prime
  rw [show 97 - 1 = 96 by norm_num, nthP_96]
  rw [show Nat.primeCounting 97 = 25 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_98 : a 98 = 13025 := by
  unfold a prime
  rw [show 98 - 1 = 97 by norm_num, nthP_97]
  rw [show Nat.primeCounting 98 = 25 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_99 : a 99 = 13075 := by
  unfold a prime
  rw [show 99 - 1 = 98 by norm_num, nthP_98]
  rw [show Nat.primeCounting 99 = 25 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_100 : a 100 = 13525 := by
  unfold a prime
  rw [show 100 - 1 = 99 by norm_num, nthP_99]
  rw [show Nat.primeCounting 100 = 25 by decide]
set_option maxRecDepth 10000 in
private lemma a_eq_101 : a 101 = 14222 := by
  unfold a prime
  rw [show 101 - 1 = 100 by norm_num, nthP_100]
  rw [show Nat.primeCounting 101 = 26 by decide]

private lemma case_1 : ∃ p, p.Prime ∧ a 1 < p ∧ p < a 2 := by
  refine ⟨2, by norm_num, ?_, ?_⟩
  · rw [a_eq_1]; norm_num
  · rw [a_eq_2]; norm_num
private lemma case_2 : ∃ p, p.Prime ∧ a 2 < p ∧ p < a 3 := by
  refine ⟨5, by norm_num, ?_, ?_⟩
  · rw [a_eq_2]; norm_num
  · rw [a_eq_3]; norm_num
private lemma case_3 : ∃ p, p.Prime ∧ a 3 < p ∧ p < a 4 := by
  refine ⟨11, by norm_num, ?_, ?_⟩
  · rw [a_eq_3]; norm_num
  · rw [a_eq_4]; norm_num
private lemma case_4 : ∃ p, p.Prime ∧ a 4 < p ∧ p < a 5 := by
  refine ⟨17, by norm_num, ?_, ?_⟩
  · rw [a_eq_4]; norm_num
  · rw [a_eq_5]; norm_num
private lemma case_5 : ∃ p, p.Prime ∧ a 5 < p ∧ p < a 6 := by
  refine ⟨37, by norm_num, ?_, ?_⟩
  · rw [a_eq_5]; norm_num
  · rw [a_eq_6]; norm_num
private lemma case_6 : ∃ p, p.Prime ∧ a 6 < p ∧ p < a 7 := by
  refine ⟨41, by norm_num, ?_, ?_⟩
  · rw [a_eq_6]; norm_num
  · rw [a_eq_7]; norm_num
private lemma case_7 : ∃ p, p.Prime ∧ a 7 < p ∧ p < a 8 := by
  refine ⟨71, by norm_num, ?_, ?_⟩
  · rw [a_eq_7]; norm_num
  · rw [a_eq_8]; norm_num
private lemma case_8 : ∃ p, p.Prime ∧ a 8 < p ∧ p < a 9 := by
  refine ⟨79, by norm_num, ?_, ?_⟩
  · rw [a_eq_8]; norm_num
  · rw [a_eq_9]; norm_num
private lemma case_9 : ∃ p, p.Prime ∧ a 9 < p ∧ p < a 10 := by
  refine ⟨97, by norm_num, ?_, ?_⟩
  · rw [a_eq_9]; norm_num
  · rw [a_eq_10]; norm_num
private lemma case_10 : ∃ p, p.Prime ∧ a 10 < p ∧ p < a 11 := by
  refine ⟨127, by norm_num, ?_, ?_⟩
  · rw [a_eq_10]; norm_num
  · rw [a_eq_11]; norm_num
private lemma case_11 : ∃ p, p.Prime ∧ a 11 < p ∧ p < a 12 := by
  refine ⟨157, by norm_num, ?_, ?_⟩
  · rw [a_eq_11]; norm_num
  · rw [a_eq_12]; norm_num
private lemma case_12 : ∃ p, p.Prime ∧ a 12 < p ∧ p < a 13 := by
  refine ⟨191, by norm_num, ?_, ?_⟩
  · rw [a_eq_12]; norm_num
  · rw [a_eq_13]; norm_num
private lemma case_13 : ∃ p, p.Prime ∧ a 13 < p ∧ p < a 14 := by
  refine ⟨251, by norm_num, ?_, ?_⟩
  · rw [a_eq_13]; norm_num
  · rw [a_eq_14]; norm_num
private lemma case_14 : ∃ p, p.Prime ∧ a 14 < p ∧ p < a 15 := by
  refine ⟨263, by norm_num, ?_, ?_⟩
  · rw [a_eq_14]; norm_num
  · rw [a_eq_15]; norm_num
private lemma case_15 : ∃ p, p.Prime ∧ a 15 < p ∧ p < a 16 := by
  refine ⟨283, by norm_num, ?_, ?_⟩
  · rw [a_eq_15]; norm_num
  · rw [a_eq_16]; norm_num
private lemma case_16 : ∃ p, p.Prime ∧ a 16 < p ∧ p < a 17 := by
  refine ⟨331, by norm_num, ?_, ?_⟩
  · rw [a_eq_16]; norm_num
  · rw [a_eq_17]; norm_num
private lemma case_17 : ∃ p, p.Prime ∧ a 17 < p ∧ p < a 18 := by
  refine ⟨419, by norm_num, ?_, ?_⟩
  · rw [a_eq_17]; norm_num
  · rw [a_eq_18]; norm_num
private lemma case_18 : ∃ p, p.Prime ∧ a 18 < p ∧ p < a 19 := by
  refine ⟨431, by norm_num, ?_, ?_⟩
  · rw [a_eq_18]; norm_num
  · rw [a_eq_19]; norm_num
private lemma case_19 : ∃ p, p.Prime ∧ a 19 < p ∧ p < a 20 := by
  refine ⟨541, by norm_num, ?_, ?_⟩
  · rw [a_eq_19]; norm_num
  · rw [a_eq_20]; norm_num
private lemma case_20 : ∃ p, p.Prime ∧ a 20 < p ∧ p < a 21 := by
  refine ⟨569, by norm_num, ?_, ?_⟩
  · rw [a_eq_20]; norm_num
  · rw [a_eq_21]; norm_num
private lemma case_21 : ∃ p, p.Prime ∧ a 21 < p ∧ p < a 22 := by
  refine ⟨587, by norm_num, ?_, ?_⟩
  · rw [a_eq_21]; norm_num
  · rw [a_eq_22]; norm_num
private lemma case_22 : ∃ p, p.Prime ∧ a 22 < p ∧ p < a 23 := by
  refine ⟨641, by norm_num, ?_, ?_⟩
  · rw [a_eq_22]; norm_num
  · rw [a_eq_23]; norm_num
private lemma case_23 : ∃ p, p.Prime ∧ a 23 < p ∧ p < a 24 := by
  refine ⟨751, by norm_num, ?_, ?_⟩
  · rw [a_eq_23]; norm_num
  · rw [a_eq_24]; norm_num
private lemma case_24 : ∃ p, p.Prime ∧ a 24 < p ∧ p < a 25 := by
  refine ⟨809, by norm_num, ?_, ?_⟩
  · rw [a_eq_24]; norm_num
  · rw [a_eq_25]; norm_num
private lemma case_25 : ∃ p, p.Prime ∧ a 25 < p ∧ p < a 26 := by
  refine ⟨877, by norm_num, ?_, ?_⟩
  · rw [a_eq_25]; norm_num
  · rw [a_eq_26]; norm_num
private lemma case_26 : ∃ p, p.Prime ∧ a 26 < p ∧ p < a 27 := by
  refine ⟨911, by norm_num, ?_, ?_⟩
  · rw [a_eq_26]; norm_num
  · rw [a_eq_27]; norm_num
private lemma case_27 : ∃ p, p.Prime ∧ a 27 < p ∧ p < a 28 := by
  refine ⟨929, by norm_num, ?_, ?_⟩
  · rw [a_eq_27]; norm_num
  · rw [a_eq_28]; norm_num
private lemma case_28 : ∃ p, p.Prime ∧ a 28 < p ∧ p < a 29 := by
  refine ⟨967, by norm_num, ?_, ?_⟩
  · rw [a_eq_28]; norm_num
  · rw [a_eq_29]; norm_num
private lemma case_29 : ∃ p, p.Prime ∧ a 29 < p ∧ p < a 30 := by
  refine ⟨1091, by norm_num, ?_, ?_⟩
  · rw [a_eq_29]; norm_num
  · rw [a_eq_30]; norm_num
private lemma case_30 : ∃ p, p.Prime ∧ a 30 < p ∧ p < a 31 := by
  refine ⟨1151, by norm_num, ?_, ?_⟩
  · rw [a_eq_30]; norm_num
  · rw [a_eq_31]; norm_num
private lemma case_31 : ∃ p, p.Prime ∧ a 31 < p ∧ p < a 32 := by
  refine ⟨1399, by norm_num, ?_, ?_⟩
  · rw [a_eq_31]; norm_num
  · rw [a_eq_32]; norm_num
private lemma case_32 : ∃ p, p.Prime ∧ a 32 < p ∧ p < a 33 := by
  refine ⟨1447, by norm_num, ?_, ?_⟩
  · rw [a_eq_32]; norm_num
  · rw [a_eq_33]; norm_num
private lemma case_33 : ∃ p, p.Prime ∧ a 33 < p ∧ p < a 34 := by
  refine ⟨1511, by norm_num, ?_, ?_⟩
  · rw [a_eq_33]; norm_num
  · rw [a_eq_34]; norm_num
private lemma case_34 : ∃ p, p.Prime ∧ a 34 < p ∧ p < a 35 := by
  refine ⟨1531, by norm_num, ?_, ?_⟩
  · rw [a_eq_34]; norm_num
  · rw [a_eq_35]; norm_num
private lemma case_35 : ∃ p, p.Prime ∧ a 35 < p ∧ p < a 36 := by
  refine ⟨1657, by norm_num, ?_, ?_⟩
  · rw [a_eq_35]; norm_num
  · rw [a_eq_36]; norm_num
private lemma case_36 : ∃ p, p.Prime ∧ a 36 < p ∧ p < a 37 := by
  refine ⟨1663, by norm_num, ?_, ?_⟩
  · rw [a_eq_36]; norm_num
  · rw [a_eq_37]; norm_num
private lemma case_37 : ∃ p, p.Prime ∧ a 37 < p ∧ p < a 38 := by
  refine ⟨1889, by norm_num, ?_, ?_⟩
  · rw [a_eq_37]; norm_num
  · rw [a_eq_38]; norm_num
private lemma case_38 : ∃ p, p.Prime ∧ a 38 < p ∧ p < a 39 := by
  refine ⟨1973, by norm_num, ?_, ?_⟩
  · rw [a_eq_38]; norm_num
  · rw [a_eq_39]; norm_num
private lemma case_39 : ∃ p, p.Prime ∧ a 39 < p ∧ p < a 40 := by
  refine ⟨2011, by norm_num, ?_, ?_⟩
  · rw [a_eq_39]; norm_num
  · rw [a_eq_40]; norm_num
private lemma case_40 : ∃ p, p.Prime ∧ a 40 < p ∧ p < a 41 := by
  refine ⟨2081, by norm_num, ?_, ?_⟩
  · rw [a_eq_40]; norm_num
  · rw [a_eq_41]; norm_num
private lemma case_41 : ∃ p, p.Prime ∧ a 41 < p ∧ p < a 42 := by
  refine ⟨2333, by norm_num, ?_, ?_⟩
  · rw [a_eq_41]; norm_num
  · rw [a_eq_42]; norm_num
private lemma case_42 : ∃ p, p.Prime ∧ a 42 < p ∧ p < a 43 := by
  refine ⟨2357, by norm_num, ?_, ?_⟩
  · rw [a_eq_42]; norm_num
  · rw [a_eq_43]; norm_num
private lemma case_43 : ∃ p, p.Prime ∧ a 43 < p ∧ p < a 44 := by
  refine ⟨2677, by norm_num, ?_, ?_⟩
  · rw [a_eq_43]; norm_num
  · rw [a_eq_44]; norm_num
private lemma case_44 : ∃ p, p.Prime ∧ a 44 < p ∧ p < a 45 := by
  refine ⟨2707, by norm_num, ?_, ?_⟩
  · rw [a_eq_44]; norm_num
  · rw [a_eq_45]; norm_num
private lemma case_45 : ∃ p, p.Prime ∧ a 45 < p ∧ p < a 46 := by
  refine ⟨2767, by norm_num, ?_, ?_⟩
  · rw [a_eq_45]; norm_num
  · rw [a_eq_46]; norm_num
private lemma case_46 : ∃ p, p.Prime ∧ a 46 < p ∧ p < a 47 := by
  refine ⟨2789, by norm_num, ?_, ?_⟩
  · rw [a_eq_46]; norm_num
  · rw [a_eq_47]; norm_num
private lemma case_47 : ∃ p, p.Prime ∧ a 47 < p ∧ p < a 48 := by
  refine ⟨3167, by norm_num, ?_, ?_⟩
  · rw [a_eq_47]; norm_num
  · rw [a_eq_48]; norm_num
private lemma case_48 : ∃ p, p.Prime ∧ a 48 < p ∧ p < a 49 := by
  refine ⟨3347, by norm_num, ?_, ?_⟩
  · rw [a_eq_48]; norm_num
  · rw [a_eq_49]; norm_num
private lemma case_49 : ∃ p, p.Prime ∧ a 49 < p ∧ p < a 50 := by
  refine ⟨3407, by norm_num, ?_, ?_⟩
  · rw [a_eq_49]; norm_num
  · rw [a_eq_50]; norm_num
private lemma case_50 : ∃ p, p.Prime ∧ a 50 < p ∧ p < a 51 := by
  refine ⟨3449, by norm_num, ?_, ?_⟩
  · rw [a_eq_50]; norm_num
  · rw [a_eq_51]; norm_num
private lemma case_51 : ∃ p, p.Prime ∧ a 51 < p ∧ p < a 52 := by
  refine ⟨3499, by norm_num, ?_, ?_⟩
  · rw [a_eq_51]; norm_num
  · rw [a_eq_52]; norm_num
private lemma case_52 : ∃ p, p.Prime ∧ a 52 < p ∧ p < a 53 := by
  refine ⟨3593, by norm_num, ?_, ?_⟩
  · rw [a_eq_52]; norm_num
  · rw [a_eq_53]; norm_num
private lemma case_53 : ∃ p, p.Prime ∧ a 53 < p ∧ p < a 54 := by
  refine ⟨3863, by norm_num, ?_, ?_⟩
  · rw [a_eq_53]; norm_num
  · rw [a_eq_54]; norm_num
private lemma case_54 : ∃ p, p.Prime ∧ a 54 < p ∧ p < a 55 := by
  refine ⟨4019, by norm_num, ?_, ?_⟩
  · rw [a_eq_54]; norm_num
  · rw [a_eq_55]; norm_num
private lemma case_55 : ∃ p, p.Prime ∧ a 55 < p ∧ p < a 56 := by
  refine ⟨4127, by norm_num, ?_, ?_⟩
  · rw [a_eq_55]; norm_num
  · rw [a_eq_56]; norm_num
private lemma case_56 : ∃ p, p.Prime ∧ a 56 < p ∧ p < a 57 := by
  refine ⟨4211, by norm_num, ?_, ?_⟩
  · rw [a_eq_56]; norm_num
  · rw [a_eq_57]; norm_num
private lemma case_57 : ∃ p, p.Prime ∧ a 57 < p ∧ p < a 58 := by
  refine ⟨4327, by norm_num, ?_, ?_⟩
  · rw [a_eq_57]; norm_num
  · rw [a_eq_58]; norm_num
private lemma case_58 : ∃ p, p.Prime ∧ a 58 < p ∧ p < a 59 := by
  refine ⟨4337, by norm_num, ?_, ?_⟩
  · rw [a_eq_58]; norm_num
  · rw [a_eq_59]; norm_num
private lemma case_59 : ∃ p, p.Prime ∧ a 59 < p ∧ p < a 60 := by
  refine ⟨4721, by norm_num, ?_, ?_⟩
  · rw [a_eq_59]; norm_num
  · rw [a_eq_60]; norm_num
private lemma case_60 : ∃ p, p.Prime ∧ a 60 < p ∧ p < a 61 := by
  refine ⟨4783, by norm_num, ?_, ?_⟩
  · rw [a_eq_60]; norm_num
  · rw [a_eq_61]; norm_num
private lemma case_61 : ∃ p, p.Prime ∧ a 61 < p ∧ p < a 62 := by
  refine ⟨5099, by norm_num, ?_, ?_⟩
  · rw [a_eq_61]; norm_num
  · rw [a_eq_62]; norm_num
private lemma case_62 : ∃ p, p.Prime ∧ a 62 < p ∧ p < a 63 := by
  refine ⟨5279, by norm_num, ?_, ?_⟩
  · rw [a_eq_62]; norm_num
  · rw [a_eq_63]; norm_num
private lemma case_63 : ∃ p, p.Prime ∧ a 63 < p ∧ p < a 64 := by
  refine ⟨5527, by norm_num, ?_, ?_⟩
  · rw [a_eq_63]; norm_num
  · rw [a_eq_64]; norm_num
private lemma case_64 : ∃ p, p.Prime ∧ a 64 < p ∧ p < a 65 := by
  refine ⟨5623, by norm_num, ?_, ?_⟩
  · rw [a_eq_64]; norm_num
  · rw [a_eq_65]; norm_num
private lemma case_65 : ∃ p, p.Prime ∧ a 65 < p ∧ p < a 66 := by
  refine ⟨5639, by norm_num, ?_, ?_⟩
  · rw [a_eq_65]; norm_num
  · rw [a_eq_66]; norm_num
private lemma case_66 : ∃ p, p.Prime ∧ a 66 < p ∧ p < a 67 := by
  refine ⟨5711, by norm_num, ?_, ?_⟩
  · rw [a_eq_66]; norm_num
  · rw [a_eq_67]; norm_num
private lemma case_67 : ∃ p, p.Prime ∧ a 67 < p ∧ p < a 68 := by
  refine ⟨6299, by norm_num, ?_, ?_⟩
  · rw [a_eq_67]; norm_num
  · rw [a_eq_68]; norm_num
private lemma case_68 : ∃ p, p.Prime ∧ a 68 < p ∧ p < a 69 := by
  refine ⟨6421, by norm_num, ?_, ?_⟩
  · rw [a_eq_68]; norm_num
  · rw [a_eq_69]; norm_num
private lemma case_69 : ∃ p, p.Prime ∧ a 69 < p ∧ p < a 70 := by
  refine ⟨6599, by norm_num, ?_, ?_⟩
  · rw [a_eq_69]; norm_num
  · rw [a_eq_70]; norm_num
private lemma case_70 : ∃ p, p.Prime ∧ a 70 < p ∧ p < a 71 := by
  refine ⟨6637, by norm_num, ?_, ?_⟩
  · rw [a_eq_70]; norm_num
  · rw [a_eq_71]; norm_num
private lemma case_71 : ∃ p, p.Prime ∧ a 71 < p ∧ p < a 72 := by
  refine ⟨7069, by norm_num, ?_, ?_⟩
  · rw [a_eq_71]; norm_num
  · rw [a_eq_72]; norm_num
private lemma case_72 : ∃ p, p.Prime ∧ a 72 < p ∧ p < a 73 := by
  refine ⟨7187, by norm_num, ?_, ?_⟩
  · rw [a_eq_72]; norm_num
  · rw [a_eq_73]; norm_num
private lemma case_73 : ∃ p, p.Prime ∧ a 73 < p ∧ p < a 74 := by
  refine ⟨7717, by norm_num, ?_, ?_⟩
  · rw [a_eq_73]; norm_num
  · rw [a_eq_74]; norm_num
private lemma case_74 : ∃ p, p.Prime ∧ a 74 < p ∧ p < a 75 := by
  refine ⟨7841, by norm_num, ?_, ?_⟩
  · rw [a_eq_74]; norm_num
  · rw [a_eq_75]; norm_num
private lemma case_75 : ∃ p, p.Prime ∧ a 75 < p ∧ p < a 76 := by
  refine ⟨7963, by norm_num, ?_, ?_⟩
  · rw [a_eq_75]; norm_num
  · rw [a_eq_76]; norm_num
private lemma case_76 : ∃ p, p.Prime ∧ a 76 < p ∧ p < a 77 := by
  refine ⟨8053, by norm_num, ?_, ?_⟩
  · rw [a_eq_76]; norm_num
  · rw [a_eq_77]; norm_num
private lemma case_77 : ∃ p, p.Prime ∧ a 77 < p ∧ p < a 78 := by
  refine ⟨8171, by norm_num, ?_, ?_⟩
  · rw [a_eq_77]; norm_num
  · rw [a_eq_78]; norm_num
private lemma case_78 : ∃ p, p.Prime ∧ a 78 < p ∧ p < a 79 := by
  refine ⟨8353, by norm_num, ?_, ?_⟩
  · rw [a_eq_78]; norm_num
  · rw [a_eq_79]; norm_num
private lemma case_79 : ∃ p, p.Prime ∧ a 79 < p ∧ p < a 80 := by
  refine ⟨8831, by norm_num, ?_, ?_⟩
  · rw [a_eq_79]; norm_num
  · rw [a_eq_80]; norm_num
private lemma case_80 : ∃ p, p.Prime ∧ a 80 < p ∧ p < a 81 := by
  refine ⟨8999, by norm_num, ?_, ?_⟩
  · rw [a_eq_80]; norm_num
  · rw [a_eq_81]; norm_num
private lemma case_81 : ∃ p, p.Prime ∧ a 81 < p ∧ p < a 82 := by
  refine ⟨9221, by norm_num, ?_, ?_⟩
  · rw [a_eq_81]; norm_num
  · rw [a_eq_82]; norm_num
private lemma case_82 : ∃ p, p.Prime ∧ a 82 < p ∧ p < a 83 := by
  refine ⟨9277, by norm_num, ?_, ?_⟩
  · rw [a_eq_82]; norm_num
  · rw [a_eq_83]; norm_num
private lemma case_83 : ∃ p, p.Prime ∧ a 83 < p ∧ p < a 84 := by
  refine ⟨9923, by norm_num, ?_, ?_⟩
  · rw [a_eq_83]; norm_num
  · rw [a_eq_84]; norm_num
private lemma case_84 : ∃ p, p.Prime ∧ a 84 < p ∧ p < a 85 := by
  refine ⟨9967, by norm_num, ?_, ?_⟩
  · rw [a_eq_84]; norm_num
  · rw [a_eq_85]; norm_num
private lemma case_85 : ∃ p, p.Prime ∧ a 85 < p ∧ p < a 86 := by
  refine ⟨10099, by norm_num, ?_, ?_⟩
  · rw [a_eq_85]; norm_num
  · rw [a_eq_86]; norm_num
private lemma case_86 : ∃ p, p.Prime ∧ a 86 < p ∧ p < a 87 := by
  refine ⟨10193, by norm_num, ?_, ?_⟩
  · rw [a_eq_86]; norm_num
  · rw [a_eq_87]; norm_num
private lemma case_87 : ∃ p, p.Prime ∧ a 87 < p ∧ p < a 88 := by
  refine ⟨10331, by norm_num, ?_, ?_⟩
  · rw [a_eq_87]; norm_num
  · rw [a_eq_88]; norm_num
private lemma case_88 : ∃ p, p.Prime ∧ a 88 < p ∧ p < a 89 := by
  refine ⟨10513, by norm_num, ?_, ?_⟩
  · rw [a_eq_88]; norm_num
  · rw [a_eq_89]; norm_num
private lemma case_89 : ∃ p, p.Prime ∧ a 89 < p ∧ p < a 90 := by
  refine ⟨11069, by norm_num, ?_, ?_⟩
  · rw [a_eq_89]; norm_num
  · rw [a_eq_90]; norm_num
private lemma case_90 : ∃ p, p.Prime ∧ a 90 < p ∧ p < a 91 := by
  refine ⟨11113, by norm_num, ?_, ?_⟩
  · rw [a_eq_90]; norm_num
  · rw [a_eq_91]; norm_num
private lemma case_91 : ∃ p, p.Prime ∧ a 91 < p ∧ p < a 92 := by
  refine ⟨11213, by norm_num, ?_, ?_⟩
  · rw [a_eq_91]; norm_num
  · rw [a_eq_92]; norm_num
private lemma case_92 : ∃ p, p.Prime ∧ a 92 < p ∧ p < a 93 := by
  refine ⟨11497, by norm_num, ?_, ?_⟩
  · rw [a_eq_92]; norm_num
  · rw [a_eq_93]; norm_num
private lemma case_93 : ∃ p, p.Prime ∧ a 93 < p ∧ p < a 94 := by
  refine ⟨11689, by norm_num, ?_, ?_⟩
  · rw [a_eq_93]; norm_num
  · rw [a_eq_94]; norm_num
private lemma case_94 : ∃ p, p.Prime ∧ a 94 < p ∧ p < a 95 := by
  refine ⟨11789, by norm_num, ?_, ?_⟩
  · rw [a_eq_94]; norm_num
  · rw [a_eq_95]; norm_num
private lemma case_95 : ∃ p, p.Prime ∧ a 95 < p ∧ p < a 96 := by
  refine ⟨11981, by norm_num, ?_, ?_⟩
  · rw [a_eq_95]; norm_num
  · rw [a_eq_96]; norm_num
private lemma case_96 : ∃ p, p.Prime ∧ a 96 < p ∧ p < a 97 := by
  refine ⟨12073, by norm_num, ?_, ?_⟩
  · rw [a_eq_96]; norm_num
  · rw [a_eq_97]; norm_num
private lemma case_97 : ∃ p, p.Prime ∧ a 97 < p ∧ p < a 98 := by
  refine ⟨12739, by norm_num, ?_, ?_⟩
  · rw [a_eq_97]; norm_num
  · rw [a_eq_98]; norm_num
private lemma case_98 : ∃ p, p.Prime ∧ a 98 < p ∧ p < a 99 := by
  refine ⟨13033, by norm_num, ?_, ?_⟩
  · rw [a_eq_98]; norm_num
  · rw [a_eq_99]; norm_num
private lemma case_99 : ∃ p, p.Prime ∧ a 99 < p ∧ p < a 100 := by
  refine ⟨13093, by norm_num, ?_, ?_⟩
  · rw [a_eq_99]; norm_num
  · rw [a_eq_100]; norm_num
private lemma case_100 : ∃ p, p.Prime ∧ a 100 < p ∧ p < a 101 := by
  refine ⟨13537, by norm_num, ?_, ?_⟩
  · rw [a_eq_100]; norm_num
  · rw [a_eq_101]; norm_num

def H1 : Prop := ∀ n, 100 < n → ¬ (n + 1).Prime → ∃ p, p.Prime ∧ a n < p ∧ p < a (n + 1)
def H2 : Prop := ∀ n, 100 < n → (n + 1).Prime → ∃ p, p.Prime ∧ a n < p ∧ p < a (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a128930.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · interval_cases n <;> simp only [case_1, case_2, case_3, case_4, case_5, case_6, case_7, case_8, case_9, case_10, case_11, case_12, case_13, case_14, case_15, case_16, case_17, case_18, case_19, case_20, case_21, case_22, case_23, case_24, case_25, case_26, case_27, case_28, case_29, case_30, case_31, case_32, case_33, case_34, case_35, case_36, case_37, case_38, case_39, case_40, case_41, case_42, case_43, case_44, case_45, case_46, case_47, case_48, case_49, case_50, case_51, case_52, case_53, case_54, case_55, case_56, case_57, case_58, case_59, case_60, case_61, case_62, case_63, case_64, case_65, case_66, case_67, case_68, case_69, case_70, case_71, case_72, case_73, case_74, case_75, case_76, case_77, case_78, case_79, case_80, case_81, case_82, case_83, case_84, case_85, case_86, case_87, case_88, case_89, case_90, case_91, case_92, case_93, case_94, case_95, case_96, case_97, case_98, case_99, case_100]
  · by_cases hp : (n + 1).Prime
    · exact h2 n (by omega) hp
    · exact h1 n (by omega) hp

end OMA.R_oeis_a128930_R2
