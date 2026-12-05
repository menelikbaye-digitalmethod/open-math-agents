import OMAReductions.R_OeisA231577_conjecture_R1_H1_R1
-- Step OeisA231577.conjecture.R1.H1.R1.H1: hypothesis H1 of reduction OeisA231577.conjecture.R1.H1.R1
-- Credit: @ehsanmok

namespace OMA.A231577H1

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

/-- The computable part of a Lucas (Pratt) certificate. -/
def chk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf 64 a (p - 1) p == 1 &&
    L.all (fun qk => pmf 64 a ((p - 1) / qk.1) p != 1)

theorem pratt (p a : ℕ) (L : List (ℕ × ℕ)) (hc : chk p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    pmf_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

end OMA.A231577H1

open OMA.A231577H1

theorem pr3046079 : Nat.Prime 3046079 :=
  pratt 3046079 7 [(2, 1), (7, 1), (217577, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4294971391 : Nat.Prime 4294971391 :=
  pratt 4294971391 6 [(2, 1), (3, 1), (5, 1), (47, 1), (3046079, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3046079 | norm_num)

theorem pr4203757 : Nat.Prime 4203757 :=
  pratt 4203757 2 [(2, 2), (3, 2), (23, 1), (5077, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2107883 : Nat.Prime 2107883 :=
  pratt 2107883 2 [(2, 1), (7, 2), (137, 1), (157, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr99955602961 : Nat.Prime 99955602961 :=
  pratt 99955602961 17 [(2, 4), (3, 1), (5, 1), (2503, 1), (166393, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2199023265143 : Nat.Prime 2199023265143 :=
  pratt 2199023265143 5 [(2, 1), (11, 1), (99955602961, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr99955602961 | norm_num)

theorem pr2147499401 : Nat.Prime 2147499401 :=
  pratt 2147499401 3 [(2, 3), (5, 2), (73, 1), (147089, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr54344881 : Nat.Prime 54344881 :=
  pratt 54344881 7 [(2, 4), (3, 2), (5, 1), (75479, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr220988597 : Nat.Prime 220988597 :=
  pratt 220988597 2 [(2, 2), (79, 1), (641, 1), (1091, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr288230376151726969 : Nat.Prime 288230376151726969 :=
  pratt 288230376151726969 19 [(2, 3), (3, 1), (54344881, 1), (220988597, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr54344881 | exact pr220988597 | norm_num)

theorem pr4294987799 : Nat.Prime 4294987799 :=
  pratt 4294987799 7 [(2, 1), (22739, 1), (94441, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr17179889687 : Nat.Prime 17179889687 :=
  pratt 17179889687 5 [(2, 1), (53, 1), (113, 1), (821, 1), (1747, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr268464617 : Nat.Prime 268464617 :=
  pratt 268464617 3 [(2, 3), (7, 1), (383, 1), (12517, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1086251 : Nat.Prime 1086251 :=
  pratt 1086251 2 [(2, 1), (5, 4), (11, 1), (79, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8426009 : Nat.Prime 8426009 :=
  pratt 8426009 3 [(2, 3), (29, 1), (36319, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2140517 : Nat.Prime 2140517 :=
  pratt 2140517 2 [(2, 2), (7, 2), (67, 1), (163, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1073785189 : Nat.Prime 1073785189 :=
  pratt 1073785189 6 [(2, 2), (3, 1), (7, 1), (149, 1), (85793, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr33605153 : Nat.Prime 33605153 :=
  pratt 33605153 3 [(2, 5), (7, 1), (71, 1), (2113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2151767 : Nat.Prime 2151767 :=
  pratt 2151767 5 [(2, 1), (401, 1), (2683, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4248919 : Nat.Prime 4248919 :=
  pratt 4248919 3 [(2, 1), (3, 2), (137, 1), (1723, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8395601 : Nat.Prime 8395601 :=
  pratt 8395601 3 [(2, 4), (5, 2), (139, 1), (151, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr67164809 : Nat.Prime 67164809 :=
  pratt 67164809 3 [(2, 3), (8395601, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr8395601 | norm_num)

theorem pr72057594037977391 : Nat.Prime 72057594037977391 :=
  pratt 72057594037977391 7 [(2, 1), (3, 1), (5, 1), (47, 1), (233, 1), (757, 1), (5087, 1), (56957, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4260007 : Nat.Prime 4260007 :=
  pratt 4260007 5 [(2, 1), (3, 3), (78889, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1121347 : Nat.Prime 1121347 :=
  pratt 1121347 2 [(2, 1), (3, 2), (62297, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1073816129 : Nat.Prime 1073816129 :=
  pratt 1073816129 3 [(2, 6), (7, 1), (11, 1), (217901, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr268512877 : Nat.Prime 268512877 :=
  pratt 268512877 2 [(2, 2), (3, 2), (137, 1), (54443, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr562949953491437 : Nat.Prime 562949953491437 :=
  pratt 562949953491437 3 [(2, 2), (7, 1), (619, 1), (154681, 1), (209983, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr61213441 : Nat.Prime 61213441 :=
  pratt 61213441 17 [(2, 8), (3, 1), (5, 1), (19, 1), (839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr73572071 : Nat.Prime 73572071 :=
  pratt 73572071 19 [(2, 1), (5, 1), (11, 1), (13, 1), (51449, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9007199254812623 : Nat.Prime 9007199254812623 :=
  pratt 9007199254812623 5 [(2, 1), (61213441, 1), (73572071, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr61213441 | exact pr73572071 | norm_num)

theorem pr2194613 : Nat.Prime 2194613 :=
  pratt 2194613 2 [(2, 2), (7, 2), (11197, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr34242697897 : Nat.Prime 34242697897 :=
  pratt 34242697897 5 [(2, 3), (3, 1), (11, 1), (23, 1), (277, 1), (20359, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr562949953426681 : Nat.Prime 562949953426681 :=
  pratt 562949953426681 11 [(2, 3), (3, 1), (5, 1), (137, 1), (34242697897, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr34242697897 | norm_num)

theorem pr9007199254826897 : Nat.Prime 9007199254826897 :=
  pratt 9007199254826897 3 [(2, 4), (562949953426681, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr562949953426681 | norm_num)

theorem pr3258737 : Nat.Prime 3258737 :=
  pratt 3258737 3 [(2, 4), (13, 1), (15667, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr8590030733 : Nat.Prime 8590030733 :=
  pratt 8590030733 2 [(2, 2), (659, 1), (3258737, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3258737 | norm_num)

theorem pr8589984209 : Nat.Prime 8589984209 :=
  pratt 8589984209 3 [(2, 4), (13, 1), (19, 1), (29, 1), (241, 1), (311, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr17179968419 : Nat.Prime 17179968419 :=
  pratt 17179968419 2 [(2, 1), (8589984209, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr8589984209 | norm_num)

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H1_R1.H1 := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 122 32 (by norm_num) (by norm_num) pr4294971391
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 157 19 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 159 22 (by norm_num) (by norm_num) pr4203757
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 167 21 (by norm_num) (by norm_num) pr2107883
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 172 19 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 179 41 (by norm_num) (by norm_num) pr2199023265143
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 189 19 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 208 31 (by norm_num) (by norm_num) pr2147499401
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 232 58 (by norm_num) (by norm_num) pr288230376151726969
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 234 32 (by norm_num) (by norm_num) pr4294987799
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 236 34 (by norm_num) (by norm_num) pr17179889687
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 244 19 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 269 28 (by norm_num) (by norm_num) pr268464617
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 285 19 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 294 20 (by norm_num) (by norm_num) pr1086251
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 296 23 (by norm_num) (by norm_num) pr8426009
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 315 21 (by norm_num) (by norm_num) pr2140517
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 324 30 (by norm_num) (by norm_num) pr1073785189
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 343 25 (by norm_num) (by norm_num) pr33605153
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 351 21 (by norm_num) (by norm_num) pr2151767
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 352 22 (by norm_num) (by norm_num) pr4248919
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 360 26 (by norm_num) (by norm_num) pr67164809
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 370 56 (by norm_num) (by norm_num) pr72057594037977391
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 384 22 (by norm_num) (by norm_num) pr4260007
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 401 20 (by norm_num) (by norm_num) pr1121347
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 415 30 (by norm_num) (by norm_num) pr1073816129
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 421 28 (by norm_num) (by norm_num) pr268512877
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 423 49 (by norm_num) (by norm_num) pr562949953491437
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 431 53 (by norm_num) (by norm_num) pr9007199254812623
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 462 21 (by norm_num) (by norm_num) pr2194613
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 467 53 (by norm_num) (by norm_num) pr9007199254826897
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 471 33 (by norm_num) (by norm_num) pr8590030733
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 472 19 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 479 34 (by norm_num) (by norm_num) pr17179968419
