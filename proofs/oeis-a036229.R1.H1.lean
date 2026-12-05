import OMAReductions.R_oeis_a036229_R1

-- Step oeis-a036229.R1.H1: every digit count n in [1, 100] has an n-digit
-- prime using only digits 1 and 2. Witnesses are certified by recursive
-- Pratt/Lucas certificates: the modular exponentiation and Lucas lemma are
-- adapted from @ehsanmok's proof of OeisA231577.conjecture.R1.H1.R1.H1.

namespace OMA.Step_a036229_H1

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
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && pmf 400 a (p - 1) p == 1 &&
    L.all (fun qk => pmf 400 a ((p - 1) / qk.1) p != 1)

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

end OMA.Step_a036229_H1

open OMA.Step_a036229_H1

theorem pr2 : Nat.Prime 2 :=
  pratt 2 3 [] (by decide +kernel) (by norm_num)
    (by simp)

theorem pr11 : Nat.Prime 11 :=
  pratt 11 2 [(2, 1), (5, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr211 : Nat.Prime 211 :=
  pratt 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2111 : Nat.Prime 2111 :=
  pratt 2111 7 [(2, 1), (5, 1), (211, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr12211 : Nat.Prime 12211 :=
  pratt 12211 2 [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr111121 : Nat.Prime 111121 :=
  pratt 111121 7 [(2, 4), (3, 1), (5, 1), (463, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1111211 : Nat.Prime 1111211 :=
  pratt 1111211 2 [(2, 1), (5, 1), (111121, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr11221211 : Nat.Prime 11221211 :=
  pratt 11221211 6 [(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (59, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr111112121 : Nat.Prime 111112121 :=
  pratt 111112121 3 [(2, 3), (5, 1), (7, 1), (101, 1), (3929, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1111111121 : Nat.Prime 1111111121 :=
  pratt 1111111121 11 [(2, 4), (5, 1), (7, 1), (109, 2), (167, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11111121121 : Nat.Prime 11111121121 :=
  pratt 11111121121 23 [(2, 5), (3, 1), (5, 1), (11, 1), (17, 1), (123787, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr111111211111 : Nat.Prime 111111211111 :=
  pratt 111111211111 6 [(2, 1), (3, 1), (5, 1), (14897, 1), (248621, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3086419781 : Nat.Prime 3086419781 :=
  pratt 3086419781 2 [(2, 2), (5, 1), (317, 1), (486817, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr18518518687 : Nat.Prime 18518518687 :=
  pratt 18518518687 5 [(2, 1), (3, 1), (3086419781, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3086419781 | norm_num)

theorem pr1111111121221 : Nat.Prime 1111111121221 :=
  pratt 1111111121221 11 [(2, 2), (3, 1), (5, 1), (18518518687, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr18518518687 | norm_num)

theorem pr2675017 : Nat.Prime 2675017 :=
  pratt 2675017 15 [(2, 3), (3, 2), (53, 1), (701, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11111111112221 : Nat.Prime 11111111112221 :=
  pratt 11111111112221 11 [(2, 2), (5, 1), (7, 1), (29669, 1), (2675017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2675017 | norm_num)

theorem pr3514813 : Nat.Prime 3514813 :=
  pratt 3514813 2 [(2, 2), (3, 1), (7, 1), (41843, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr111111112111121 : Nat.Prime 111111112111121 :=
  pratt 111111112111121 3 [(2, 4), (5, 1), (11, 1), (35923, 1), (3514813, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3514813 | norm_num)

theorem pr1756391951 : Nat.Prime 1756391951 :=
  pratt 1756391951 13 [(2, 1), (5, 2), (1481, 1), (23719, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1111111112122111 : Nat.Prime 1111111112122111 :=
  pratt 1111111112122111 6 [(2, 1), (3, 4), (5, 1), (11, 1), (71, 1), (1756391951, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1756391951 | norm_num)

theorem pr12838463063 : Nat.Prime 12838463063 :=
  pratt 12838463063 5 [(2, 1), (193, 1), (227, 1), (146521, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21212222211211121 : Nat.Prime 21212222211211121 :=
  pratt 21212222211211121 3 [(2, 4), (5, 1), (19, 1), (1087, 1), (12838463063, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr12838463063 | norm_num)

theorem pr28671637 : Nat.Prime 28671637 :=
  pratt 28671637 2 [(2, 2), (3, 1), (7, 1), (173, 1), (1973, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr114686549 : Nat.Prime 114686549 :=
  pratt 114686549 2 [(2, 2), (28671637, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr28671637 | norm_num)

theorem pr289239476579 : Nat.Prime 289239476579 :=
  pratt 289239476579 2 [(2, 1), (13, 1), (97, 1), (114686549, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr114686549 | norm_num)

theorem pr122111122222122221 : Nat.Prime 122111122222122221 :=
  pratt 122111122222122221 2 [(2, 2), (5, 1), (11, 1), (19, 1), (101, 1), (289239476579, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr289239476579 | norm_num)

theorem pr402280313 : Nat.Prime 402280313 :=
  pratt 402280313 3 [(2, 3), (7, 1), (19, 1), (378083, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3087099121963 : Nat.Prime 3087099121963 :=
  pratt 3087099121963 2 [(2, 1), (3, 1), (1279, 1), (402280313, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr402280313 | norm_num)

theorem pr1212211212221211211 : Nat.Prime 1212211212221211211 :=
  pratt 1212211212221211211 7 [(2, 1), (3, 2), (5, 1), (4363, 1), (3087099121963, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3087099121963 | norm_num)

theorem pr14934683 : Nat.Prime 14934683 :=
  pratt 14934683 6 [(2, 1), (7, 1), (23, 1), (46381, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4465171523341 : Nat.Prime 4465171523341 :=
  pratt 4465171523341 17 [(2, 2), (3, 2), (5, 1), (11, 1), (151, 1), (14934683, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr14934683 | norm_num)

theorem pr11111222122112211221 : Nat.Prime 11111222122112211221 :=
  pratt 11111222122112211221 7 [(2, 2), (5, 1), (11, 1), (11311, 1), (4465171523341, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4465171523341 | norm_num)

theorem pr221122121112122111221 : Nat.Prime 221122121112122111221 :=
  pratt 221122121112122111221 2 [(2, 2), (3, 1), (5, 1), (19, 1), (31, 1), (101, 1), (457, 1), (509, 1), (10093, 1), (26387, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr97870571 : Nat.Prime 97870571 :=
  pratt 97870571 2 [(2, 1), (5, 1), (7, 1), (1398151, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8156749 : Nat.Prime 8156749 :=
  pratt 8156749 2 [(2, 2), (3, 1), (337, 1), (2017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr206431003693 : Nat.Prime 206431003693 :=
  pratt 206431003693 2 [(2, 2), (3, 2), (19, 1), (37, 1), (8156749, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8156749 | norm_num)

theorem pr40407040407074037407 : Nat.Prime 40407040407074037407 :=
  pratt 40407040407074037407 5 [(2, 1), (97870571, 1), (206431003693, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr97870571 | exact pr206431003693 | norm_num)

theorem pr1212211212212221122211 : Nat.Prime 1212211212212221122211 :=
  pratt 1212211212212221122211 7 [(2, 1), (3, 1), (5, 1), (40407040407074037407, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr40407040407074037407 | norm_num)

theorem pr2285893 : Nat.Prime 2285893 :=
  pratt 2285893 2 [(2, 2), (3, 2), (7, 1), (47, 1), (193, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9143573 : Nat.Prime 9143573 :=
  pratt 9143573 2 [(2, 2), (2285893, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2285893 | norm_num)

theorem pr329168629 : Nat.Prime 329168629 :=
  pratt 329168629 6 [(2, 2), (3, 2), (9143573, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr9143573 | norm_num)

theorem pr7784479 : Nat.Prime 7784479 :=
  pratt 7784479 3 [(2, 1), (3, 3), (13, 2), (853, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr68192036041 : Nat.Prime 68192036041 :=
  pratt 68192036041 7 [(2, 3), (3, 1), (5, 1), (73, 1), (7784479, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr7784479 | norm_num)

theorem pr22222212222211212211111 : Nat.Prime 22222212222211212211111 :=
  pratt 22222212222211212211111 11 [(2, 1), (3, 2), (5, 1), (11, 1), (329168629, 1), (68192036041, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr329168629 | exact pr68192036041 | norm_num)

theorem pr4332011 : Nat.Prime 4332011 :=
  pratt 4332011 2 [(2, 1), (5, 1), (433201, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr424537079 : Nat.Prime 424537079 :=
  pratt 424537079 7 [(2, 1), (7, 2), (4332011, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4332011 | norm_num)

theorem pr112221122212212121211221 : Nat.Prime 112221122212212121211221 :=
  pratt 112221122212212121211221 2 [(2, 2), (3, 4), (5, 1), (13, 1), (101, 1), (5849, 1), (21247, 1), (424537079, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr424537079 | norm_num)

theorem pr34104803 : Nat.Prime 34104803 :=
  pratt 34104803 2 [(2, 1), (131, 1), (130171, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr56453202938659 : Nat.Prime 56453202938659 :=
  pratt 56453202938659 3 [(2, 1), (3, 1), (275881, 1), (34104803, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr34104803 | norm_num)

theorem pr122121222111221222122111 : Nat.Prime 122121222111221222122111 :=
  pratt 122121222111221222122111 3 [(2, 1), (3, 2), (5, 1), (31, 1), (41, 1), (18911, 1), (56453202938659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr56453202938659 | norm_num)

theorem pr1221212221112212221221111 : Nat.Prime 1221212221112212221221111 :=
  pratt 1221212221112212221221111 19 [(2, 1), (5, 1), (122121222111221222122111, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr122121222111221222122111 | norm_num)

theorem pr611271959 : Nat.Prime 611271959 :=
  pratt 611271959 7 [(2, 1), (11, 1), (17, 1), (1634417, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr74794922647 : Nat.Prime 74794922647 :=
  pratt 74794922647 5 [(2, 1), (3, 1), (41, 1), (1193, 1), (254857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12122211111211122122111221 : Nat.Prime 12122211111211122122111221 :=
  pratt 12122211111211122122111221 6 [(2, 2), (3, 3), (5, 1), (491, 1), (611271959, 1), (74794922647, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr611271959 | exact pr74794922647 | norm_num)

theorem pr6337261639 : Nat.Prime 6337261639 :=
  pratt 6337261639 3 [(2, 1), (3, 5), (47, 1), (421, 1), (659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3387487 : Nat.Prime 3387487 :=
  pratt 3387487 3 [(2, 1), (3, 1), (23, 1), (24547, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr102776355581 : Nat.Prime 102776355581 :=
  pratt 102776355581 2 [(2, 2), (5, 1), (37, 1), (41, 1), (3387487, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3387487 | norm_num)

theorem pr212122111122222221112111121 : Nat.Prime 212122111122222221112111121 :=
  pratt 212122111122222221112111121 7 [(2, 4), (3, 1), (5, 1), (23, 1), (59, 1), (6337261639, 1), (102776355581, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr6337261639 | exact pr102776355581 | norm_num)

theorem pr230165680337 : Nat.Prime 230165680337 :=
  pratt 230165680337 3 [(2, 4), (64381, 1), (223441, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr287540730683194727639 : Nat.Prime 287540730683194727639 :=
  pratt 287540730683194727639 19 [(2, 1), (7213, 1), (86599, 1), (230165680337, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr230165680337 | norm_num)

theorem pr2211211222212222111122121121 : Nat.Prime 2211211222212222111122121121 :=
  pratt 2211211222212222111122121121 11 [(2, 5), (3, 1), (5, 1), (37, 1), (433, 1), (287540730683194727639, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr287540730683194727639 | norm_num)

theorem pr8005241 : Nat.Prime 8005241 :=
  pratt 8005241 3 [(2, 3), (5, 1), (200131, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr10566918121 : Nat.Prime 10566918121 :=
  pratt 10566918121 29 [(2, 3), (3, 1), (5, 1), (11, 1), (8005241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8005241 | norm_num)

theorem pr549479742293 : Nat.Prime 549479742293 :=
  pratt 549479742293 2 [(2, 2), (13, 1), (10566918121, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr10566918121 | norm_num)

theorem pr83556131 : Nat.Prime 83556131 :=
  pratt 83556131 2 [(2, 1), (5, 1), (7, 1), (47, 1), (109, 1), (233, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr167112263 : Nat.Prime 167112263 :=
  pratt 167112263 5 [(2, 1), (83556131, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr83556131 | norm_num)

theorem pr1287767098679 : Nat.Prime 1287767098679 :=
  pratt 1287767098679 17 [(2, 1), (3853, 1), (167112263, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr167112263 | norm_num)

theorem pr12121221121121221111121122111 : Nat.Prime 12121221121121221111121122111 :=
  pratt 12121221121121221111121122111 3 [(2, 1), (3, 1), (5, 1), (571, 1), (549479742293, 1), (1287767098679, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr549479742293 | exact pr1287767098679 | norm_num)

theorem pr10348243 : Nat.Prime 10348243 :=
  pratt 10348243 5 [(2, 1), (3, 1), (109, 1), (15823, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6126159857 : Nat.Prime 6126159857 :=
  pratt 6126159857 3 [(2, 4), (37, 1), (10348243, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr10348243 | norm_num)

theorem pr294055673137 : Nat.Prime 294055673137 :=
  pratt 294055673137 10 [(2, 4), (3, 1), (6126159857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr6126159857 | norm_num)

theorem pr4580467513667237 : Nat.Prime 4580467513667237 :=
  pratt 4580467513667237 2 [(2, 2), (53, 1), (4909, 1), (22709, 1), (193813, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr121222121221222211111212122211 : Nat.Prime 121222121221222211111212122211 :=
  pratt 121222121221222211111212122211 3 [(2, 1), (3, 2), (5, 1), (294055673137, 1), (4580467513667237, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr294055673137 | exact pr4580467513667237 | norm_num)

theorem pr220355089 : Nat.Prime 220355089 :=
  pratt 220355089 13 [(2, 4), (3, 1), (17, 1), (23, 1), (59, 1), (199, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10559077 : Nat.Prime 10559077 :=
  pratt 10559077 2 [(2, 2), (3, 1), (11, 1), (167, 1), (479, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr53407811467 : Nat.Prime 53407811467 :=
  pratt 53407811467 2 [(2, 1), (3, 2), (281, 1), (10559077, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr10559077 | norm_num)

theorem pr5417612737102710295639541981 : Nat.Prime 5417612737102710295639541981 :=
  pratt 5417612737102710295639541981 2 [(2, 2), (5, 1), (149, 1), (179, 1), (863, 1), (220355089, 1), (53407811467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr220355089 | exact pr53407811467 | norm_num)

theorem pr2221221222212111221212212212211 : Nat.Prime 2221221222212111221212212212211 :=
  pratt 2221221222212111221212212212211 2 [(2, 1), (5, 1), (41, 1), (5417612737102710295639541981, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr5417612737102710295639541981 | norm_num)

theorem pr302852453 : Nat.Prime 302852453 :=
  pratt 302852453 2 [(2, 2), (7, 1), (29, 1), (372971, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6007836379 : Nat.Prime 6007836379 :=
  pratt 6007836379 2 [(2, 1), (3, 1), (541, 1), (1850843, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr267360878726331097 : Nat.Prime 267360878726331097 :=
  pratt 267360878726331097 10 [(2, 3), (3, 1), (7, 1), (264893, 1), (6007836379, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6007836379 | norm_num)

theorem pr12211221121122122222112112212211 : Nat.Prime 12211221121122122222112112212211 :=
  pratt 12211221121122122222112112212211 3 [(2, 1), (3, 1), (5, 1), (11, 1), (457, 1), (302852453, 1), (267360878726331097, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr302852453 | exact pr267360878726331097 | norm_num)

theorem pr599252138551667 : Nat.Prime 599252138551667 :=
  pratt 599252138551667 2 [(2, 1), (28309, 1), (55901, 1), (189337, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11980113322941613987259 : Nat.Prime 11980113322941613987259 :=
  pratt 11980113322941613987259 2 [(2, 1), (11, 1), (61, 1), (14897, 1), (599252138551667, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr599252138551667 | norm_num)

theorem pr20342232422354860550365783 : Nat.Prime 20342232422354860550365783 :=
  pratt 20342232422354860550365783 3 [(2, 1), (3, 1), (283, 1), (11980113322941613987259, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr11980113322941613987259 | norm_num)

theorem pr112211212221221211122111221211111 : Nat.Prime 112211212221221211122111221211111 :=
  pratt 112211212221221211122111221211111 11 [(2, 1), (5, 1), (11, 1), (50147, 1), (20342232422354860550365783, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr20342232422354860550365783 | norm_num)

theorem pr17303248883 : Nat.Prime 17303248883 :=
  pratt 17303248883 2 [(2, 1), (53, 1), (67, 1), (227, 1), (10733, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8645676277757 : Nat.Prime 8645676277757 :=
  pratt 8645676277757 3 [(2, 2), (7, 1), (41, 1), (61, 1), (857, 1), (144061, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9641831098480161541 : Nat.Prime 9641831098480161541 :=
  pratt 9641831098480161541 2 [(2, 2), (3, 1), (5, 1), (18587, 1), (8645676277757, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8645676277757 | norm_num)

theorem pr57850986590880969247 : Nat.Prime 57850986590880969247 :=
  pratt 57850986590880969247 6 [(2, 1), (3, 1), (9641831098480161541, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr9641831098480161541 | norm_num)

theorem pr1111121121211111111111112212222111 : Nat.Prime 1111121121211111111111112212222111 :=
  pratt 1111121121211111111111112212222111 15 [(2, 1), (3, 1), (5, 1), (37, 1), (17303248883, 1), (57850986590880969247, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr17303248883 | exact pr57850986590880969247 | norm_num)

theorem pr216254200837 : Nat.Prime 216254200837 :=
  pratt 216254200837 2 [(2, 2), (3, 1), (19, 1), (317, 1), (743, 1), (4027, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr70924687151 : Nat.Prime 70924687151 :=
  pratt 70924687151 23 [(2, 1), (5, 2), (23, 1), (79, 1), (780679, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr22128502391113 : Nat.Prime 22128502391113 :=
  pratt 22128502391113 5 [(2, 3), (3, 1), (13, 1), (70924687151, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr70924687151 | norm_num)

theorem pr22212122111212111122121222122221221 : Nat.Prime 22212122111212111122121222122221221 :=
  pratt 22212122111212111122121222122221221 7 [(2, 2), (3, 2), (5, 1), (19, 1), (31, 1), (43781, 1), (216254200837, 1), (22128502391113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr216254200837 | exact pr22128502391113 | norm_num)

theorem pr15875200769 : Nat.Prime 15875200769 :=
  pratt 15875200769 11 [(2, 8), (7, 1), (2917, 1), (3037, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr26479450369 : Nat.Prime 26479450369 :=
  pratt 26479450369 17 [(2, 8), (3, 3), (7, 1), (149, 1), (3673, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11068711 : Nat.Prime 11068711 :=
  pratt 11068711 11 [(2, 1), (3, 1), (5, 1), (368957, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr974511453863 : Nat.Prime 974511453863 :=
  pratt 974511453863 5 [(2, 1), (44021, 1), (11068711, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr11068711 | norm_num)

theorem pr221212111112122222211221122211121221 : Nat.Prime 221212111112122222211221122211121221 :=
  pratt 221212111112122222211221122211121221 6 [(2, 2), (3, 3), (5, 1), (15875200769, 1), (26479450369, 1), (974511453863, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr15875200769 | exact pr26479450369 | exact pr974511453863 | norm_num)

theorem pr21511951 : Nat.Prime 21511951 :=
  pratt 21511951 6 [(2, 1), (3, 1), (5, 2), (143413, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1419788767 : Nat.Prime 1419788767 :=
  pratt 1419788767 5 [(2, 1), (3, 1), (11, 1), (21511951, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr21511951 | norm_num)

theorem pr468012087637 : Nat.Prime 468012087637 :=
  pratt 468012087637 2 [(2, 2), (3, 1), (131, 1), (16963, 1), (17551, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9192392869256609889291887 : Nat.Prime 9192392869256609889291887 :=
  pratt 9192392869256609889291887 5 [(2, 1), (6917, 1), (1419788767, 1), (468012087637, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1419788767 | exact pr468012087637 | norm_num)

theorem pr1064993868260593795333800860273 : Nat.Prime 1064993868260593795333800860273 :=
  pratt 1064993868260593795333800860273 3 [(2, 4), (13, 1), (557, 1), (9192392869256609889291887, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr9192392869256609889291887 | norm_num)

theorem pr1212112121222112222221212111111112221 : Nat.Prime 1212112121222112222221212111111112221 :=
  pratt 1212112121222112222221212111111112221 2 [(2, 2), (3, 2), (5, 1), (6323, 1), (1064993868260593795333800860273, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1064993868260593795333800860273 | norm_num)

theorem pr3631233607 : Nat.Prime 3631233607 :=
  pratt 3631233607 3 [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (23, 1), (97, 1), (271, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2924915095635217 : Nat.Prime 2924915095635217 :=
  pratt 2924915095635217 7 [(2, 4), (3, 1), (97, 1), (173, 1), (3631233607, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3631233607 | norm_num)

theorem pr27391156676857 : Nat.Prime 27391156676857 :=
  pratt 27391156676857 5 [(2, 3), (3, 3), (7, 1), (109, 1), (829, 1), (200483, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr14462530725380497 : Nat.Prime 14462530725380497 :=
  pratt 14462530725380497 10 [(2, 4), (3, 1), (11, 1), (27391156676857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr27391156676857 | norm_num)

theorem pr11222211212122222111122222122222211211 : Nat.Prime 11222211212122222111122222122222211211 :=
  pratt 11222211212122222111122222122222211211 2 [(2, 1), (3, 1), (5, 1), (37, 1), (239, 1), (2924915095635217, 1), (14462530725380497, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2924915095635217 | exact pr14462530725380497 | norm_num)

theorem pr1972640587 : Nat.Prime 1972640587 :=
  pratt 1972640587 5 [(2, 1), (3, 1), (7, 1), (23, 1), (79, 1), (25849, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr36513907063 : Nat.Prime 36513907063 :=
  pratt 36513907063 3 [(2, 1), (3, 1), (17, 1), (10331, 1), (34651, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr60019049 : Nat.Prime 60019049 :=
  pratt 60019049 3 [(2, 3), (59, 1), (101, 1), (1259, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr120038099 : Nat.Prime 120038099 :=
  pratt 120038099 2 [(2, 1), (60019049, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr60019049 | norm_num)

theorem pr771604900373 : Nat.Prime 771604900373 :=
  pratt 771604900373 2 [(2, 2), (1607, 1), (120038099, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr120038099 | norm_num)

theorem pr338091715458901152413989 : Nat.Prime 338091715458901152413989 :=
  pratt 338091715458901152413989 2 [(2, 2), (3, 1), (36513907063, 1), (771604900373, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr36513907063 | exact pr771604900373 | norm_num)

theorem pr211111111111111112222222212212112221221 : Nat.Prime 211111111111111112222222212212112221221 :=
  pratt 211111111111111112222222212212112221221 3 [(2, 2), (5, 1), (7, 2), (17, 1), (19, 1), (1972640587, 1), (338091715458901152413989, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1972640587 | exact pr338091715458901152413989 | norm_num)

theorem pr88000469 : Nat.Prime 88000469 :=
  pratt 88000469 2 [(2, 2), (317, 1), (69401, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr134860894743439 : Nat.Prime 134860894743439 :=
  pratt 134860894743439 6 [(2, 1), (3, 2), (19, 1), (4481, 1), (88000469, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr88000469 | norm_num)

theorem pr163181682639561191 : Nat.Prime 163181682639561191 :=
  pratt 163181682639561191 11 [(2, 1), (5, 1), (11, 2), (134860894743439, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr134860894743439 | norm_num)

theorem pr326363365279122383 : Nat.Prime 326363365279122383 :=
  pratt 326363365279122383 5 [(2, 1), (163181682639561191, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr163181682639561191 | norm_num)

theorem pr226161919 : Nat.Prime 226161919 :=
  pratt 226161919 7 [(2, 1), (3, 2), (53, 1), (237067, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr42970764611 : Nat.Prime 42970764611 :=
  pratt 42970764611 6 [(2, 1), (5, 1), (19, 1), (226161919, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr226161919 | norm_num)

theorem pr10247238236785171 : Nat.Prime 10247238236785171 :=
  pratt 10247238236785171 3 [(2, 1), (3, 1), (5, 1), (7949, 1), (42970764611, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr42970764611 | norm_num)

theorem pr1112121222221122122222122112111222222221 : Nat.Prime 1112121222221122122222122112111222222221 :=
  pratt 1112121222221122122222122112111222222221 3 [(2, 2), (5, 1), (13, 1), (1279, 1), (10247238236785171, 1), (326363365279122383, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr10247238236785171 | exact pr326363365279122383 | norm_num)

theorem pr1433418229 : Nat.Prime 1433418229 :=
  pratt 1433418229 6 [(2, 2), (3, 3), (11, 1), (1206581, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1489653511 : Nat.Prime 1489653511 :=
  pratt 1489653511 6 [(2, 1), (3, 1), (5, 1), (53, 1), (936889, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr110505476753003 : Nat.Prime 110505476753003 :=
  pratt 110505476753003 2 [(2, 1), (29, 1), (1279, 1), (1489653511, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1489653511 | norm_num)

theorem pr663032860518019 : Nat.Prime 663032860518019 :=
  pratt 663032860518019 2 [(2, 1), (3, 1), (110505476753003, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr110505476753003 | norm_num)

theorem pr194264353455533136996606081103 : Nat.Prime 194264353455533136996606081103 :=
  pratt 194264353455533136996606081103 3 [(2, 1), (3, 1), (11, 1), (19, 1), (163, 1), (1433418229, 1), (663032860518019, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1433418229 | exact pr663032860518019 | norm_num)

theorem pr5827930603665994109898182433091 : Nat.Prime 5827930603665994109898182433091 :=
  pratt 5827930603665994109898182433091 10 [(2, 1), (3, 1), (5, 1), (194264353455533136996606081103, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr194264353455533136996606081103 | norm_num)

theorem pr12212221222211212221221211111211221122221 : Nat.Prime 12212221222211212221221211111211221122221 :=
  pratt 12212221222211212221221211111211221122221 29 [(2, 2), (3, 2), (5, 1), (7, 2), (237581, 1), (5827930603665994109898182433091, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5827930603665994109898182433091 | norm_num)

theorem pr6701603 : Nat.Prime 6701603 :=
  pratt 6701603 2 [(2, 1), (23, 1), (145687, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr29153081 : Nat.Prime 29153081 :=
  pratt 29153081 7 [(2, 3), (5, 1), (11, 1), (59, 1), (1123, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr524755459 : Nat.Prime 524755459 :=
  pratt 524755459 3 [(2, 1), (3, 2), (29153081, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr29153081 | norm_num)

theorem pr3258169417 : Nat.Prime 3258169417 :=
  pratt 3258169417 7 [(2, 3), (3, 2), (181, 1), (250013, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr103659924171588797 : Nat.Prime 103659924171588797 :=
  pratt 103659924171588797 2 [(2, 2), (11, 1), (317, 1), (2281, 1), (3258169417, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3258169417 | norm_num)

theorem pr111111221212212222122111121121212211122121 : Nat.Prime 111111221212212222122111121121212211122121 :=
  pratt 111111221212212222122111121121212211122121 11 [(2, 3), (3, 1), (5, 1), (13, 1), (61, 1), (3203, 1), (6701603, 1), (524755459, 1), (103659924171588797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr6701603 | exact pr524755459 | exact pr103659924171588797 | norm_num)

theorem pr659654753 : Nat.Prime 659654753 :=
  pratt 659654753 3 [(2, 5), (71, 1), (199, 1), (1459, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13725587 : Nat.Prime 13725587 :=
  pratt 13725587 2 [(2, 1), (7, 2), (140057, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1220255386618379 : Nat.Prime 1220255386618379 :=
  pratt 1220255386618379 2 [(2, 1), (11, 1), (23, 1), (175699, 1), (13725587, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13725587 | norm_num)

theorem pr35158661 : Nat.Prime 35158661 :=
  pratt 35158661 3 [(2, 2), (5, 1), (139, 1), (12647, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr703173221 : Nat.Prime 703173221 :=
  pratt 703173221 2 [(2, 2), (5, 1), (35158661, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr35158661 | norm_num)

theorem pr1406346443 : Nat.Prime 1406346443 :=
  pratt 1406346443 2 [(2, 1), (703173221, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr703173221 | norm_num)

theorem pr1222112221122111211211211221222111211112121 : Nat.Prime 1222112221122111211211211221222111211112121 :=
  pratt 1222112221122111211211211221222111211112121 3 [(2, 3), (5, 1), (4259, 1), (6337, 1), (659654753, 1), (1406346443, 1), (1220255386618379, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr659654753 | exact pr1406346443 | exact pr1220255386618379 | norm_num)

theorem pr7300333 : Nat.Prime 7300333 :=
  pratt 7300333 2 [(2, 2), (3, 2), (13, 1), (19, 1), (821, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8115977 : Nat.Prime 8115977 :=
  pratt 8115977 3 [(2, 3), (11, 1), (92227, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr64927817 : Nat.Prime 64927817 :=
  pratt 64927817 3 [(2, 3), (8115977, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr8115977 | norm_num)

theorem pr519422537 : Nat.Prime 519422537 :=
  pratt 519422537 3 [(2, 3), (64927817, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr64927817 | norm_num)

theorem pr118428338437 : Nat.Prime 118428338437 :=
  pratt 118428338437 2 [(2, 2), (3, 1), (19, 1), (519422537, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr519422537 | norm_num)

theorem pr710570030623 : Nat.Prime 710570030623 :=
  pratt 710570030623 5 [(2, 1), (3, 1), (118428338437, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr118428338437 | norm_num)

theorem pr275724347 : Nat.Prime 275724347 :=
  pratt 275724347 2 [(2, 1), (59, 1), (131, 1), (17837, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr944238429903179 : Nat.Prime 944238429903179 :=
  pratt 944238429903179 2 [(2, 1), (1712287, 1), (275724347, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr275724347 | norm_num)

theorem pr45323444635352593 : Nat.Prime 45323444635352593 :=
  pratt 45323444635352593 5 [(2, 4), (3, 1), (944238429903179, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr944238429903179 | norm_num)

theorem pr21212121121212212222221211111111222112112211 : Nat.Prime 21212121121212212222221211111111222112112211 :=
  pratt 21212121121212212222221211111111222112112211 2 [(2, 1), (5, 1), (71, 1), (83, 1), (1531, 1), (7300333, 1), (710570030623, 1), (45323444635352593, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr7300333 | exact pr710570030623 | exact pr45323444635352593 | norm_num)

theorem pr2555131 : Nat.Prime 2555131 :=
  pratt 2555131 14 [(2, 1), (3, 1), (5, 1), (53, 1), (1607, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr510130937 : Nat.Prime 510130937 :=
  pratt 510130937 3 [(2, 3), (7, 1), (53, 1), (171877, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr55094141197 : Nat.Prime 55094141197 :=
  pratt 55094141197 5 [(2, 2), (3, 3), (510130937, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr510130937 | norm_num)

theorem pr6501108661247 : Nat.Prime 6501108661247 :=
  pratt 6501108661247 5 [(2, 1), (59, 1), (55094141197, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr55094141197 | norm_num)

theorem pr91015521257459 : Nat.Prime 91015521257459 :=
  pratt 91015521257459 2 [(2, 1), (7, 1), (6501108661247, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr6501108661247 | norm_num)

theorem pr5990293 : Nat.Prime 5990293 :=
  pratt 5990293 2 [(2, 2), (3, 2), (7, 1), (11, 1), (2161, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr318336150607 : Nat.Prime 318336150607 :=
  pratt 318336150607 3 [(2, 1), (3, 1), (17, 1), (521, 1), (5990293, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5990293 | norm_num)

theorem pr1910016903643 : Nat.Prime 1910016903643 :=
  pratt 1910016903643 2 [(2, 1), (3, 1), (318336150607, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr318336150607 | norm_num)

theorem pr275042434124593 : Nat.Prime 275042434124593 :=
  pratt 275042434124593 10 [(2, 4), (3, 2), (1910016903643, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1910016903643 | norm_num)

theorem pr6652144490426192251124958222060723689 : Nat.Prime 6652144490426192251124958222060723689 :=
  pratt 6652144490426192251124958222060723689 3 [(2, 3), (13, 1), (2555131, 1), (91015521257459, 1), (275042434124593, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2555131 | exact pr91015521257459 | exact pr275042434124593 | norm_num)

theorem pr2778055277802805555530302802780555305552803 : Nat.Prime 2778055277802805555530302802780555305552803 :=
  pratt 2778055277802805555530302802780555305552803 2 [(2, 1), (3, 2), (23201, 1), (6652144490426192251124958222060723689, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6652144490426192251124958222060723689 | norm_num)

theorem pr111122211112112222221212112111222212222112121 : Nat.Prime 111122211112112222221212112111222212222112121 :=
  pratt 111122211112112222221212112111222212222112121 3 [(2, 3), (5, 1), (2778055277802805555530302802780555305552803, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2778055277802805555530302802780555305552803 | norm_num)

theorem pr27218567 : Nat.Prime 27218567 :=
  pratt 27218567 5 [(2, 1), (61, 1), (223103, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr816557011 : Nat.Prime 816557011 :=
  pratt 816557011 3 [(2, 1), (3, 1), (5, 1), (27218567, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr27218567 | norm_num)

theorem pr492954502541 : Nat.Prime 492954502541 :=
  pratt 492954502541 2 [(2, 2), (5, 1), (59, 1), (1867, 1), (223759, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21131711 : Nat.Prime 21131711 :=
  pratt 21131711 17 [(2, 1), (5, 1), (23, 1), (79, 1), (1163, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1286033668039 : Nat.Prime 1286033668039 :=
  pratt 1286033668039 15 [(2, 1), (3, 3), (7, 2), (23, 1), (21131711, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr21131711 | norm_num)

theorem pr632728564675189 : Nat.Prime 632728564675189 :=
  pratt 632728564675189 2 [(2, 2), (3, 1), (41, 1), (1286033668039, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1286033668039 | norm_num)

theorem pr2222211212212221111111121221221221222122222221 : Nat.Prime 2222211212212221111111121221221221222122222221 :=
  pratt 2222211212212221111111121221221221222122222221 2 [(2, 2), (5, 1), (97, 1), (967, 1), (4651, 1), (816557011, 1), (492954502541, 1), (632728564675189, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr816557011 | exact pr492954502541 | exact pr632728564675189 | norm_num)

theorem pr87335449 : Nat.Prime 87335449 :=
  pratt 87335449 7 [(2, 3), (3, 1), (73, 1), (79, 1), (631, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8458069 : Nat.Prime 8458069 :=
  pratt 8458069 2 [(2, 2), (3, 1), (704839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr49921031 : Nat.Prime 49921031 :=
  pratt 49921031 43 [(2, 1), (5, 1), (67, 1), (74509, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr17971571161 : Nat.Prime 17971571161 :=
  pratt 17971571161 13 [(2, 3), (3, 2), (5, 1), (49921031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr49921031 | norm_num)

theorem pr14567971241960533 : Nat.Prime 14567971241960533 :=
  pratt 14567971241960533 5 [(2, 2), (3, 2), (11, 1), (23, 1), (89, 1), (17971571161, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr17971571161 | norm_num)

theorem pr1971470495272286134252433 : Nat.Prime 1971470495272286134252433 :=
  pratt 1971470495272286134252433 3 [(2, 4), (8458069, 1), (14567971241960533, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr8458069 | exact pr14567971241960533 | norm_num)

theorem pr2410509652528004815079747215563839 : Nat.Prime 2410509652528004815079747215563839 :=
  pratt 2410509652528004815079747215563839 7 [(2, 1), (7, 1), (87335449, 1), (1971470495272286134252433, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr87335449 | exact pr1971470495272286134252433 | norm_num)

theorem pr97538862579893186837386891330575181297 : Nat.Prime 97538862579893186837386891330575181297 :=
  pratt 97538862579893186837386891330575181297 5 [(2, 4), (3, 2), (281, 1), (2410509652528004815079747215563839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2410509652528004815079747215563839 | norm_num)

theorem pr12212122122211212111122221122112212111111211111 : Nat.Prime 12212122122211212111122221122112212111111211111 :=
  pratt 12212122122211212111122221122112212111111211111 3 [(2, 1), (3, 1), (5, 1), (7, 1), (101, 1), (5903, 1), (97538862579893186837386891330575181297, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr97538862579893186837386891330575181297 | norm_num)

theorem pr21940913 : Nat.Prime 21940913 :=
  pratt 21940913 3 [(2, 4), (7, 1), (227, 1), (863, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr145372531 : Nat.Prime 145372531 :=
  pratt 145372531 12 [(2, 1), (3, 1), (5, 1), (271, 1), (17881, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9186696131 : Nat.Prime 9186696131 :=
  pratt 9186696131 2 [(2, 1), (5, 1), (17, 1), (127, 1), (607, 1), (701, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr50109743596317243441419 : Nat.Prime 50109743596317243441419 :=
  pratt 50109743596317243441419 2 [(2, 1), (17, 1), (137, 1), (619, 1), (1891789, 1), (9186696131, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr9186696131 | norm_num)

theorem pr122122122121112222121112112221221111212112111221 : Nat.Prime 122122122121112222121112112221221111212112111221 :=
  pratt 122122122121112222121112112221221111212112111221 3 [(2, 2), (5, 1), (2293, 1), (16661, 1), (21940913, 1), (145372531, 1), (50109743596317243441419, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr21940913 | exact pr145372531 | exact pr50109743596317243441419 | norm_num)

theorem pr4356468059071 : Nat.Prime 4356468059071 :=
  pratt 4356468059071 3 [(2, 1), (3, 1), (5, 1), (291439, 1), (498271, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr42711124201 : Nat.Prime 42711124201 :=
  pratt 42711124201 13 [(2, 3), (3, 1), (5, 2), (23, 1), (31, 1), (99839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr214643387916151069 : Nat.Prime 214643387916151069 :=
  pratt 214643387916151069 6 [(2, 2), (3, 1), (7, 1), (29, 1), (2063, 1), (42711124201, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr42711124201 | norm_num)

theorem pr858573551664604277 : Nat.Prime 858573551664604277 :=
  pratt 858573551664604277 2 [(2, 2), (214643387916151069, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr214643387916151069 | norm_num)

theorem pr592317873263687186242423 : Nat.Prime 592317873263687186242423 :=
  pratt 592317873263687186242423 5 [(2, 1), (3, 2), (38327, 1), (858573551664604277, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr858573551664604277 | norm_num)

theorem pr970235624779484323043342604504303556409 : Nat.Prime 970235624779484323043342604504303556409 :=
  pratt 970235624779484323043342604504303556409 3 [(2, 3), (47, 1), (4356468059071, 1), (592317873263687186242423, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4356468059071 | exact pr592317873263687186242423 | norm_num)

theorem pr2211211212212222221111222111221221111212212122221 : Nat.Prime 2211211212212222221111222111221221111212212122221 :=
  pratt 2211211212212222221111222111221221111212212122221 10 [(2, 2), (3, 1), (5, 1), (7, 1), (43, 1), (53, 1), (2381, 1), (970235624779484323043342604504303556409, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr970235624779484323043342604504303556409 | norm_num)

theorem pr80450792449 : Nat.Prime 80450792449 :=
  pratt 80450792449 7 [(2, 10), (3, 1), (13, 2), (83, 1), (1867, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2079481 : Nat.Prime 2079481 :=
  pratt 2079481 17 [(2, 3), (3, 1), (5, 1), (13, 1), (31, 1), (43, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr291959132401 : Nat.Prime 291959132401 :=
  pratt 291959132401 11 [(2, 4), (3, 3), (5, 2), (13, 1), (2079481, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2079481 | norm_num)

theorem pr76272288756006929654928714761 : Nat.Prime 76272288756006929654928714761 :=
  pratt 76272288756006929654928714761 3 [(2, 3), (5, 1), (81181, 1), (80450792449, 1), (291959132401, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr80450792449 | exact pr291959132401 | norm_num)

theorem pr22111222221111221212111122122221211121122121121111 : Nat.Prime 22111222221111221212111122122221211121122121121111 :=
  pratt 22111222221111221212111122122221211121122121121111 3 [(2, 1), (3, 2), (5, 1), (11, 1), (2203, 1), (8017, 1), (32413, 1), (511523, 1), (76272288756006929654928714761, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr76272288756006929654928714761 | norm_num)

theorem pr6294933705407 : Nat.Prime 6294933705407 :=
  pratt 6294933705407 5 [(2, 1), (449, 1), (941, 1), (1489, 1), (5003, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr155812523 : Nat.Prime 155812523 :=
  pratt 155812523 2 [(2, 1), (1601, 1), (48661, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr128665099 : Nat.Prime 128665099 :=
  pratt 128665099 3 [(2, 1), (3, 5), (264743, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr3602622773 : Nat.Prime 3602622773 :=
  pratt 3602622773 2 [(2, 2), (7, 1), (128665099, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr128665099 | norm_num)

theorem pr117258341 : Nat.Prime 117258341 :=
  pratt 117258341 2 [(2, 2), (5, 1), (197, 1), (29761, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11959487573609104160117314002499295221147073 : Nat.Prime 11959487573609104160117314002499295221147073 :=
  pratt 11959487573609104160117314002499295221147073 3 [(2, 6), (11, 1), (41, 1), (117258341, 1), (155812523, 1), (3602622773, 1), (6294933705407, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr117258341 | exact pr155812523 | exact pr3602622773 | exact pr6294933705407 | norm_num)

theorem pr111212112111121212222222111121221121212112112122111 : Nat.Prime 111212112111121212222222111121221121212112112122111 :=
  pratt 111212112111121212222222111121221121212112112122111 7 [(2, 1), (3, 3), (5, 1), (11, 1), (31, 1), (101, 1), (11959487573609104160117314002499295221147073, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr11959487573609104160117314002499295221147073 | norm_num)

theorem pr69220556521 : Nat.Prime 69220556521 :=
  pratt 69220556521 11 [(2, 3), (3, 1), (5, 1), (18773, 1), (30727, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr25217537 : Nat.Prime 25217537 :=
  pratt 25217537 3 [(2, 9), (49253, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr13466164759 : Nat.Prime 13466164759 :=
  pratt 13466164759 3 [(2, 1), (3, 1), (89, 1), (25217537, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr25217537 | norm_num)

theorem pr24077203 : Nat.Prime 24077203 :=
  pratt 24077203 2 [(2, 1), (3, 1), (17, 1), (137, 1), (1723, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12283900623082321940834201 : Nat.Prime 12283900623082321940834201 :=
  pratt 12283900623082321940834201 6 [(2, 3), (5, 2), (467, 1), (1103, 1), (30223, 1), (163859, 1), (24077203, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr24077203 | norm_num)

theorem pr2221121212122212222221221121121112111112121211221221 : Nat.Prime 2221121212122212222221221121121112111112121211221221 :=
  pratt 2221121212122212222221221121121112111112121211221221 6 [(2, 2), (3, 1), (5, 1), (53, 1), (61, 1), (13466164759, 1), (69220556521, 1), (12283900623082321940834201, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr13466164759 | exact pr69220556521 | exact pr12283900623082321940834201 | norm_num)

theorem pr35343593 : Nat.Prime 35343593 :=
  pratt 35343593 3 [(2, 3), (43, 1), (127, 1), (809, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3948163 : Nat.Prime 3948163 :=
  pratt 3948163 5 [(2, 1), (3, 1), (19, 1), (59, 1), (587, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr31022137 : Nat.Prime 31022137 :=
  pratt 31022137 5 [(2, 3), (3, 3), (19, 1), (7559, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21931817 : Nat.Prime 21931817 :=
  pratt 21931817 3 [(2, 3), (1063, 1), (2579, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr126195675019 : Nat.Prime 126195675019 :=
  pratt 126195675019 2 [(2, 1), (3, 1), (7, 1), (137, 1), (21931817, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr21931817 | norm_num)

theorem pr2299509738121256345144041259 : Nat.Prime 2299509738121256345144041259 :=
  pratt 2299509738121256345144041259 6 [(2, 1), (17, 1), (89, 1), (389, 1), (499, 1), (31022137, 1), (126195675019, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr31022137 | exact pr126195675019 | norm_num)

theorem pr10479242269936649348970756039735511252927909 : Nat.Prime 10479242269936649348970756039735511252927909 :=
  pratt 10479242269936649348970756039735511252927909 10 [(2, 2), (3, 1), (7, 1), (47, 1), (292363, 1), (3948163, 1), (2299509738121256345144041259, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3948163 | exact pr2299509738121256345144041259 | norm_num)

theorem pr11111222212111112111212121111121112121112122221111111 : Nat.Prime 11111222212111112111212121111121112121112122221111111 :=
  pratt 11111222212111112111212121111121112121112122221111111 6 [(2, 1), (3, 1), (5, 1), (35343593, 1), (10479242269936649348970756039735511252927909, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr35343593 | exact pr10479242269936649348970756039735511252927909 | norm_num)

theorem pr2367151 : Nat.Prime 2367151 :=
  pratt 2367151 12 [(2, 1), (3, 1), (5, 2), (43, 1), (367, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1250344729 : Nat.Prime 1250344729 :=
  pratt 1250344729 11 [(2, 3), (3, 3), (1009, 1), (5737, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12503447291 : Nat.Prime 12503447291 :=
  pratt 12503447291 2 [(2, 1), (5, 1), (1250344729, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1250344729 | norm_num)

theorem pr750206837461 : Nat.Prime 750206837461 :=
  pratt 750206837461 2 [(2, 2), (3, 1), (5, 1), (12503447291, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr12503447291 | norm_num)

theorem pr7564357 : Nat.Prime 7564357 :=
  pratt 7564357 2 [(2, 2), (3, 2), (19, 1), (11059, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr99030519467611 : Nat.Prime 99030519467611 :=
  pratt 99030519467611 10 [(2, 1), (3, 1), (5, 1), (181, 1), (2411, 1), (7564357, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr7564357 | norm_num)

theorem pr6396160287430249531532319153515384771 : Nat.Prime 6396160287430249531532319153515384771 :=
  pratt 6396160287430249531532319153515384771 2 [(2, 1), (5, 1), (3637, 1), (2367151, 1), (750206837461, 1), (99030519467611, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2367151 | exact pr750206837461 | exact pr99030519467611 | norm_num)

theorem pr211212221111221121112122121221121111112112222212212211 : Nat.Prime 211212221111221121112122121221121111112112222212212211 :=
  pratt 211212221111221121112122121221121111112112222212212211 10 [(2, 1), (3, 1), (5, 1), (11, 1), (673, 1), (1171, 1), (1601, 1), (79309, 1), (6396160287430249531532319153515384771, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr6396160287430249531532319153515384771 | norm_num)

theorem pr11151709 : Nat.Prime 11151709 :=
  pratt 11151709 2 [(2, 2), (3, 1), (19, 1), (59, 1), (829, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr118230418819 : Nat.Prime 118230418819 :=
  pratt 118230418819 3 [(2, 1), (3, 2), (19, 1), (31, 1), (11151709, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr11151709 | norm_num)

theorem pr5076814184087861 : Nat.Prime 5076814184087861 :=
  pratt 5076814184087861 2 [(2, 2), (5, 1), (19, 1), (113, 1), (118230418819, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr118230418819 | norm_num)

theorem pr96004943 : Nat.Prime 96004943 :=
  pratt 96004943 5 [(2, 1), (11, 1), (53, 1), (137, 1), (601, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4437924495119 : Nat.Prime 4437924495119 :=
  pratt 4437924495119 11 [(2, 1), (29, 1), (797, 1), (96004943, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr96004943 | norm_num)

theorem pr5949067 : Nat.Prime 5949067 :=
  pratt 5949067 2 [(2, 1), (3, 1), (991511, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4997216281 : Nat.Prime 4997216281 :=
  pratt 4997216281 13 [(2, 3), (3, 1), (5, 1), (7, 1), (5949067, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5949067 | norm_num)

theorem pr139922055869 : Nat.Prime 139922055869 :=
  pratt 139922055869 2 [(2, 2), (7, 1), (4997216281, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4997216281 | norm_num)

theorem pr13124684940721519481540894897 : Nat.Prime 13124684940721519481540894897 :=
  pratt 13124684940721519481540894897 3 [(2, 4), (1321, 1), (139922055869, 1), (4437924495119, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr139922055869 | exact pr4437924495119 | norm_num)

theorem pr2221221222112222122121111211212111122121212222222212221 : Nat.Prime 2221221222112222122121111211212111122121212222222212221 :=
  pratt 2221221222112222122121111211212111122121212222222212221 6 [(2, 2), (3, 1), (5, 1), (37, 1), (461, 1), (32573, 1), (5076814184087861, 1), (13124684940721519481540894897, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5076814184087861 | exact pr13124684940721519481540894897 | norm_num)

theorem pr527912401 : Nat.Prime 527912401 :=
  pratt 527912401 17 [(2, 4), (3, 1), (5, 2), (89, 1), (4943, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr172849219 : Nat.Prime 172849219 :=
  pratt 172849219 7 [(2, 1), (3, 1), (53, 1), (543551, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr30321461 : Nat.Prime 30321461 :=
  pratt 30321461 3 [(2, 2), (5, 1), (13, 1), (139, 1), (839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1879930583 : Nat.Prime 1879930583 :=
  pratt 1879930583 5 [(2, 1), (31, 1), (30321461, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr30321461 | norm_num)

theorem pr1528750152841 : Nat.Prime 1528750152841 :=
  pratt 1528750152841 26 [(2, 3), (3, 1), (5, 1), (19, 1), (109, 1), (157, 1), (39181, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr458625045852301 : Nat.Prime 458625045852301 :=
  pratt 458625045852301 2 [(2, 2), (3, 1), (5, 2), (1528750152841, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1528750152841 | norm_num)

theorem pr18904524390031847221 : Nat.Prime 18904524390031847221 :=
  pratt 18904524390031847221 10 [(2, 2), (3, 2), (5, 1), (229, 1), (458625045852301, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr458625045852301 | norm_num)

theorem pr22222211222121221221122212211122211121112121112112112221 : Nat.Prime 22222211222121221221122212211122211121112121112112112221 :=
  pratt 22222211222121221221122212211122211121112121112112112221 2 [(2, 2), (5, 1), (2441, 1), (140363, 1), (172849219, 1), (527912401, 1), (1879930583, 1), (18904524390031847221, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr172849219 | exact pr527912401 | exact pr1879930583 | exact pr18904524390031847221 | norm_num)

theorem pr371697127 : Nat.Prime 371697127 :=
  pratt 371697127 3 [(2, 1), (3, 1), (1163, 1), (53267, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4350948297330757 : Nat.Prime 4350948297330757 :=
  pratt 4350948297330757 2 [(2, 2), (3, 1), (11, 1), (71, 1), (1249, 1), (371697127, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr371697127 | norm_num)

theorem pr34518044178290779 : Nat.Prime 34518044178290779 :=
  pratt 34518044178290779 2 [(2, 1), (3, 1), (7, 1), (19, 1), (199, 1), (691, 1), (3761, 1), (83639, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13415065441 : Nat.Prime 13415065441 :=
  pratt 13415065441 11 [(2, 5), (3, 1), (5, 1), (7, 1), (1163, 1), (3433, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr378304845436201 : Nat.Prime 378304845436201 :=
  pratt 378304845436201 11 [(2, 3), (3, 1), (5, 2), (47, 1), (13415065441, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13415065441 | norm_num)

theorem pr11674158970659656307406150754977627 : Nat.Prime 11674158970659656307406150754977627 :=
  pratt 11674158970659656307406150754977627 2 [(2, 1), (3, 1), (149, 1), (378304845436201, 1), (34518044178290779, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr378304845436201 | exact pr34518044178290779 | norm_num)

theorem pr696527020825437733925080578644985137329 : Nat.Prime 696527020825437733925080578644985137329 :=
  pratt 696527020825437733925080578644985137329 38 [(2, 4), (3, 1), (11, 1), (113, 1), (11674158970659656307406150754977627, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr11674158970659656307406150754977627 | norm_num)

theorem pr121222122212212121221121111112121221112112121111221122121 : Nat.Prime 121222122212212121221121111112121221112112121111221122121 :=
  pratt 121222122212212121221121111112121221112112121111221122121 3 [(2, 3), (5, 1), (4350948297330757, 1), (696527020825437733925080578644985137329, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4350948297330757 | exact pr696527020825437733925080578644985137329 | norm_num)

theorem pr7175687 : Nat.Prime 7175687 :=
  pratt 7175687 5 [(2, 1), (7, 1), (71, 1), (7219, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10148115851 : Nat.Prime 10148115851 :=
  pratt 10148115851 2 [(2, 1), (5, 2), (12251, 1), (16567, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr60888695107 : Nat.Prime 60888695107 :=
  pratt 60888695107 5 [(2, 1), (3, 1), (10148115851, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr10148115851 | norm_num)

theorem pr1398475073 : Nat.Prime 1398475073 :=
  pratt 1398475073 3 [(2, 6), (23, 1), (71, 1), (13381, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr25904611 : Nat.Prime 25904611 :=
  pratt 25904611 2 [(2, 1), (3, 4), (5, 1), (31981, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr19919083 : Nat.Prime 19919083 :=
  pratt 19919083 5 [(2, 1), (3, 1), (499, 1), (6653, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr580854741948904957249 : Nat.Prime 580854741948904957249 :=
  pratt 580854741948904957249 19 [(2, 6), (3, 1), (11, 1), (13, 1), (41, 1), (19919083, 1), (25904611, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr19919083 | exact pr25904611 | norm_num)

theorem pr2212112122121122121112112121121222111112121212111122111121 : Nat.Prime 2212112122121122121112112121121222111112121212111122111121 :=
  pratt 2212112122121122121112112121121222111112121212111122111121 13 [(2, 4), (3, 2), (5, 1), (7, 1), (211, 1), (5861, 1), (7175687, 1), (1398475073, 1), (60888695107, 1), (580854741948904957249, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr7175687 | exact pr1398475073 | exact pr60888695107 | exact pr580854741948904957249 | norm_num)

theorem pr856497849253 : Nat.Prime 856497849253 :=
  pratt 856497849253 2 [(2, 2), (3, 1), (23, 1), (599, 1), (1213, 1), (4271, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2919403297 : Nat.Prime 2919403297 :=
  pratt 2919403297 10 [(2, 5), (3, 4), (1126313, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2863280688018473 : Nat.Prime 2863280688018473 :=
  pratt 2863280688018473 3 [(2, 3), (122597, 1), (2919403297, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2919403297 | norm_num)

theorem pr5726561376036947 : Nat.Prime 5726561376036947 :=
  pratt 5726561376036947 2 [(2, 1), (2863280688018473, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2863280688018473 | norm_num)

theorem pr2566757 : Nat.Prime 2566757 :=
  pratt 2566757 3 [(2, 2), (43, 1), (14923, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr6021611923 : Nat.Prime 6021611923 :=
  pratt 6021611923 2 [(2, 1), (3, 1), (17, 1), (23, 1), (2566757, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2566757 | norm_num)

theorem pr158584717839539930413 : Nat.Prime 158584717839539930413 :=
  pratt 158584717839539930413 2 [(2, 2), (3, 1), (9661, 1), (227167, 1), (6021611923, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6021611923 | norm_num)

theorem pr5817204619790003727409667 : Nat.Prime 5817204619790003727409667 :=
  pratt 5817204619790003727409667 2 [(2, 1), (18341, 1), (158584717839539930413, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr158584717839539930413 | norm_num)

theorem pr21121211222111122221112111111211212122222222222211112211221 : Nat.Prime 21121211222111122221112111111211212122222222222211112211221 :=
  pratt 21121211222111122221112111111211212122222222222211112211221 2 [(2, 2), (5, 1), (37013, 1), (856497849253, 1), (5726561376036947, 1), (5817204619790003727409667, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr856497849253 | exact pr5726561376036947 | exact pr5817204619790003727409667 | norm_num)

theorem pr1832081057 : Nat.Prime 1832081057 :=
  pratt 1832081057 3 [(2, 5), (13, 1), (47, 1), (93703, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1145776417 : Nat.Prime 1145776417 :=
  pratt 1145776417 13 [(2, 5), (3, 1), (71, 1), (97, 1), (1733, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2479460166389 : Nat.Prime 2479460166389 :=
  pratt 2479460166389 2 [(2, 2), (541, 1), (1145776417, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1145776417 | norm_num)

theorem pr153726530316119 : Nat.Prime 153726530316119 :=
  pratt 153726530316119 13 [(2, 1), (31, 1), (2479460166389, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2479460166389 | norm_num)

theorem pr4996279 : Nat.Prime 4996279 :=
  pratt 4996279 3 [(2, 1), (3, 2), (7, 1), (19, 1), (2087, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr109918139 : Nat.Prime 109918139 :=
  pratt 109918139 2 [(2, 1), (11, 1), (4996279, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4996279 | norm_num)

theorem pr355434371978293 : Nat.Prime 355434371978293 :=
  pratt 355434371978293 2 [(2, 2), (3, 3), (79, 1), (379, 1), (109918139, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr109918139 | norm_num)

theorem pr37293274730645540123258243 : Nat.Prime 37293274730645540123258243 :=
  pratt 37293274730645540123258243 5 [(2, 1), (61, 1), (97, 1), (1693, 1), (5237, 1), (355434371978293, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr355434371978293 | norm_num)

theorem pr9768973601309363383122843928422850532234569 : Nat.Prime 9768973601309363383122843928422850532234569 :=
  pratt 9768973601309363383122843928422850532234569 13 [(2, 3), (3, 1), (71, 1), (153726530316119, 1), (37293274730645540123258243, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr153726530316119 | exact pr37293274730645540123258243 | norm_num)

theorem pr56210674101934076906488843964145081962477710027 : Nat.Prime 56210674101934076906488843964145081962477710027 :=
  pratt 56210674101934076906488843964145081962477710027 3 [(2, 1), (3, 1), (7, 1), (137, 1), (9768973601309363383122843928422850532234569, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr9768973601309363383122843928422850532234569 | norm_num)

theorem pr111221112121222222112212121121222111212221221111222111222121 : Nat.Prime 111221112121222222112212121121222111212221221111222111222121 :=
  pratt 111221112121222222112212121121222111212221221111222111222121 7 [(2, 3), (3, 3), (5, 1), (1832081057, 1), (56210674101934076906488843964145081962477710027, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1832081057 | exact pr56210674101934076906488843964145081962477710027 | norm_num)

theorem pr8152314551 : Nat.Prime 8152314551 :=
  pratt 8152314551 38 [(2, 1), (5, 2), (701, 1), (232591, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr63766709 : Nat.Prime 63766709 :=
  pratt 63766709 2 [(2, 2), (29, 1), (549713, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1530401017 : Nat.Prime 1530401017 :=
  pratt 1530401017 5 [(2, 3), (3, 1), (63766709, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr63766709 | norm_num)

theorem pr1062098305799 : Nat.Prime 1062098305799 :=
  pratt 1062098305799 11 [(2, 1), (347, 1), (1530401017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1530401017 | norm_num)

theorem pr2124196611599 : Nat.Prime 2124196611599 :=
  pratt 2124196611599 23 [(2, 1), (1062098305799, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr1062098305799 | norm_num)

theorem pr4248393223199 : Nat.Prime 4248393223199 :=
  pratt 4248393223199 11 [(2, 1), (2124196611599, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2124196611599 | norm_num)

theorem pr246168896925042857 : Nat.Prime 246168896925042857 :=
  pratt 246168896925042857 3 [(2, 3), (7243, 1), (4248393223199, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4248393223199 | norm_num)

theorem pr1477013381550257143 : Nat.Prime 1477013381550257143 :=
  pratt 1477013381550257143 3 [(2, 1), (3, 1), (246168896925042857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr246168896925042857 | norm_num)

theorem pr5517751 : Nat.Prime 5517751 :=
  pratt 5517751 3 [(2, 1), (3, 1), (5, 3), (7, 1), (1051, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr700908598140451 : Nat.Prime 700908598140451 :=
  pratt 700908598140451 7 [(2, 1), (3, 1), (5, 2), (7, 1), (311, 1), (389, 1), (5517751, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5517751 | norm_num)

theorem pr307258703984025785773 : Nat.Prime 307258703984025785773 :=
  pratt 307258703984025785773 2 [(2, 2), (3, 5), (11, 1), (41, 1), (700908598140451, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr700908598140451 | norm_num)

theorem pr2111112111121221221122112222112212211221222222222222221212211 : Nat.Prime 2111112111121221221122112222112212211221222222222222221212211 :=
  pratt 2111112111121221221122112222112212211221222222222222221212211 2 [(2, 1), (3, 1), (5, 1), (11, 1), (73, 1), (97, 1), (113, 1), (2161, 1), (8152314551, 1), (1477013381550257143, 1), (307258703984025785773, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr8152314551 | exact pr1477013381550257143 | exact pr307258703984025785773 | norm_num)

theorem pr22762661 : Nat.Prime 22762661 :=
  pratt 22762661 2 [(2, 2), (5, 1), (17, 1), (66949, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr239181558419 : Nat.Prime 239181558419 :=
  pratt 239181558419 2 [(2, 1), (11, 1), (13417, 1), (810307, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr65389439593 : Nat.Prime 65389439593 :=
  pratt 65389439593 5 [(2, 3), (3, 6), (281, 1), (39901, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7309449360905081619167 : Nat.Prime 7309449360905081619167 :=
  pratt 7309449360905081619167 7 [(2, 1), (7, 1), (77999, 1), (102367, 1), (65389439593, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr65389439593 | norm_num)

theorem pr745076253607029535142578493764801 : Nat.Prime 745076253607029535142578493764801 :=
  pratt 745076253607029535142578493764801 13 [(2, 6), (3, 3), (5, 2), (7, 1), (337081, 1), (7309449360905081619167, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr7309449360905081619167 | norm_num)

theorem pr11212121212112111112211222221121122221122122111212222111121211 : Nat.Prime 11212121212112111112211222221121122221122122111212222111121211 :=
  pratt 11212121212112111112211222221121122221122122111212222111121211 2 [(2, 1), (3, 3), (5, 1), (67, 1), (152791, 1), (22762661, 1), (239181558419, 1), (745076253607029535142578493764801, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr22762661 | exact pr239181558419 | exact pr745076253607029535142578493764801 | norm_num)

theorem pr2292547 : Nat.Prime 2292547 :=
  pratt 2292547 2 [(2, 1), (3, 1), (181, 1), (2111, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11735411 : Nat.Prime 11735411 :=
  pratt 11735411 6 [(2, 1), (5, 1), (1173541, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr64075344061 : Nat.Prime 64075344061 :=
  pratt 64075344061 18 [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (11735411, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr11735411 | norm_num)

theorem pr116751458092559 : Nat.Prime 116751458092559 :=
  pratt 116751458092559 11 [(2, 1), (17, 1), (71, 1), (46807, 1), (1033271, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1777653907 : Nat.Prime 1777653907 :=
  pratt 1777653907 22 [(2, 1), (3, 1), (7, 1), (193, 1), (219301, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr668397869033 : Nat.Prime 668397869033 :=
  pratt 668397869033 3 [(2, 3), (47, 1), (1777653907, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1777653907 | norm_num)

theorem pr3950231405985031 : Nat.Prime 3950231405985031 :=
  pratt 3950231405985031 3 [(2, 1), (3, 1), (5, 1), (197, 1), (668397869033, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr668397869033 | norm_num)

theorem pr121112111221111121112122122122112112221112211122111221222121111 : Nat.Prime 121112111221111121112122122122112112221112211122111221222121111 :=
  pratt 121112111221111121112122122122112112221112211122111221222121111 7 [(2, 1), (5, 1), (293, 1), (4463, 1), (9161, 1), (14923, 1), (2292547, 1), (64075344061, 1), (116751458092559, 1), (3950231405985031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2292547 | exact pr64075344061 | exact pr116751458092559 | exact pr3950231405985031 | norm_num)

theorem pr82568411 : Nat.Prime 82568411 :=
  pratt 82568411 2 [(2, 1), (5, 1), (619, 1), (13339, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr495410467 : Nat.Prime 495410467 :=
  pratt 495410467 2 [(2, 1), (3, 1), (82568411, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr82568411 | norm_num)

theorem pr3420313864169 : Nat.Prime 3420313864169 :=
  pratt 3420313864169 3 [(2, 3), (863, 1), (495410467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr495410467 | norm_num)

theorem pr1398796591562137 : Nat.Prime 1398796591562137 :=
  pratt 1398796591562137 7 [(2, 3), (3, 3), (13, 1), (479, 1), (4463, 1), (233021, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr97185589588554154487 : Nat.Prime 97185589588554154487 :=
  pratt 97185589588554154487 5 [(2, 1), (34739, 1), (1398796591562137, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1398796591562137 | norm_num)

theorem pr12310097 : Nat.Prime 12310097 :=
  pratt 12310097 3 [(2, 4), (79, 1), (9739, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr294672528258310543774673 : Nat.Prime 294672528258310543774673 :=
  pratt 294672528258310543774673 3 [(2, 4), (43, 1), (2963, 1), (94837, 1), (123817, 1), (12310097, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr12310097 | norm_num)

theorem pr1111122222111121111222122122211111222211222222122222222212221111 : Nat.Prime 1111122222111121111222122122211111222211222222122222222212221111 :=
  pratt 1111122222111121111222122122211111222211222222122222222212221111 3 [(2, 1), (3, 2), (5, 1), (126041, 1), (3420313864169, 1), (97185589588554154487, 1), (294672528258310543774673, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3420313864169 | exact pr97185589588554154487 | exact pr294672528258310543774673 | norm_num)

theorem pr14199622627 : Nat.Prime 14199622627 :=
  pratt 14199622627 3 [(2, 1), (3, 1), (7, 1), (43, 1), (607, 1), (12953, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2376161 : Nat.Prime 2376161 :=
  pratt 2376161 3 [(2, 5), (5, 1), (14851, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr190350739651 : Nat.Prime 190350739651 :=
  pratt 190350739651 2 [(2, 1), (3, 1), (5, 2), (4817, 1), (263443, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr782485926712157473031 : Nat.Prime 782485926712157473031 :=
  pratt 782485926712157473031 7 [(2, 1), (5, 1), (173, 1), (2376161, 1), (190350739651, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2376161 | exact pr190350739651 | norm_num)

theorem pr9442759 : Nat.Prime 9442759 :=
  pratt 9442759 3 [(2, 1), (3, 1), (13, 1), (121061, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr634836575143 : Nat.Prime 634836575143 :=
  pratt 634836575143 3 [(2, 1), (3, 5), (7, 1), (11, 1), (197, 1), (86113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr107902958102293311667 : Nat.Prime 107902958102293311667 :=
  pratt 107902958102293311667 2 [(2, 1), (3, 2), (9442759, 1), (634836575143, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr9442759 | exact pr634836575143 | norm_num)

theorem pr1896505783408087478712849525472175900638178101123 : Nat.Prime 1896505783408087478712849525472175900638178101123 :=
  pratt 1896505783408087478712849525472175900638178101123 2 [(2, 1), (3, 4), (61, 1), (2273, 1), (107902958102293311667, 1), (782485926712157473031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr107902958102293311667 | exact pr782485926712157473031 | norm_num)

theorem pr12221221221222122211212212222111221121122221111211111221111112221 : Nat.Prime 12221221221222122211212212222111221121122221111211111221111112221 :=
  pratt 12221221221222122211212212222111221121122221111211111221111112221 2 [(2, 2), (5, 1), (22691, 1), (14199622627, 1), (1896505783408087478712849525472175900638178101123, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr14199622627 | exact pr1896505783408087478712849525472175900638178101123 | norm_num)

theorem pr1343660706191 : Nat.Prime 1343660706191 :=
  pratt 1343660706191 13 [(2, 1), (5, 1), (11, 1), (17, 1), (9491, 1), (75707, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8061964237147 : Nat.Prime 8061964237147 :=
  pratt 8061964237147 3 [(2, 1), (3, 1), (1343660706191, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1343660706191 | norm_num)

theorem pr21356609 : Nat.Prime 21356609 :=
  pratt 21356609 3 [(2, 6), (7, 1), (13, 1), (19, 1), (193, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr28321276574537693 : Nat.Prime 28321276574537693 :=
  pratt 28321276574537693 2 [(2, 2), (383, 1), (865609, 1), (21356609, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr21356609 | norm_num)

theorem pr30417051041053482283 : Nat.Prime 30417051041053482283 :=
  pratt 30417051041053482283 2 [(2, 1), (3, 1), (179, 1), (28321276574537693, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr28321276574537693 | norm_num)

theorem pr4793479296801767168727263684597 : Nat.Prime 4793479296801767168727263684597 :=
  pratt 4793479296801767168727263684597 2 [(2, 2), (73, 1), (743, 1), (726377, 1), (30417051041053482283, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr30417051041053482283 | norm_num)

theorem pr801881977644780422587709032741493743 : Nat.Prime 801881977644780422587709032741493743 :=
  pratt 801881977644780422587709032741493743 3 [(2, 1), (3, 1), (7, 2), (569, 1), (4793479296801767168727263684597, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4793479296801767168727263684597 | norm_num)

theorem pr43054521549033709950131679300808480685426486170390053017 : Nat.Prime 43054521549033709950131679300808480685426486170390053017 :=
  pratt 43054521549033709950131679300808480685426486170390053017 3 [(2, 3), (832487, 1), (8061964237147, 1), (801881977644780422587709032741493743, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr8061964237147 | exact pr801881977644780422587709032741493743 | norm_num)

theorem pr212221111211112122222212122211212121221111112122121221111111112111 : Nat.Prime 212221111211112122222212122211212121221111112122121221111111112111 :=
  pratt 212221111211112122222212122211212121221111112122121221111111112111 3 [(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (43, 1), (14753, 1), (43054521549033709950131679300808480685426486170390053017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr43054521549033709950131679300808480685426486170390053017 | norm_num)

theorem pr87012329 : Nat.Prime 87012329 :=
  pratt 87012329 3 [(2, 3), (13, 1), (836657, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr95330761 : Nat.Prime 95330761 :=
  pratt 95330761 13 [(2, 3), (3, 1), (5, 1), (7, 1), (113489, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr450498857412041 : Nat.Prime 450498857412041 :=
  pratt 450498857412041 12 [(2, 3), (5, 1), (31, 1), (37, 1), (103, 1), (95330761, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr95330761 | norm_num)

theorem pr2771203 : Nat.Prime 2771203 :=
  pratt 2771203 7 [(2, 1), (3, 1), (7, 1), (65981, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr29498747 : Nat.Prime 29498747 :=
  pratt 29498747 2 [(2, 1), (61, 1), (241793, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1332045419533 : Nat.Prime 1332045419533 :=
  pratt 1332045419533 2 [(2, 2), (3, 1), (53, 1), (71, 1), (29498747, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr29498747 | norm_num)

theorem pr5328181678133 : Nat.Prime 5328181678133 :=
  pratt 5328181678133 2 [(2, 2), (1332045419533, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr1332045419533 | norm_num)

theorem pr88613536130425022756013210237060173 : Nat.Prime 88613536130425022756013210237060173 :=
  pratt 88613536130425022756013210237060173 2 [(2, 2), (239, 1), (281, 1), (25969, 1), (860267, 1), (2771203, 1), (5328181678133, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2771203 | exact pr5328181678133 | norm_num)

theorem pr1111222222121122121222222112221122122121121122112211112222211121211 : Nat.Prime 1111222222121122121222222112221122122121121122112211112222211121211 :=
  pratt 1111222222121122121222222112221122122121121122112211112222211121211 2 [(2, 1), (3, 1), (5, 1), (11, 1), (969421, 1), (87012329, 1), (450498857412041, 1), (88613536130425022756013210237060173, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr87012329 | exact pr450498857412041 | exact pr88613536130425022756013210237060173 | norm_num)

theorem pr1453819303 : Nat.Prime 1453819303 :=
  pratt 1453819303 3 [(2, 1), (3, 2), (13, 1), (619, 1), (10037, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11125927 : Nat.Prime 11125927 :=
  pratt 11125927 3 [(2, 1), (3, 2), (7, 1), (88301, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5911951 : Nat.Prime 5911951 :=
  pratt 5911951 6 [(2, 1), (3, 1), (5, 2), (11, 1), (3583, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr291236083717 : Nat.Prime 291236083717 :=
  pratt 291236083717 2 [(2, 2), (3, 1), (102161, 1), (237563, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11200939779755821 : Nat.Prime 11200939779755821 :=
  pratt 11200939779755821 2 [(2, 2), (3, 1), (5, 1), (641, 1), (291236083717, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr291236083717 | norm_num)

theorem pr1857876667316461754528503451009 : Nat.Prime 1857876667316461754528503451009 :=
  pratt 1857876667316461754528503451009 3 [(2, 7), (11, 1), (17, 1), (83, 1), (677, 1), (123323, 1), (11200939779755821, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr11200939779755821 | norm_num)

theorem pr25173936527979034919575599519597105530370893759 : Nat.Prime 25173936527979034919575599519597105530370893759 :=
  pratt 25173936527979034919575599519597105530370893759 11 [(2, 1), (103, 1), (5911951, 1), (11125927, 1), (1857876667316461754528503451009, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5911951 | exact pr11125927 | exact pr1857876667316461754528503451009 | norm_num)

theorem pr22211221212112222212112112222221112221212111211212121212222211122221 : Nat.Prime 22211221212112222212112112222221112221212111211212121212222211122221 :=
  pratt 22211221212112222212112112222221112221212111211212121212222211122221 2 [(2, 2), (5, 1), (389, 1), (479, 1), (162853, 1), (1453819303, 1), (25173936527979034919575599519597105530370893759, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1453819303 | exact pr25173936527979034919575599519597105530370893759 | norm_num)

theorem pr16736113 : Nat.Prime 16736113 :=
  pratt 16736113 10 [(2, 4), (3, 3), (19, 1), (2039, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9507551489719 : Nat.Prime 9507551489719 :=
  pratt 9507551489719 3 [(2, 1), (3, 1), (73, 1), (1297, 1), (16736113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr16736113 | norm_num)

theorem pr3061431579689519 : Nat.Prime 3061431579689519 :=
  pratt 3061431579689519 7 [(2, 1), (7, 1), (23, 1), (9507551489719, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr9507551489719 | norm_num)

theorem pr23116831 : Nat.Prime 23116831 :=
  pratt 23116831 3 [(2, 1), (3, 1), (5, 1), (11, 1), (70051, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr63025557577 : Nat.Prime 63025557577 :=
  pratt 63025557577 10 [(2, 3), (3, 1), (37, 1), (3461, 1), (20507, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr14052377 : Nat.Prime 14052377 :=
  pratt 14052377 3 [(2, 3), (13, 1), (135119, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr295974718782238381 : Nat.Prime 295974718782238381 :=
  pratt 295974718782238381 6 [(2, 2), (3, 1), (5, 1), (14411, 1), (24359, 1), (14052377, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr14052377 | norm_num)

theorem pr1724882843216423300735029711392038189 : Nat.Prime 1724882843216423300735029711392038189 :=
  pratt 1724882843216423300735029711392038189 2 [(2, 2), (23116831, 1), (63025557577, 1), (295974718782238381, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr23116831 | exact pr63025557577 | exact pr295974718782238381 | norm_num)

theorem pr6088836436553974251594654881213894807171 : Nat.Prime 6088836436553974251594654881213894807171 :=
  pratt 6088836436553974251594654881213894807171 2 [(2, 1), (5, 1), (353, 1), (1724882843216423300735029711392038189, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1724882843216423300735029711392038189 | norm_num)

theorem pr25207782847333453401601871208225524501687941 : Nat.Prime 25207782847333453401601871208225524501687941 :=
  pratt 25207782847333453401601871208225524501687941 7 [(2, 2), (3, 2), (5, 1), (23, 1), (6088836436553974251594654881213894807171, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6088836436553974251594654881213894807171 | norm_num)

theorem pr112222222211122222122112112212112111221211121111111211112111222211211 : Nat.Prime 112222222211122222122112112212112111221211121111111211112111222211211 :=
  pratt 112222222211122222122112112212112111221211121111111211112111222211211 2 [(2, 1), (3, 2), (5, 1), (29, 1), (557159, 1), (3061431579689519, 1), (25207782847333453401601871208225524501687941, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3061431579689519 | exact pr25207782847333453401601871208225524501687941 | norm_num)

theorem pr4704589 : Nat.Prime 4704589 :=
  pratt 4704589 10 [(2, 2), (3, 3), (7, 3), (127, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4252948457 : Nat.Prime 4252948457 :=
  pratt 4252948457 3 [(2, 3), (113, 1), (4704589, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4704589 | norm_num)

theorem pr7694861 : Nat.Prime 7694861 :=
  pratt 7694861 3 [(2, 2), (5, 1), (29, 1), (13267, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr230845831 : Nat.Prime 230845831 :=
  pratt 230845831 6 [(2, 1), (3, 1), (5, 1), (7694861, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr7694861 | norm_num)

theorem pr136660731953 : Nat.Prime 136660731953 :=
  pratt 136660731953 3 [(2, 4), (37, 1), (230845831, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr230845831 | norm_num)

theorem pr13459447 : Nat.Prime 13459447 :=
  pratt 13459447 5 [(2, 1), (3, 4), (7, 1), (11, 1), (13, 1), (83, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr17116459506583 : Nat.Prime 17116459506583 :=
  pratt 17116459506583 5 [(2, 1), (3, 1), (181, 1), (1171, 1), (13459447, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13459447 | norm_num)

theorem pr507759535780938502601 : Nat.Prime 507759535780938502601 :=
  pratt 507759535780938502601 13 [(2, 3), (5, 2), (7, 1), (11, 1), (19, 1), (83, 1), (239, 1), (146953, 1), (595291, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr481372288225474690497831233 : Nat.Prime 481372288225474690497831233 :=
  pratt 481372288225474690497831233 3 [(2, 6), (14813, 1), (507759535780938502601, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr507759535780938502601 | norm_num)

theorem pr1222111211221212112211112222112111212122222111221222112222211111212111 : Nat.Prime 1222111211221212112211112222112111212122222111221222112222211111212111 :=
  pratt 1222111211221212112211112222112111212122222111221222112222211111212111 13 [(2, 1), (5, 1), (557, 1), (45817, 1), (4252948457, 1), (136660731953, 1), (17116459506583, 1), (481372288225474690497831233, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4252948457 | exact pr136660731953 | exact pr17116459506583 | exact pr481372288225474690497831233 | norm_num)

theorem pr3397627 : Nat.Prime 3397627 :=
  pratt 3397627 2 [(2, 1), (3, 5), (6991, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2319132947860829 : Nat.Prime 2319132947860829 :=
  pratt 2319132947860829 2 [(2, 2), (11, 1), (17, 1), (41, 1), (71, 1), (157, 1), (271, 1), (25033, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13992463 : Nat.Prime 13992463 :=
  pratt 13992463 5 [(2, 1), (3, 2), (11, 1), (17, 1), (4157, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2123782750522241 : Nat.Prime 2123782750522241 :=
  pratt 2123782750522241 6 [(2, 7), (5, 1), (237157, 1), (13992463, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr13992463 | norm_num)

theorem pr169685994201226011419 : Nat.Prime 169685994201226011419 :=
  pratt 169685994201226011419 2 [(2, 1), (7, 1), (13, 1), (439, 1), (2123782750522241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2123782750522241 | norm_num)

theorem pr368961492699273412257222383 : Nat.Prime 368961492699273412257222383 :=
  pratt 368961492699273412257222383 5 [(2, 1), (53, 1), (73, 1), (281, 1), (169685994201226011419, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr169685994201226011419 | norm_num)

theorem pr20557058527232717437323402291229 : Nat.Prime 20557058527232717437323402291229 :=
  pratt 20557058527232717437323402291229 6 [(2, 2), (3, 1), (4643, 1), (368961492699273412257222383, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr368961492699273412257222383 | norm_num)

theorem pr246684702326792609247880827494749 : Nat.Prime 246684702326792609247880827494749 :=
  pratt 246684702326792609247880827494749 6 [(2, 2), (3, 1), (20557058527232717437323402291229, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr20557058527232717437323402291229 | norm_num)

theorem pr137413246584116555055439536147674982961 : Nat.Prime 137413246584116555055439536147674982961 :=
  pratt 137413246584116555055439536147674982961 23 [(2, 4), (3, 1), (5, 1), (11, 1), (211, 1), (246684702326792609247880827494749, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr246684702326792609247880827494749 | norm_num)

theorem pr637359175251498434721935419636578941789971247948669339 : Nat.Prime 637359175251498434721935419636578941789971247948669339 :=
  pratt 637359175251498434721935419636578941789971247948669339 2 [(2, 1), (2319132947860829, 1), (137413246584116555055439536147674982961, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2319132947860829 | exact pr137413246584116555055439536147674982961 | norm_num)

theorem pr11121212121221121111121121211111211121121222121211211211122222222212221 : Nat.Prime 11121212121221121111121121211111211121121222121211211211122222222212221 :=
  pratt 11121212121221121111121121211111211121121222121211211211122222222212221 10 [(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (421643, 1), (3397627, 1), (637359175251498434721935419636578941789971247948669339, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3397627 | exact pr637359175251498434721935419636578941789971247948669339 | norm_num)

theorem pr1009428369661 : Nat.Prime 1009428369661 :=
  pratt 1009428369661 2 [(2, 2), (3, 2), (5, 1), (61, 1), (491, 1), (187237, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2128153 : Nat.Prime 2128153 :=
  pratt 2128153 10 [(2, 3), (3, 1), (13, 1), (19, 1), (359, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr455829367729891 : Nat.Prime 455829367729891 :=
  pratt 455829367729891 2 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (92723, 1), (2128153, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2128153 | norm_num)

theorem pr2842157 : Nat.Prime 2842157 :=
  pratt 2842157 3 [(2, 2), (23, 1), (30893, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr21491461 : Nat.Prime 21491461 :=
  pratt 21491461 2 [(2, 2), (3, 3), (5, 1), (39799, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr128948767 : Nat.Prime 128948767 :=
  pratt 128948767 3 [(2, 1), (3, 1), (21491461, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr21491461 | norm_num)

theorem pr25744621331551 : Nat.Prime 25744621331551 :=
  pratt 25744621331551 3 [(2, 1), (3, 1), (5, 2), (11, 3), (128948767, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr128948767 | norm_num)

theorem pr15261340779124013697853 : Nat.Prime 15261340779124013697853 :=
  pratt 15261340779124013697853 2 [(2, 2), (3, 1), (31, 1), (1593541, 1), (25744621331551, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr25744621331551 | norm_num)

theorem pr6272375462201069165028355856802157019 : Nat.Prime 6272375462201069165028355856802157019 :=
  pratt 6272375462201069165028355856802157019 6 [(2, 1), (13, 1), (281, 1), (19793, 1), (2842157, 1), (15261340779124013697853, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2842157 | exact pr15261340779124013697853 | norm_num)

theorem pr45071371683494034224074832262576799757280678389904700757 : Nat.Prime 45071371683494034224074832262576799757280678389904700757 :=
  pratt 45071371683494034224074832262576799757280678389904700757 2 [(2, 2), (7, 1), (563, 1), (455829367729891, 1), (6272375462201069165028355856802157019, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr455829367729891 | exact pr6272375462201069165028355856802157019 | norm_num)

theorem pr221112121211112111212222112122212222211122221111222222112211111112212221 : Nat.Prime 221112121211112111212222112122212222211122221111222222112211111112212221 :=
  pratt 221112121211112111212222112122212222211122221111222222112211111112212221 2 [(2, 2), (3, 5), (5, 1), (1009428369661, 1), (45071371683494034224074832262576799757280678389904700757, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1009428369661 | exact pr45071371683494034224074832262576799757280678389904700757 | norm_num)

theorem pr5048777 : Nat.Prime 5048777 :=
  pratt 5048777 3 [(2, 3), (23, 2), (1193, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr137175271091 : Nat.Prime 137175271091 :=
  pratt 137175271091 6 [(2, 1), (5, 1), (11, 1), (13, 1), (19, 1), (5048777, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5048777 | norm_num)

theorem pr274350542183 : Nat.Prime 274350542183 :=
  pratt 274350542183 5 [(2, 1), (137175271091, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr137175271091 | norm_num)

theorem pr548701084367 : Nat.Prime 548701084367 :=
  pratt 548701084367 5 [(2, 1), (274350542183, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr274350542183 | norm_num)

theorem pr3292206506203 : Nat.Prime 3292206506203 :=
  pratt 3292206506203 2 [(2, 1), (3, 1), (548701084367, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr548701084367 | norm_num)

theorem pr12940351576531 : Nat.Prime 12940351576531 :=
  pratt 12940351576531 12 [(2, 1), (3, 1), (5, 1), (7, 1), (241027, 1), (255659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr232926328377559 : Nat.Prime 232926328377559 :=
  pratt 232926328377559 6 [(2, 1), (3, 2), (12940351576531, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr12940351576531 | norm_num)

theorem pr64942307 : Nat.Prime 64942307 :=
  pratt 64942307 2 [(2, 1), (11, 1), (13, 2), (17467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1007644835413 : Nat.Prime 1007644835413 :=
  pratt 1007644835413 2 [(2, 2), (3, 2), (431, 1), (64942307, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr64942307 | norm_num)

theorem pr151767998115133196276687024893 : Nat.Prime 151767998115133196276687024893 :=
  pratt 151767998115133196276687024893 2 [(2, 2), (3, 3), (19, 1), (6199, 1), (98123, 1), (120671, 1), (1007644835413, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1007644835413 | norm_num)

theorem pr48647680397185787627311965521685610913960639754491337767699 : Nat.Prime 48647680397185787627311965521685610913960639754491337767699 :=
  pratt 48647680397185787627311965521685610913960639754491337767699 2 [(2, 1), (11, 1), (19, 1), (3292206506203, 1), (232926328377559, 1), (151767998115133196276687024893, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3292206506203 | exact pr232926328377559 | exact pr151767998115133196276687024893 | norm_num)

theorem pr28585469431979123462805002833276956175704008444954643605841691028101 : Nat.Prime 28585469431979123462805002833276956175704008444954643605841691028101 :=
  pratt 28585469431979123462805002833276956175704008444954643605841691028101 2 [(2, 2), (3, 2), (5, 2), (31, 1), (21061, 1), (48647680397185787627311965521685610913960639754491337767699, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr48647680397185787627311965521685610913960639754491337767699 | norm_num)

theorem pr1121122111122221222211212211121122221211111211211121122221111122122121221 : Nat.Prime 1121122111122221222211212211121122221211111211211121122221111122122121221 :=
  pratt 1121122111122221222211212211121122221211111211211121122221111122122121221 2 [(2, 2), (5, 1), (37, 1), (53, 1), (28585469431979123462805002833276956175704008444954643605841691028101, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr28585469431979123462805002833276956175704008444954643605841691028101 | norm_num)

theorem pr200859180293 : Nat.Prime 200859180293 :=
  pratt 200859180293 2 [(2, 2), (83, 1), (4049, 1), (149419, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr139373441 : Nat.Prime 139373441 :=
  pratt 139373441 3 [(2, 7), (5, 1), (217771, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr278746883 : Nat.Prime 278746883 :=
  pratt 278746883 2 [(2, 1), (139373441, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr139373441 | norm_num)

theorem pr114083851792943 : Nat.Prime 114083851792943 :=
  pratt 114083851792943 5 [(2, 1), (43, 1), (4759, 1), (278746883, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr278746883 | norm_num)

theorem pr30269230639 : Nat.Prime 30269230639 :=
  pratt 30269230639 3 [(2, 1), (3, 1), (19, 1), (23, 1), (41, 1), (271, 1), (1039, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr22220819923 : Nat.Prime 22220819923 :=
  pratt 22220819923 2 [(2, 1), (3, 1), (7, 1), (19, 1), (43, 1), (127, 1), (5099, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr8223917693 : Nat.Prime 8223917693 :=
  pratt 8223917693 2 [(2, 2), (19919, 1), (103217, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr184838978053033392620309887 : Nat.Prime 184838978053033392620309887 :=
  pratt 184838978053033392620309887 3 [(2, 1), (3, 3), (18731, 1), (8223917693, 1), (22220819923, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8223917693 | exact pr22220819923 | norm_num)

theorem pr165453378127406676115692697132841681894597 : Nat.Prime 165453378127406676115692697132841681894597 :=
  pratt 165453378127406676115692697132841681894597 2 [(2, 2), (7393, 1), (30269230639, 1), (184838978053033392620309887, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr30269230639 | exact pr184838978053033392620309887 | norm_num)

theorem pr11211112221212112221112122222112212112121221212111221122221211111222111121 : Nat.Prime 11211112221212112221112122222112212112121221212111221122221211111222111121 :=
  pratt 11211112221212112221112122222112212112121221212111221122221211111222111121 14 [(2, 4), (3, 3), (5, 1), (37, 2), (200859180293, 1), (114083851792943, 1), (165453378127406676115692697132841681894597, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr200859180293 | exact pr114083851792943 | exact pr165453378127406676115692697132841681894597 | norm_num)

theorem pr2120057 : Nat.Prime 2120057 :=
  pratt 2120057 3 [(2, 3), (265007, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr60994039891 : Nat.Prime 60994039891 :=
  pratt 60994039891 2 [(2, 1), (3, 1), (5, 1), (7, 1), (137, 1), (2120057, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2120057 | norm_num)

theorem pr1286110708543 : Nat.Prime 1286110708543 :=
  pratt 1286110708543 3 [(2, 1), (3, 4), (11, 1), (673, 1), (1072397, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4689532209073 : Nat.Prime 4689532209073 :=
  pratt 4689532209073 5 [(2, 4), (3, 1), (19, 1), (32027, 1), (160553, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1647593839 : Nat.Prime 1647593839 :=
  pratt 1647593839 3 [(2, 1), (3, 3), (11, 2), (252157, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1527281969 : Nat.Prime 1527281969 :=
  pratt 1527281969 3 [(2, 4), (1931, 1), (49433, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr672004066361 : Nat.Prime 672004066361 :=
  pratt 672004066361 3 [(2, 3), (5, 1), (11, 1), (1527281969, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr1527281969 | norm_num)

theorem pr32256195185329 : Nat.Prime 32256195185329 :=
  pratt 32256195185329 14 [(2, 4), (3, 1), (672004066361, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr672004066361 | norm_num)

theorem pr13996827214301528627379724471 : Nat.Prime 13996827214301528627379724471 :=
  pratt 13996827214301528627379724471 3 [(2, 1), (3, 1), (5, 1), (8779, 1), (1647593839, 1), (32256195185329, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr1647593839 | exact pr32256195185329 | norm_num)

theorem pr391911162000442801566632285189 : Nat.Prime 391911162000442801566632285189 :=
  pratt 391911162000442801566632285189 2 [(2, 2), (7, 1), (13996827214301528627379724471, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr13996827214301528627379724471 | norm_num)

theorem pr221221112211112221121221212112222121212122122122111212222212212222121221121 : Nat.Prime 221221112211112221121221212112222121212122122122111212222212212222121221121 :=
  pratt 221221112211112221121221212112222121212122122122111212222212212222121221121 13 [(2, 10), (3, 2), (5, 1), (7, 1), (67, 1), (71, 1), (60994039891, 1), (1286110708543, 1), (4689532209073, 1), (391911162000442801566632285189, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr60994039891 | exact pr1286110708543 | exact pr4689532209073 | exact pr391911162000442801566632285189 | norm_num)

theorem pr42986171 : Nat.Prime 42986171 :=
  pratt 42986171 7 [(2, 1), (5, 1), (19, 1), (233, 1), (971, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr85972343 : Nat.Prime 85972343 :=
  pratt 85972343 5 [(2, 1), (42986171, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr42986171 | norm_num)

theorem pr171944687 : Nat.Prime 171944687 :=
  pratt 171944687 5 [(2, 1), (85972343, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr85972343 | norm_num)

theorem pr192234160067 : Nat.Prime 192234160067 :=
  pratt 192234160067 2 [(2, 1), (13, 1), (43, 1), (171944687, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr171944687 | norm_num)

theorem pr7196818270731530591 : Nat.Prime 7196818270731530591 :=
  pratt 7196818270731530591 13 [(2, 1), (5, 1), (31, 1), (120767, 1), (192234160067, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr192234160067 | norm_num)

theorem pr4188991 : Nat.Prime 4188991 :=
  pratt 4188991 6 [(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (467, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3217145089 : Nat.Prime 3217145089 :=
  pratt 3217145089 23 [(2, 8), (3, 1), (4188991, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4188991 | norm_num)

theorem pr28591621 : Nat.Prime 28591621 :=
  pratt 28591621 2 [(2, 2), (3, 1), (5, 1), (17, 1), (28031, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr24474427577 : Nat.Prime 24474427577 :=
  pratt 24474427577 3 [(2, 3), (107, 1), (28591621, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr28591621 | norm_num)

theorem pr41114303 : Nat.Prime 41114303 :=
  pratt 41114303 5 [(2, 1), (251, 1), (81901, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr82228607 : Nat.Prime 82228607 :=
  pratt 82228607 5 [(2, 1), (41114303, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr41114303 | norm_num)

theorem pr91931582627 : Nat.Prime 91931582627 :=
  pratt 91931582627 2 [(2, 1), (13, 1), (43, 1), (82228607, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr82228607 | norm_num)

theorem pr1376983390958623777724749 : Nat.Prime 1376983390958623777724749 :=
  pratt 1376983390958623777724749 2 [(2, 2), (3, 2), (17, 1), (24474427577, 1), (91931582627, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr24474427577 | exact pr91931582627 | norm_num)

theorem pr387735900185447115955771135534214651642477 : Nat.Prime 387735900185447115955771135534214651642477 :=
  pratt 387735900185447115955771135534214651642477 2 [(2, 2), (521, 1), (41999, 1), (3217145089, 1), (1376983390958623777724749, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3217145089 | exact pr1376983390958623777724749 | norm_num)

theorem pr38890135675422453289691099241340339404238395736661 : Nat.Prime 38890135675422453289691099241340339404238395736661 :=
  pratt 38890135675422453289691099241340339404238395736661 2 [(2, 2), (5, 1), (197, 1), (25457, 1), (387735900185447115955771135534214651642477, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr387735900185447115955771135534214651642477 | norm_num)

theorem pr1121111112111112111221121112121121111121212221221122121222111121211122212111 : Nat.Prime 1121111112111112111221121112121121111121212221221122121222111121211122212111 :=
  pratt 1121111112111112111221121112121121111121212221221122121222111121211122212111 7 [(2, 1), (5, 1), (7, 1), (57223, 1), (7196818270731530591, 1), (38890135675422453289691099241340339404238395736661, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr7196818270731530591 | exact pr38890135675422453289691099241340339404238395736661 | norm_num)

theorem pr13245307 : Nat.Prime 13245307 :=
  pratt 13245307 2 [(2, 1), (3, 1), (83, 1), (26597, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7071934097 : Nat.Prime 7071934097 :=
  pratt 7071934097 3 [(2, 4), (277, 1), (1595653, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr131382539 : Nat.Prime 131382539 :=
  pratt 131382539 2 [(2, 1), (7, 1), (149, 1), (62983, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr830628255303145048591 : Nat.Prime 830628255303145048591 :=
  pratt 830628255303145048591 3 [(2, 1), (3, 2), (5, 1), (29, 1), (199, 1), (211, 1), (57689, 1), (131382539, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr131382539 | norm_num)

theorem pr2396851 : Nat.Prime 2396851 :=
  pratt 2396851 2 [(2, 1), (3, 1), (5, 2), (19, 1), (29, 2)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr449174681 : Nat.Prime 449174681 :=
  pratt 449174681 3 [(2, 3), (5, 1), (17, 1), (41, 1), (16111, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2269009 : Nat.Prime 2269009 :=
  pratt 2269009 11 [(2, 4), (3, 2), (7, 1), (2251, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr843826295029 : Nat.Prime 843826295029 :=
  pratt 843826295029 6 [(2, 2), (3, 1), (17, 1), (1823, 1), (2269009, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2269009 | norm_num)

theorem pr31116450094643354594375945053 : Nat.Prime 31116450094643354594375945053 :=
  pratt 31116450094643354594375945053 6 [(2, 2), (3, 2), (11, 1), (379, 1), (547, 1), (449174681, 1), (843826295029, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr449174681 | exact pr843826295029 | norm_num)

theorem pr3878237715341392993349998070363861357 : Nat.Prime 3878237715341392993349998070363861357 :=
  pratt 3878237715341392993349998070363861357 2 [(2, 2), (13, 1), (2396851, 1), (31116450094643354594375945053, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2396851 | exact pr31116450094643354594375945053 | norm_num)

theorem pr21122212111212212122111212222221112212112221211112121212111221121212212111111 : Nat.Prime 21122212111212212122111212222221112212112221211112121212111221121212212111111 :=
  pratt 21122212111212212122111212222221112212112221211112121212111221121212212111111 14 [(2, 1), (5, 1), (7, 1), (13245307, 1), (7071934097, 1), (830628255303145048591, 1), (3878237715341392993349998070363861357, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr13245307 | exact pr7071934097 | exact pr830628255303145048591 | exact pr3878237715341392993349998070363861357 | norm_num)

theorem pr50017123452797 : Nat.Prime 50017123452797 :=
  pratt 50017123452797 2 [(2, 2), (29, 1), (353203, 1), (1220777, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr14705034295122319 : Nat.Prime 14705034295122319 :=
  pratt 14705034295122319 3 [(2, 1), (3, 1), (7, 2), (50017123452797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr50017123452797 | norm_num)

theorem pr259423517 : Nat.Prime 259423517 :=
  pratt 259423517 2 [(2, 2), (11, 2), (535999, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr20235034327 : Nat.Prime 20235034327 :=
  pratt 20235034327 3 [(2, 1), (3, 1), (13, 1), (259423517, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr259423517 | norm_num)

theorem pr2438461 : Nat.Prime 2438461 :=
  pratt 2438461 2 [(2, 2), (3, 2), (5, 1), (19, 1), (23, 1), (31, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6359506289 : Nat.Prime 6359506289 :=
  pratt 6359506289 3 [(2, 4), (163, 1), (2438461, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2438461 | norm_num)

theorem pr740106908731 : Nat.Prime 740106908731 :=
  pratt 740106908731 3 [(2, 1), (3, 4), (5, 1), (7, 1), (263, 1), (496313, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr35504099 : Nat.Prime 35504099 :=
  pratt 35504099 2 [(2, 1), (7, 1), (107, 1), (137, 1), (173, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr28829328389 : Nat.Prime 28829328389 :=
  pratt 28829328389 3 [(2, 2), (7, 1), (29, 1), (35504099, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr35504099 | norm_num)

theorem pr406897140882347 : Nat.Prime 406897140882347 :=
  pratt 406897140882347 2 [(2, 1), (7057, 1), (28829328389, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr28829328389 | norm_num)

theorem pr1072580863365866693 : Nat.Prime 1072580863365866693 :=
  pratt 1072580863365866693 2 [(2, 2), (659, 1), (406897140882347, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr406897140882347 | norm_num)

theorem pr827849291405536290868285283525398083267625714858265897 : Nat.Prime 827849291405536290868285283525398083267625714858265897 :=
  pratt 827849291405536290868285283525398083267625714858265897 3 [(2, 3), (1013, 1), (6359506289, 1), (20235034327, 1), (740106908731, 1), (1072580863365866693, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr6359506289 | exact pr20235034327 | exact pr740106908731 | exact pr1072580863365866693 | norm_num)

theorem pr111211121111221112112222221122121222112111212211121121211221212112211121222211 : Nat.Prime 111211121111221112112222221122121222112111212211121121211221212112211121222211 :=
  pratt 111211121111221112112222221122121222112111212211121121211221212112211121222211 2 [(2, 1), (5, 1), (653, 1), (1399, 1), (14705034295122319, 1), (827849291405536290868285283525398083267625714858265897, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr14705034295122319 | exact pr827849291405536290868285283525398083267625714858265897 | norm_num)

theorem pr32136791 : Nat.Prime 32136791 :=
  pratt 32136791 7 [(2, 1), (5, 1), (7, 1), (19, 1), (73, 1), (331, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr109371959 : Nat.Prime 109371959 :=
  pratt 109371959 7 [(2, 1), (59, 1), (73, 1), (12697, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4410209057 : Nat.Prime 4410209057 :=
  pratt 4410209057 3 [(2, 5), (11, 1), (197, 1), (63599, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr77121337 : Nat.Prime 77121337 :=
  pratt 77121337 7 [(2, 3), (3, 1), (71, 1), (45259, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3701824177 : Nat.Prime 3701824177 :=
  pratt 3701824177 5 [(2, 4), (3, 1), (77121337, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr77121337 | norm_num)

theorem pr6387371755391483 : Nat.Prime 6387371755391483 :=
  pratt 6387371755391483 2 [(2, 1), (17, 1), (19, 1), (2671, 1), (3701824177, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3701824177 | norm_num)

theorem pr6369557 : Nat.Prime 6369557 :=
  pratt 6369557 2 [(2, 2), (67, 1), (23767, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr40467859357469 : Nat.Prime 40467859357469 :=
  pratt 40467859357469 2 [(2, 2), (271, 1), (5861, 1), (6369557, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6369557 | norm_num)

theorem pr9588049917565130171 : Nat.Prime 9588049917565130171 :=
  pratt 9588049917565130171 10 [(2, 1), (5, 1), (19, 1), (29, 1), (43, 1), (40467859357469, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr40467859357469 | norm_num)

theorem pr5033515223144681428620576269684324572399699 : Nat.Prime 5033515223144681428620576269684324572399699 :=
  pratt 5033515223144681428620576269684324572399699 2 [(2, 1), (3, 1), (211, 1), (64921, 1), (6387371755391483, 1), (9588049917565130171, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr6387371755391483 | exact pr9588049917565130171 | norm_num)

theorem pr266386253107920600694585973773452993121497657046486117 : Nat.Prime 266386253107920600694585973773452993121497657046486117 :=
  pratt 266386253107920600694585973773452993121497657046486117 2 [(2, 2), (3, 1), (4410209057, 1), (5033515223144681428620576269684324572399699, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4410209057 | exact pr5033515223144681428620576269684324572399699 | norm_num)

theorem pr2221121111122212212221221112111221211112212222222122211111211222112211211211121 : Nat.Prime 2221121111122212212221221112111221211112212222222122211111211222112211211211121 :=
  pratt 2221121111122212212221221112111221211112212222222122211111211222112211211211121 7 [(2, 4), (3, 2), (5, 1), (23, 1), (143249, 1), (32136791, 1), (109371959, 1), (266386253107920600694585973773452993121497657046486117, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr32136791 | exact pr109371959 | exact pr266386253107920600694585973773452993121497657046486117 | norm_num)

theorem pr515161926793 : Nat.Prime 515161926793 :=
  pratt 515161926793 7 [(2, 3), (3, 2), (79, 1), (577, 1), (156967, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12396653 : Nat.Prime 12396653 :=
  pratt 12396653 2 [(2, 2), (31, 1), (257, 1), (389, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr12434953 : Nat.Prime 12434953 :=
  pratt 12434953 7 [(2, 3), (3, 1), (518123, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4390733 : Nat.Prime 4390733 :=
  pratt 4390733 2 [(2, 2), (53, 1), (139, 1), (149, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1721613889 : Nat.Prime 1721613889 :=
  pratt 1721613889 13 [(2, 6), (3, 2), (83, 1), (36011, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr112087269901033993 : Nat.Prime 112087269901033993 :=
  pratt 112087269901033993 10 [(2, 3), (3, 2), (29, 1), (31181, 1), (1721613889, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1721613889 | norm_num)

theorem pr7777228578313810974110483833 : Nat.Prime 7777228578313810974110483833 :=
  pratt 7777228578313810974110483833 5 [(2, 3), (3, 2), (479, 1), (1229, 1), (1637, 1), (112087269901033993, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr112087269901033993 | norm_num)

theorem pr11883411490236245901526588360008816973 : Nat.Prime 11883411490236245901526588360008816973 :=
  pratt 11883411490236245901526588360008816973 2 [(2, 2), (3, 1), (29, 1), (4390733, 1), (7777228578313810974110483833, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4390733 | exact pr7777228578313810974110483833 | norm_num)

theorem pr158466584425885868528493609524083900250209956072616959607952957 : Nat.Prime 158466584425885868528493609524083900250209956072616959607952957 :=
  pratt 158466584425885868528493609524083900250209956072616959607952957 2 [(2, 2), (7, 1), (13, 1), (29, 1), (887, 1), (9239, 1), (12396653, 1), (12434953, 1), (11883411490236245901526588360008816973, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr12396653 | exact pr12434953 | exact pr11883411490236245901526588360008816973 | norm_num)

theorem pr22222122212222112212122121221122212111112221211212222212222111111212221111221211 : Nat.Prime 22222122212222112212122121221122212111112221211212222212222111111212221111221211 :=
  pratt 22222122212222112212122121221122212111112221211212222212222111111212221111221211 2 [(2, 1), (5, 1), (163, 1), (167, 1), (515161926793, 1), (158466584425885868528493609524083900250209956072616959607952957, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr515161926793 | exact pr158466584425885868528493609524083900250209956072616959607952957 | norm_num)

theorem pr390258270120049 : Nat.Prime 390258270120049 :=
  pratt 390258270120049 13 [(2, 4), (3, 1), (11, 1), (727, 1), (24907, 1), (40819, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr15610330804801961 : Nat.Prime 15610330804801961 :=
  pratt 15610330804801961 3 [(2, 3), (5, 1), (390258270120049, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr390258270120049 | norm_num)

theorem pr60323149 : Nat.Prime 60323149 :=
  pratt 60323149 7 [(2, 2), (3, 2), (31, 1), (191, 1), (283, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr21233748449 : Nat.Prime 21233748449 :=
  pratt 21233748449 3 [(2, 5), (11, 1), (60323149, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr60323149 | norm_num)

theorem pr42467496899 : Nat.Prime 42467496899 :=
  pratt 42467496899 2 [(2, 1), (21233748449, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr21233748449 | norm_num)

theorem pr191953085983481 : Nat.Prime 191953085983481 :=
  pratt 191953085983481 6 [(2, 3), (5, 1), (113, 1), (42467496899, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr42467496899 | norm_num)

theorem pr61920251 : Nat.Prime 61920251 :=
  pratt 61920251 2 [(2, 1), (5, 3), (7, 1), (41, 1), (863, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13611690097 : Nat.Prime 13611690097 :=
  pratt 13611690097 5 [(2, 4), (3, 1), (29, 1), (467, 1), (20939, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr26583503557217001848017 : Nat.Prime 26583503557217001848017 :=
  pratt 26583503557217001848017 7 [(2, 4), (3, 1), (25253, 1), (1611187, 1), (13611690097, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13611690097 | norm_num)

theorem pr145776337839205476227317063304185421107 : Nat.Prime 145776337839205476227317063304185421107 :=
  pratt 145776337839205476227317063304185421107 2 [(2, 1), (3, 3), (1640017, 1), (61920251, 1), (26583503557217001848017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr61920251 | exact pr26583503557217001848017 | norm_num)

theorem pr5036799224089077052530116257181405591215742501532024061 : Nat.Prime 5036799224089077052530116257181405591215742501532024061 :=
  pratt 5036799224089077052530116257181405591215742501532024061 2 [(2, 2), (3, 2), (5, 1), (191953085983481, 1), (145776337839205476227317063304185421107, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr191953085983481 | exact pr145776337839205476227317063304185421107 | norm_num)

theorem pr221221222222212122111212221222111222211212222222121221222221211111112222211121211 : Nat.Prime 221221222222212122111212221222111222211212222222121221222221211111112222211121211 :=
  pratt 221221222222212122111212221222111222211212222222121221222221211111112222211121211 2 [(2, 1), (3, 1), (5, 1), (2221, 1), (42227, 1), (15610330804801961, 1), (5036799224089077052530116257181405591215742501532024061, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr15610330804801961 | exact pr5036799224089077052530116257181405591215742501532024061 | norm_num)

theorem pr185679421 : Nat.Prime 185679421 :=
  pratt 185679421 6 [(2, 2), (3, 1), (5, 1), (829, 1), (3733, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1985867333 : Nat.Prime 1985867333 :=
  pratt 1985867333 2 [(2, 2), (3121, 1), (159073, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr17181113 : Nat.Prime 17181113 :=
  pratt 17181113 3 [(2, 3), (13, 1), (165203, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr34362227 : Nat.Prime 34362227 :=
  pratt 34362227 2 [(2, 1), (17181113, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr17181113 | norm_num)

theorem pr37111205161 : Nat.Prime 37111205161 :=
  pratt 37111205161 22 [(2, 3), (3, 3), (5, 1), (34362227, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr34362227 | norm_num)

theorem pr11865681907 : Nat.Prime 11865681907 :=
  pratt 11865681907 2 [(2, 1), (3, 1), (13, 1), (19, 1), (281, 1), (28493, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr14136653 : Nat.Prime 14136653 :=
  pratt 14136653 2 [(2, 2), (227, 1), (15569, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr121207800239570681317828274573359 : Nat.Prime 121207800239570681317828274573359 :=
  pratt 121207800239570681317828274573359 3 [(2, 1), (3, 4), (11, 1), (89, 1), (3347, 1), (125471, 1), (329779, 1), (390359, 1), (14136653, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr14136653 | norm_num)

theorem pr3727200962444669658986194644791761417578542040193186489577 : Nat.Prime 3727200962444669658986194644791761417578542040193186489577 :=
  pratt 3727200962444669658986194644791761417578542040193186489577 3 [(2, 3), (7, 1), (29, 1), (43, 1), (11865681907, 1), (37111205161, 1), (121207800239570681317828274573359, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr11865681907 | exact pr37111205161 | exact pr121207800239570681317828274573359 | norm_num)

theorem pr1221122222212112211122222221121222212221122212112212112121122121122122122122212111 : Nat.Prime 1221122222212112211122222221121222212221122212112212112121122121122122122122212111 :=
  pratt 1221122222212112211122222221121222212221122212112212112121122121122122122122212111 6 [(2, 1), (3, 1), (5, 1), (7, 1), (4231, 1), (185679421, 1), (1985867333, 1), (3727200962444669658986194644791761417578542040193186489577, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr185679421 | exact pr1985867333 | exact pr3727200962444669658986194644791761417578542040193186489577 | norm_num)

theorem pr255839071 : Nat.Prime 255839071 :=
  pratt 255839071 3 [(2, 1), (3, 1), (5, 1), (131, 1), (65099, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4080121504309 : Nat.Prime 4080121504309 :=
  pratt 4080121504309 2 [(2, 2), (3, 2), (443, 1), (255839071, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr255839071 | norm_num)

theorem pr258014862081511 : Nat.Prime 258014862081511 :=
  pratt 258014862081511 3 [(2, 1), (3, 1), (5, 1), (523, 1), (9133, 1), (1800563, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1075921974879900871 : Nat.Prime 1075921974879900871 :=
  pratt 1075921974879900871 3 [(2, 1), (3, 1), (5, 1), (139, 1), (258014862081511, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr258014862081511 | norm_num)

theorem pr978449729 : Nat.Prime 978449729 :=
  pratt 978449729 3 [(2, 6), (599, 1), (25523, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr297943944291137687 : Nat.Prime 297943944291137687 :=
  pratt 297943944291137687 5 [(2, 1), (43, 1), (263, 1), (13463, 1), (978449729, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr978449729 | norm_num)

theorem pr51718577 : Nat.Prime 51718577 :=
  pratt 51718577 3 [(2, 4), (7, 1), (13, 1), (35521, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2275617389 : Nat.Prime 2275617389 :=
  pratt 2275617389 2 [(2, 2), (11, 1), (51718577, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr51718577 | norm_num)

theorem pr43649191 : Nat.Prime 43649191 :=
  pratt 43649191 6 [(2, 1), (3, 2), (5, 1), (13, 1), (37307, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3142741753 : Nat.Prime 3142741753 :=
  pratt 3142741753 10 [(2, 3), (3, 2), (43649191, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr43649191 | norm_num)

theorem pr986931533952313722547 : Nat.Prime 986931533952313722547 :=
  pratt 986931533952313722547 2 [(2, 1), (3, 1), (23, 1), (2275617389, 1), (3142741753, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2275617389 | exact pr3142741753 | norm_num)

theorem pr11212221222111222111122112122122111211122111221111111111212211111221211211112211121 : Nat.Prime 11212221222111222111122112122122111211122111221111111111212211111221211211112211121 :=
  pratt 11212221222111222111122112122122111211122111221111111111212211111221211211112211121 7 [(2, 4), (3, 1), (5, 1), (61657, 1), (586979, 1), (4080121504309, 1), (297943944291137687, 1), (1075921974879900871, 1), (986931533952313722547, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4080121504309 | exact pr297943944291137687 | exact pr1075921974879900871 | exact pr986931533952313722547 | norm_num)

theorem pr4389257 : Nat.Prime 4389257 :=
  pratt 4389257 3 [(2, 3), (548657, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr114120683 : Nat.Prime 114120683 :=
  pratt 114120683 2 [(2, 1), (13, 1), (4389257, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr4389257 | norm_num)

theorem pr22639943 : Nat.Prime 22639943 :=
  pratt 22639943 5 [(2, 1), (13, 1), (863, 1), (1009, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr613361335757 : Nat.Prime 613361335757 :=
  pratt 613361335757 3 [(2, 2), (13, 1), (521, 1), (22639943, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr22639943 | norm_num)

theorem pr6527944301 : Nat.Prime 6527944301 :=
  pratt 6527944301 2 [(2, 2), (5, 2), (103, 1), (633781, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr29326397 : Nat.Prime 29326397 :=
  pratt 29326397 2 [(2, 2), (11, 1), (601, 1), (1109, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr22794235332221 : Nat.Prime 22794235332221 :=
  pratt 22794235332221 2 [(2, 2), (5, 1), (11, 1), (3533, 1), (29326397, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr29326397 | norm_num)

theorem pr315864551376476827853 : Nat.Prime 315864551376476827853 :=
  pratt 315864551376476827853 2 [(2, 2), (59, 1), (71, 1), (827, 1), (22794235332221, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr22794235332221 | norm_num)

theorem pr39831165629965931814228060550647863120599271 : Nat.Prime 39831165629965931814228060550647863120599271 :=
  pratt 39831165629965931814228060550647863120599271 14 [(2, 1), (5, 1), (11, 1), (310747, 1), (565127, 1), (6527944301, 1), (315864551376476827853, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr6527944301 | exact pr315864551376476827853 | norm_num)

theorem pr97738842469302553254233263800991894178412210325916861056120947903935534519 : Nat.Prime 97738842469302553254233263800991894178412210325916861056120947903935534519 :=
  pratt 97738842469302553254233263800991894178412210325916861056120947903935534519 13 [(2, 1), (19, 1), (67, 1), (229, 1), (60127, 1), (114120683, 1), (613361335757, 1), (39831165629965931814228060550647863120599271, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr114120683 | exact pr613361335757 | exact pr39831165629965931814228060550647863120599271 | norm_num)

theorem pr222122122221121122211222111212211211121122222122222222211122222112122121121212121121 : Nat.Prime 222122122221121122211222111212211211121122222122222222211122222112122121121212121121 :=
  pratt 222122122221121122211222111212211211121122222122222222211122222112122121121212121121 13 [(2, 5), (3, 1), (5, 1), (43, 1), (103, 1), (1069, 1), (97738842469302553254233263800991894178412210325916861056120947903935534519, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr97738842469302553254233263800991894178412210325916861056120947903935534519 | norm_num)

theorem pr918322441 : Nat.Prime 918322441 :=
  pratt 918322441 23 [(2, 3), (3, 1), (5, 1), (7, 1), (19, 1), (163, 1), (353, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr47752766933 : Nat.Prime 47752766933 :=
  pratt 47752766933 2 [(2, 2), (13, 1), (918322441, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr918322441 | norm_num)

theorem pr2907293 : Nat.Prime 2907293 :=
  pratt 2907293 2 [(2, 2), (23, 1), (31601, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr1965958399 : Nat.Prime 1965958399 :=
  pratt 1965958399 13 [(2, 1), (3, 3), (503, 1), (72379, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2536243 : Nat.Prime 2536243 :=
  pratt 2536243 3 [(2, 1), (3, 1), (422707, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr187319809 : Nat.Prime 187319809 :=
  pratt 187319809 7 [(2, 9), (3, 2), (13, 1), (53, 1), (59, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5619594271 : Nat.Prime 5619594271 :=
  pratt 5619594271 14 [(2, 1), (3, 1), (5, 1), (187319809, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr187319809 | norm_num)

theorem pr373084863651691 : Nat.Prime 373084863651691 :=
  pratt 373084863651691 2 [(2, 1), (3, 1), (5, 1), (2213, 1), (5619594271, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5619594271 | norm_num)

theorem pr5452543643 : Nat.Prime 5452543643 :=
  pratt 5452543643 2 [(2, 1), (7, 1), (13, 1), (3671, 1), (8161, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr263794061448341 : Nat.Prime 263794061448341 :=
  pratt 263794061448341 2 [(2, 2), (5, 1), (41, 1), (59, 1), (5452543643, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr5452543643 | norm_num)

theorem pr22432519397444021959 : Nat.Prime 22432519397444021959 :=
  pratt 22432519397444021959 6 [(2, 1), (3, 1), (14173, 1), (263794061448341, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr263794061448341 | norm_num)

theorem pr103238252209037047851130759977548950222537940891 : Nat.Prime 103238252209037047851130759977548950222537940891 :=
  pratt 103238252209037047851130759977548950222537940891 6 [(2, 1), (5, 1), (7, 1), (69481, 1), (2536243, 1), (373084863651691, 1), (22432519397444021959, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2536243 | exact pr373084863651691 | exact pr22432519397444021959 | norm_num)

theorem pr6813724645796445158174630158518230714687504098807 : Nat.Prime 6813724645796445158174630158518230714687504098807 :=
  pratt 6813724645796445158174630158518230714687504098807 10 [(2, 1), (3, 1), (11, 1), (103238252209037047851130759977548950222537940891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr103238252209037047851130759977548950222537940891 | norm_num)

theorem pr2333952337747641221820430266417863061169542243260915714966888221213571 : Nat.Prime 2333952337747641221820430266417863061169542243260915714966888221213571 :=
  pratt 2333952337747641221820430266417863061169542243260915714966888221213571 6 [(2, 1), (5, 1), (13, 1), (461, 1), (2907293, 1), (1965958399, 1), (6813724645796445158174630158518230714687504098807, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2907293 | exact pr1965958399 | exact pr6813724645796445158174630158518230714687504098807 | norm_num)

theorem pr2211221211221121211212112112122221221111111211112212121212222121111112111212211221121 : Nat.Prime 2211221211221121211212112112122221221111111211112212121212222121111112111212211221121 :=
  pratt 2211221211221121211212112112122221221111111211112212121212222121111112111212211221121 6 [(2, 7), (5, 1), (31, 1), (47752766933, 1), (2333952337747641221820430266417863061169542243260915714966888221213571, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr47752766933 | exact pr2333952337747641221820430266417863061169542243260915714966888221213571 | norm_num)

theorem pr3307370634761 : Nat.Prime 3307370634761 :=
  pratt 3307370634761 3 [(2, 3), (5, 1), (260647, 1), (317227, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr20879890204412620033379 : Nat.Prime 20879890204412620033379 :=
  pratt 20879890204412620033379 2 [(2, 1), (11, 1), (3533, 1), (81223, 1), (3307370634761, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3307370634761 | norm_num)

theorem pr54018871 : Nat.Prime 54018871 :=
  pratt 54018871 3 [(2, 1), (3, 1), (5, 1), (379, 1), (4751, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7473101 : Nat.Prime 7473101 :=
  pratt 7473101 2 [(2, 2), (5, 2), (74731, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr283977839 : Nat.Prime 283977839 :=
  pratt 283977839 13 [(2, 1), (19, 1), (7473101, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr7473101 | norm_num)

theorem pr2668925962944041 : Nat.Prime 2668925962944041 :=
  pratt 2668925962944041 6 [(2, 3), (5, 1), (234959, 1), (283977839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr283977839 | norm_num)

theorem pr1369999021 : Nat.Prime 1369999021 :=
  pratt 1369999021 2 [(2, 2), (3, 1), (5, 1), (13, 1), (1756409, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr287699794411 : Nat.Prime 287699794411 :=
  pratt 287699794411 2 [(2, 1), (3, 1), (5, 1), (7, 1), (1369999021, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1369999021 | norm_num)

theorem pr269287007568697 : Nat.Prime 269287007568697 :=
  pratt 269287007568697 5 [(2, 3), (3, 2), (13, 1), (287699794411, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr287699794411 | norm_num)

theorem pr4847166136236547 : Nat.Prime 4847166136236547 :=
  pratt 4847166136236547 3 [(2, 1), (3, 2), (269287007568697, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr269287007568697 | norm_num)

theorem pr19388664544946189 : Nat.Prime 19388664544946189 :=
  pratt 19388664544946189 2 [(2, 2), (4847166136236547, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr4847166136236547 | norm_num)

theorem pr145356102644816108740789434677718013015709 : Nat.Prime 145356102644816108740789434677718013015709 :=
  pratt 145356102644816108740789434677718013015709 2 [(2, 2), (13, 1), (54018871, 1), (2668925962944041, 1), (19388664544946189, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr54018871 | exact pr2668925962944041 | exact pr19388664544946189 | norm_num)

theorem pr5872531030816599740339981505677877377539581214747 : Nat.Prime 5872531030816599740339981505677877377539581214747 :=
  pratt 5872531030816599740339981505677877377539581214747 2 [(2, 1), (3, 1), (43, 1), (156593, 1), (145356102644816108740789434677718013015709, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr145356102644816108740789434677718013015709 | norm_num)

theorem pr21121112111222222222221111112112121121112221122111122222122122211121121222111212212111 : Nat.Prime 21121112111222222222221111112112121121112221122111122222122122211121121222111212212111 :=
  pratt 21121112111222222222221111112112121121112221122111122222122122211121121222111212212111 19 [(2, 1), (5, 1), (13, 1), (79, 1), (113, 1), (4451, 1), (33347, 1), (20879890204412620033379, 1), (5872531030816599740339981505677877377539581214747, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr20879890204412620033379 | exact pr5872531030816599740339981505677877377539581214747 | norm_num)

theorem pr238170623 : Nat.Prime 238170623 :=
  pratt 238170623 5 [(2, 1), (79, 1), (397, 1), (3797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr81454353067 : Nat.Prime 81454353067 :=
  pratt 81454353067 2 [(2, 1), (3, 2), (19, 1), (238170623, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr238170623 | norm_num)

theorem pr5648221374151 : Nat.Prime 5648221374151 :=
  pratt 5648221374151 6 [(2, 1), (3, 1), (5, 2), (467, 1), (569, 1), (141707, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr44688727512282713 : Nat.Prime 44688727512282713 :=
  pratt 44688727512282713 3 [(2, 3), (23, 1), (43, 1), (5648221374151, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr5648221374151 | norm_num)

theorem pr6722549 : Nat.Prime 6722549 :=
  pratt 6722549 2 [(2, 2), (7, 1), (17, 1), (29, 1), (487, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr13445099 : Nat.Prime 13445099 :=
  pratt 13445099 2 [(2, 1), (6722549, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr6722549 | norm_num)

theorem pr144642375043 : Nat.Prime 144642375043 :=
  pratt 144642375043 2 [(2, 1), (3, 1), (11, 1), (163, 1), (13445099, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr13445099 | norm_num)

theorem pr103021820909126837 : Nat.Prime 103021820909126837 :=
  pratt 103021820909126837 2 [(2, 2), (41, 1), (43, 1), (101, 1), (144642375043, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr144642375043 | norm_num)

theorem pr110680011733 : Nat.Prime 110680011733 :=
  pratt 110680011733 6 [(2, 2), (3, 1), (79493, 1), (116027, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr87573769 : Nat.Prime 87573769 :=
  pratt 87573769 7 [(2, 3), (3, 1), (557, 1), (6551, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr46233485428814401 : Nat.Prime 46233485428814401 :=
  pratt 46233485428814401 37 [(2, 6), (3, 1), (5, 2), (109987, 1), (87573769, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr87573769 | norm_num)

theorem pr487670804303134301749 : Nat.Prime 487670804303134301749 :=
  pratt 487670804303134301749 2 [(2, 2), (3, 2), (293, 1), (46233485428814401, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr46233485428814401 | norm_num)

theorem pr2482868875737172764687687791366783 : Nat.Prime 2482868875737172764687687791366783 :=
  pratt 2482868875737172764687687791366783 5 [(2, 1), (23, 1), (110680011733, 1), (487670804303134301749, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr110680011733 | exact pr487670804303134301749 | norm_num)

theorem pr122121221211211222221111121212221221222211111211112112111121221212222121221211222211121 : Nat.Prime 122121221211211222221111121212221221222211111211112112111121221212222121221211222211121 :=
  pratt 122121221211211222221111121212221221222211111211112112111121221212222121221211222211121 11 [(2, 4), (3, 1), (5, 1), (137, 1), (3989, 1), (81454353067, 1), (44688727512282713, 1), (103021820909126837, 1), (2482868875737172764687687791366783, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr81454353067 | exact pr44688727512282713 | exact pr103021820909126837 | exact pr2482868875737172764687687791366783 | norm_num)

theorem pr8865029 : Nat.Prime 8865029 :=
  pratt 8865029 2 [(2, 2), (23, 1), (167, 1), (577, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr192263545081 : Nat.Prime 192263545081 :=
  pratt 192263545081 7 [(2, 3), (3, 3), (5, 1), (103, 1), (467, 1), (3701, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr9557071 : Nat.Prime 9557071 :=
  pratt 9557071 3 [(2, 1), (3, 1), (5, 1), (318569, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3341531 : Nat.Prime 3341531 :=
  pratt 3341531 2 [(2, 1), (5, 1), (19, 1), (43, 1), (409, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1953700314553511 : Nat.Prime 1953700314553511 :=
  pratt 1953700314553511 17 [(2, 1), (5, 1), (277, 1), (211073, 1), (3341531, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3341531 | norm_num)

theorem pr13503671 : Nat.Prime 13503671 :=
  pratt 13503671 17 [(2, 1), (5, 1), (1350367, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2511682807 : Nat.Prime 2511682807 :=
  pratt 2511682807 3 [(2, 1), (3, 1), (31, 1), (13503671, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr13503671 | norm_num)

theorem pr2158982029 : Nat.Prime 2158982029 :=
  pratt 2158982029 6 [(2, 2), (3, 2), (7, 1), (61, 1), (140449, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr58806352505903 : Nat.Prime 58806352505903 :=
  pratt 58806352505903 5 [(2, 1), (13619, 1), (2158982029, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2158982029 | norm_num)

theorem pr69380215982939999287690291 : Nat.Prime 69380215982939999287690291 :=
  pratt 69380215982939999287690291 3 [(2, 1), (3, 2), (5, 1), (31, 1), (20107, 1), (21031, 1), (58806352505903, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr58806352505903 | norm_num)

theorem pr15681058951387905979092226782788377954283 : Nat.Prime 15681058951387905979092226782788377954283 :=
  pratt 15681058951387905979092226782788377954283 2 [(2, 1), (13, 1), (3461, 1), (2511682807, 1), (69380215982939999287690291, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2511682807 | exact pr69380215982939999287690291 | norm_num)

theorem pr1122121112221121112222112121121121121212212111112122122122221122121111112221112212111121 : Nat.Prime 1122121112221121112222112121121121121212212111112122122122221122121111112221112212111121 :=
  pratt 1122121112221121112222112121121121121212212111112122122122221122121111112221112212111121 7 [(2, 4), (3, 4), (5, 1), (347, 1), (8865029, 1), (9557071, 1), (192263545081, 1), (1953700314553511, 1), (15681058951387905979092226782788377954283, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr8865029 | exact pr9557071 | exact pr192263545081 | exact pr1953700314553511 | exact pr15681058951387905979092226782788377954283 | norm_num)

theorem pr2871689 : Nat.Prime 2871689 :=
  pratt 2871689 3 [(2, 3), (23, 1), (15607, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr22973513 : Nat.Prime 22973513 :=
  pratt 22973513 3 [(2, 3), (2871689, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2871689 | norm_num)

theorem pr3265741 : Nat.Prime 3265741 :=
  pratt 3265741 2 [(2, 2), (3, 2), (5, 1), (18143, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr150051086636267 : Nat.Prime 150051086636267 :=
  pratt 150051086636267 2 [(2, 1), (3265741, 1), (22973513, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3265741 | exact pr22973513 | norm_num)

theorem pr2283477436430711207 : Nat.Prime 2283477436430711207 :=
  pratt 2283477436430711207 5 [(2, 1), (7, 1), (1087, 1), (150051086636267, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr150051086636267 | norm_num)

theorem pr40745604789282373 : Nat.Prime 40745604789282373 :=
  pratt 40745604789282373 2 [(2, 2), (3, 1), (7, 1), (19, 2), (67, 1), (263, 1), (839, 1), (90887, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr16068163 : Nat.Prime 16068163 :=
  pratt 16068163 5 [(2, 1), (3, 1), (11, 1), (17, 1), (14321, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr45450717443 : Nat.Prime 45450717443 :=
  pratt 45450717443 5 [(2, 1), (13, 1), (35933, 1), (48649, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2910845747919493 : Nat.Prime 2910845747919493 :=
  pratt 2910845747919493 5 [(2, 2), (3, 3), (593, 1), (45450717443, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr45450717443 | norm_num)

theorem pr17465074487516959 : Nat.Prime 17465074487516959 :=
  pratt 17465074487516959 7 [(2, 1), (3, 1), (2910845747919493, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr2910845747919493 | norm_num)

theorem pr65443420149950676490957589595239 : Nat.Prime 65443420149950676490957589595239 :=
  pratt 65443420149950676490957589595239 13 [(2, 1), (19, 1), (31, 1), (197963, 1), (16068163, 1), (17465074487516959, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr16068163 | exact pr17465074487516959 | norm_num)

theorem pr7048960638287370967573982718507213039951794732361061619 : Nat.Prime 7048960638287370967573982718507213039951794732361061619 :=
  pratt 7048960638287370967573982718507213039951794732361061619 2 [(2, 1), (7, 1), (31, 1), (6091, 1), (40745604789282373, 1), (65443420149950676490957589595239, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr40745604789282373 | exact pr65443420149950676490957589595239 | norm_num)

theorem pr22222222211211221121212122122111222112122221211221112222112111111121122111211121121221121 : Nat.Prime 22222222211211221121212122122111222112122221211221112222112111111121122111211121121221121 :=
  pratt 22222222211211221121212122122111222112122221211221112222112111111121122111211121121221121 19 [(2, 9), (3, 1), (5, 1), (7, 1), (13, 1), (21529, 1), (91757, 1), (2283477436430711207, 1), (7048960638287370967573982718507213039951794732361061619, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2283477436430711207 | exact pr7048960638287370967573982718507213039951794732361061619 | norm_num)

theorem pr2384729 : Nat.Prime 2384729 :=
  pratt 2384729 3 [(2, 3), (19, 1), (29, 1), (541, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4769459 : Nat.Prime 4769459 :=
  pratt 4769459 2 [(2, 1), (2384729, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr2384729 | norm_num)

theorem pr972969637 : Nat.Prime 972969637 :=
  pratt 972969637 6 [(2, 2), (3, 1), (17, 1), (4769459, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4769459 | norm_num)

theorem pr2082539 : Nat.Prime 2082539 :=
  pratt 2082539 2 [(2, 1), (1041269, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr174933277 : Nat.Prime 174933277 :=
  pratt 174933277 2 [(2, 2), (3, 1), (7, 1), (2082539, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2082539 | norm_num)

theorem pr32851451179 : Nat.Prime 32851451179 :=
  pratt 32851451179 2 [(2, 1), (3, 3), (7, 1), (13, 1), (1049, 1), (6373, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr62445155350383287 : Nat.Prime 62445155350383287 :=
  pratt 62445155350383287 5 [(2, 1), (13, 1), (29, 1), (2521, 1), (32851451179, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr32851451179 | norm_num)

theorem pr2940062357 : Nat.Prime 2940062357 :=
  pratt 2940062357 2 [(2, 2), (7, 1), (11, 2), (19, 1), (45673, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr5178739 : Nat.Prime 5178739 :=
  pratt 5178739 13 [(2, 1), (3, 1), (863123, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4961231963 : Nat.Prime 4961231963 :=
  pratt 4961231963 2 [(2, 1), (479, 1), (5178739, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr5178739 | norm_num)

theorem pr11970913 : Nat.Prime 11970913 :=
  pratt 11970913 5 [(2, 5), (3, 1), (19, 1), (6563, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr18315496891 : Nat.Prime 18315496891 :=
  pratt 18315496891 2 [(2, 1), (3, 2), (5, 1), (17, 1), (11970913, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr11970913 | norm_num)

theorem pr2255460476693840600021 : Nat.Prime 2255460476693840600021 :=
  pratt 2255460476693840600021 2 [(2, 2), (5, 1), (23, 1), (137, 1), (887, 1), (2203, 1), (18315496891, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr18315496891 | norm_num)

theorem pr1096968506186547025624305806593035912556488413574349 : Nat.Prime 1096968506186547025624305806593035912556488413574349 :=
  pratt 1096968506186547025624305806593035912556488413574349 2 [(2, 2), (3, 2), (11, 1), (59, 1), (109, 1), (13093, 1), (2940062357, 1), (4961231963, 1), (2255460476693840600021, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2940062357 | exact pr4961231963 | exact pr2255460476693840600021 | norm_num)

theorem pr111111121121212112111222222211211221221122211211121211112121111212111211211112122222222111 : Nat.Prime 111111121121212112111222222211211221221122211211121211112121111212111211211112122222222111 :=
  pratt 111111121121212112111222222211211221221122211211121211112121111212111211211112122222222111 23 [(2, 1), (5, 1), (953, 1), (174933277, 1), (972969637, 1), (62445155350383287, 1), (1096968506186547025624305806593035912556488413574349, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr174933277 | exact pr972969637 | exact pr62445155350383287 | exact pr1096968506186547025624305806593035912556488413574349 | norm_num)

theorem pr181111798807631 : Nat.Prime 181111798807631 :=
  pratt 181111798807631 17 [(2, 1), (5, 1), (73, 1), (239, 1), (4789, 1), (216761, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr68678807 : Nat.Prime 68678807 :=
  pratt 68678807 5 [(2, 1), (7, 1), (19, 2), (107, 1), (127, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr50241706545623 : Nat.Prime 50241706545623 :=
  pratt 50241706545623 5 [(2, 1), (365773, 1), (68678807, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr68678807 | norm_num)

theorem pr46923623 : Nat.Prime 46923623 :=
  pratt 46923623 10 [(2, 1), (37, 1), (634103, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr309499097 : Nat.Prime 309499097 :=
  pratt 309499097 3 [(2, 3), (167, 1), (231661, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4739669171459 : Nat.Prime 4739669171459 :=
  pratt 4739669171459 10 [(2, 1), (13, 1), (19, 1), (31, 1), (309499097, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr309499097 | norm_num)

theorem pr8973049 : Nat.Prime 8973049 :=
  pratt 8973049 11 [(2, 3), (3, 1), (7, 1), (53411, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3166835723 : Nat.Prime 3166835723 :=
  pratt 3166835723 2 [(2, 1), (151, 1), (1259, 1), (8329, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr18072685466685115573 : Nat.Prime 18072685466685115573 :=
  pratt 18072685466685115573 2 [(2, 2), (3, 1), (53, 1), (8973049, 1), (3166835723, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr8973049 | exact pr3166835723 | norm_num)

theorem pr1216326090685447153670260915513 : Nat.Prime 1216326090685447153670260915513 :=
  pratt 1216326090685447153670260915513 17 [(2, 3), (3, 2), (41, 2), (556067, 1), (18072685466685115573, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr18072685466685115573 | norm_num)

theorem pr37330918444564987178810809346587434226314383561289859 : Nat.Prime 37330918444564987178810809346587434226314383561289859 :=
  pratt 37330918444564987178810809346587434226314383561289859 2 [(2, 1), (3, 1), (23, 1), (46923623, 1), (4739669171459, 1), (1216326090685447153670260915513, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr46923623 | exact pr4739669171459 | exact pr1216326090685447153670260915513 | norm_num)

theorem pr2212112222222112111222212211212222121122211111222112112221222212121212221222111221111222121 : Nat.Prime 2212112222222112111222212211212222121122211111222112112221222212121212221222111221111222121 :=
  pratt 2212112222222112111222212211212222121122211111222112112221222212121212221222111221111222121 6 [(2, 3), (5, 1), (7, 1), (79, 1), (294403, 1), (50241706545623, 1), (181111798807631, 1), (37330918444564987178810809346587434226314383561289859, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr50241706545623 | exact pr181111798807631 | exact pr37330918444564987178810809346587434226314383561289859 | norm_num)

theorem pr2229853 : Nat.Prime 2229853 :=
  pratt 2229853 5 [(2, 2), (3, 1), (185821, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2769477427 : Nat.Prime 2769477427 :=
  pratt 2769477427 3 [(2, 1), (3, 3), (23, 1), (2229853, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2229853 | norm_num)

theorem pr7252829342834389 : Nat.Prime 7252829342834389 :=
  pratt 7252829342834389 6 [(2, 2), (3, 1), (229, 1), (953, 1), (2769477427, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2769477427 | norm_num)

theorem pr9475916865686393 : Nat.Prime 9475916865686393 :=
  pratt 9475916865686393 3 [(2, 3), (11, 1), (1367, 1), (154727, 1), (509101, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr59207630401 : Nat.Prime 59207630401 :=
  pratt 59207630401 7 [(2, 6), (3, 6), (5, 2), (23, 1), (2207, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2873671 : Nat.Prime 2873671 :=
  pratt 2873671 3 [(2, 1), (3, 1), (5, 1), (95789, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6762871 : Nat.Prime 6762871 :=
  pratt 6762871 11 [(2, 1), (3, 2), (5, 1), (163, 1), (461, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr137840836723 : Nat.Prime 137840836723 :=
  pratt 137840836723 5 [(2, 1), (3, 1), (43, 1), (79, 1), (6762871, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr6762871 | norm_num)

theorem pr11942718978672794046878779 : Nat.Prime 11942718978672794046878779 :=
  pratt 11942718978672794046878779 2 [(2, 1), (3, 1), (599, 1), (8389, 1), (2873671, 1), (137840836723, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2873671 | exact pr137840836723 | norm_num)

theorem pr1824201732257210636665262982329403115711635203 : Nat.Prime 1824201732257210636665262982329403115711635203 :=
  pratt 1824201732257210636665262982329403115711635203 2 [(2, 1), (17, 1), (19, 2), (210187, 1), (59207630401, 1), (11942718978672794046878779, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr59207630401 | exact pr11942718978672794046878779 | norm_num)

theorem pr3510424167401378994011132484178763895525998193432088373955360088025123875356869 : Nat.Prime 3510424167401378994011132484178763895525998193432088373955360088025123875356869 :=
  pratt 3510424167401378994011132484178763895525998193432088373955360088025123875356869 2 [(2, 2), (7, 1), (7252829342834389, 1), (9475916865686393, 1), (1824201732257210636665262982329403115711635203, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr7252829342834389 | exact pr9475916865686393 | exact pr1824201732257210636665262982329403115711635203 | norm_num)

theorem pr207304588781721035112333417720692723086392297314938546835559834638235665335324541927 : Nat.Prime 207304588781721035112333417720692723086392297314938546835559834638235665335324541927 :=
  pratt 207304588781721035112333417720692723086392297314938546835559834638235665335324541927 5 [(2, 1), (29527, 1), (3510424167401378994011132484178763895525998193432088373955360088025123875356869, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr3510424167401378994011132484178763895525998193432088373955360088025123875356869 | norm_num)

theorem pr12212222111112122221212112211222211212221212222212211221122222212211222221211221222121122121 : Nat.Prime 12212222111112122221212112211222211212221212222212211221122222212211222221211221222121122121 :=
  pratt 12212222111112122221212112211222211212221212222212211221122222212211222221211221222121122121 7 [(2, 3), (3, 1), (5, 1), (490913, 1), (207304588781721035112333417720692723086392297314938546835559834638235665335324541927, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr207304588781721035112333417720692723086392297314938546835559834638235665335324541927 | norm_num)

theorem pr3147929 : Nat.Prime 3147929 :=
  pratt 3147929 3 [(2, 3), (7, 1), (67, 1), (839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2344709 : Nat.Prime 2344709 :=
  pratt 2344709 2 [(2, 2), (17, 1), (29, 2), (41, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr3757283 : Nat.Prime 3757283 :=
  pratt 3757283 2 [(2, 1), (1878641, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr22631173 : Nat.Prime 22631173 :=
  pratt 22631173 5 [(2, 2), (3, 1), (23, 1), (167, 1), (491, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr28663962581 : Nat.Prime 28663962581 :=
  pratt 28663962581 3 [(2, 2), (5, 1), (11, 1), (1607, 1), (81077, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr153897839 : Nat.Prime 153897839 :=
  pratt 153897839 14 [(2, 1), (17, 1), (29, 1), (127, 1), (1229, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2622419176561 : Nat.Prime 2622419176561 :=
  pratt 2622419176561 11 [(2, 4), (3, 1), (5, 1), (71, 1), (153897839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr153897839 | norm_num)

theorem pr1845387223522663233391577393 : Nat.Prime 1845387223522663233391577393 :=
  pratt 1845387223522663233391577393 3 [(2, 4), (59, 1), (67, 1), (40627, 1), (273857, 1), (2622419176561, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2622419176561 | norm_num)

theorem pr3690774447045326466783154787 : Nat.Prime 3690774447045326466783154787 :=
  pratt 3690774447045326466783154787 2 [(2, 1), (1845387223522663233391577393, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr1845387223522663233391577393 | norm_num)

theorem pr4068077293040034223608103044210515447611626098970220121917 : Nat.Prime 4068077293040034223608103044210515447611626098970220121917 :=
  pratt 4068077293040034223608103044210515447611626098970220121917 2 [(2, 2), (3, 2), (17, 1), (233, 1), (263, 1), (45307, 1), (22631173, 1), (28663962581, 1), (3690774447045326466783154787, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr22631173 | exact pr28663962581 | exact pr3690774447045326466783154787 | norm_num)

theorem pr46501610682670545065920061404205875232168714809570181465146662471345521 : Nat.Prime 46501610682670545065920061404205875232168714809570181465146662471345521 :=
  pratt 46501610682670545065920061404205875232168714809570181465146662471345521 3 [(2, 4), (5, 1), (17, 1), (2237, 1), (3757283, 1), (4068077293040034223608103044210515447611626098970220121917, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3757283 | exact pr4068077293040034223608103044210515447611626098970220121917 | norm_num)

theorem pr6564643515906314247436703094440687994514611067573495394825250162681402537624604913 : Nat.Prime 6564643515906314247436703094440687994514611067573495394825250162681402537624604913 :=
  pratt 6564643515906314247436703094440687994514611067573495394825250162681402537624604913 3 [(2, 4), (53, 1), (71, 1), (2344709, 1), (46501610682670545065920061404205875232168714809570181465146662471345521, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2344709 | exact pr46501610682670545065920061404205875232168714809570181465146662471345521 | norm_num)

theorem pr112211122122222122111222111211111122212112211111112122211121122212122111112121121111121211111 : Nat.Prime 112211122122222122111222111211111122212112211111112122211121122212122111112121121111121211111 :=
  pratt 112211122122222122111222111211111122212112211111112122211121122212122111112121121111121211111 7 [(2, 1), (3, 1), (5, 1), (181, 1), (3147929, 1), (6564643515906314247436703094440687994514611067573495394825250162681402537624604913, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3147929 | exact pr6564643515906314247436703094440687994514611067573495394825250162681402537624604913 | norm_num)

theorem pr2263061 : Nat.Prime 2263061 :=
  pratt 2263061 2 [(2, 2), (5, 1), (113153, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr15017672797 : Nat.Prime 15017672797 :=
  pratt 15017672797 11 [(2, 2), (3, 1), (7, 1), (79, 1), (2263061, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2263061 | norm_num)

theorem pr47726164148867 : Nat.Prime 47726164148867 :=
  pratt 47726164148867 2 [(2, 1), (7, 1), (227, 1), (15017672797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr15017672797 | norm_num)

theorem pr75031919 : Nat.Prime 75031919 :=
  pratt 75031919 7 [(2, 1), (13, 1), (223, 1), (12941, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr7535455625171 : Nat.Prime 7535455625171 :=
  pratt 7535455625171 2 [(2, 1), (5, 1), (11, 2), (83, 1), (75031919, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr75031919 | norm_num)

theorem pr444339437 : Nat.Prime 444339437 :=
  pratt 444339437 2 [(2, 2), (2801, 1), (39659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr3161773 : Nat.Prime 3161773 :=
  pratt 3161773 2 [(2, 2), (3, 2), (71, 1), (1237, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2559731 : Nat.Prime 2559731 :=
  pratt 2559731 2 [(2, 1), (5, 1), (255973, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr13986023 : Nat.Prime 13986023 :=
  pratt 13986023 5 [(2, 1), (31, 1), (225581, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4673629 : Nat.Prime 4673629 :=
  pratt 4673629 6 [(2, 2), (3, 2), (197, 1), (659, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr595738141373 : Nat.Prime 595738141373 :=
  pratt 595738141373 2 [(2, 2), (11, 1), (2897, 1), (4673629, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4673629 | norm_num)

theorem pr15123408456894979 : Nat.Prime 15123408456894979 :=
  pratt 15123408456894979 2 [(2, 1), (3, 1), (4231, 1), (595738141373, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr595738141373 | norm_num)

theorem pr15159898003802997965569593569957 : Nat.Prime 15159898003802997965569593569957 :=
  pratt 15159898003802997965569593569957 2 [(2, 2), (7, 1), (2559731, 1), (13986023, 1), (15123408456894979, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2559731 | exact pr13986023 | exact pr15123408456894979 | norm_num)

theorem pr637305948717905563746538807104884740406257 : Nat.Prime 637305948717905563746538807104884740406257 :=
  pratt 637305948717905563746538807104884740406257 5 [(2, 4), (3, 1), (277, 1), (3161773, 1), (15159898003802997965569593569957, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3161773 | exact pr15159898003802997965569593569957 | norm_num)

theorem pr252781341941983449172329087149980846995537897714420193469 : Nat.Prime 252781341941983449172329087149980846995537897714420193469 :=
  pratt 252781341941983449172329087149980846995537897714420193469 2 [(2, 2), (41, 1), (5443, 1), (444339437, 1), (637305948717905563746538807104884740406257, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr444339437 | exact pr637305948717905563746538807104884740406257 | norm_num)

theorem pr545459252218549813557745005137024638840777008428728777299873053159806363629311763199 : Nat.Prime 545459252218549813557745005137024638840777008428728777299873053159806363629311763199 :=
  pratt 545459252218549813557745005137024638840777008428728777299873053159806363629311763199 6 [(2, 1), (3, 1), (7535455625171, 1), (47726164148867, 1), (252781341941983449172329087149980846995537897714420193469, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr7535455625171 | exact pr47726164148867 | exact pr252781341941983449172329087149980846995537897714420193469 | norm_num)

theorem pr1212122212121212222211111112211121221112212211122122221112211122112221121112111111222222211121 : Nat.Prime 1212122212121212222211111112211121221112212211122122221112211122112221121112111111222222211121 :=
  pratt 1212122212121212222211111112211121221112212211122122221112211122112221121112111111222222211121 17 [(2, 4), (3, 1), (5, 1), (7, 2), (233, 1), (811, 1), (545459252218549813557745005137024638840777008428728777299873053159806363629311763199, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr545459252218549813557745005137024638840777008428728777299873053159806363629311763199 | norm_num)

theorem pr4340573 : Nat.Prime 4340573 :=
  pratt 4340573 2 [(2, 2), (1085143, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr131339911 : Nat.Prime 131339911 :=
  pratt 131339911 3 [(2, 1), (3, 1), (5, 1), (13, 1), (336769, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6041635907 : Nat.Prime 6041635907 :=
  pratt 6041635907 2 [(2, 1), (23, 1), (131339911, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr131339911 | norm_num)

theorem pr13521181159867 : Nat.Prime 13521181159867 :=
  pratt 13521181159867 2 [(2, 1), (3, 1), (373, 1), (6041635907, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6041635907 | norm_num)

theorem pr13527847874063 : Nat.Prime 13527847874063 :=
  pratt 13527847874063 5 [(2, 1), (101, 1), (257, 1), (1889, 1), (137947, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr133922147 : Nat.Prime 133922147 :=
  pratt 133922147 6 [(2, 1), (19, 1), (23, 1), (67, 1), (2287, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr72767857 : Nat.Prime 72767857 :=
  pratt 72767857 5 [(2, 4), (3, 1), (7, 1), (216571, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4149950884711 : Nat.Prime 4149950884711 :=
  pratt 4149950884711 3 [(2, 1), (3, 1), (5, 1), (1901, 1), (72767857, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr72767857 | norm_num)

theorem pr10003138419847 : Nat.Prime 10003138419847 :=
  pratt 10003138419847 3 [(2, 1), (3, 1), (11, 1), (13, 1), (131, 1), (281, 1), (316717, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr208280160087827210262695929303 : Nat.Prime 208280160087827210262695929303 :=
  pratt 208280160087827210262695929303 3 [(2, 1), (3, 2), (7, 1), (23, 1), (71, 2), (22669, 1), (62873, 1), (10003138419847, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr10003138419847 | norm_num)

theorem pr427167177181367263431902313705145153204376481000255786241 : Nat.Prime 427167177181367263431902313705145153204376481000255786241 :=
  pratt 427167177181367263431902313705145153204376481000255786241 13 [(2, 8), (3, 1), (5, 1), (31, 2), (133922147, 1), (4149950884711, 1), (208280160087827210262695929303, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr133922147 | exact pr4149950884711 | exact pr208280160087827210262695929303 | norm_num)

theorem pr12121122211112221111212212111121112121121211222111221212112221122111121122222221121122221112221 : Nat.Prime 12121122211112221111212212111121112121121211222111221212112221122111121122222221121122221112221 :=
  pratt 12121122211112221111212212111121112121121211222111221212112221122111121122222221121122221112221 2 [(2, 2), (5, 1), (1787, 1), (4340573, 1), (13521181159867, 1), (13527847874063, 1), (427167177181367263431902313705145153204376481000255786241, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr4340573 | exact pr13521181159867 | exact pr13527847874063 | exact pr427167177181367263431902313705145153204376481000255786241 | norm_num)

theorem pr18754783299151 : Nat.Prime 18754783299151 :=
  pratt 18754783299151 3 [(2, 1), (3, 1), (5, 2), (19, 1), (31, 1), (997, 1), (212917, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr256365971 : Nat.Prime 256365971 :=
  pratt 256365971 6 [(2, 1), (5, 1), (7, 1), (31, 2), (37, 1), (103, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4614587479 : Nat.Prime 4614587479 :=
  pratt 4614587479 3 [(2, 1), (3, 2), (256365971, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr256365971 | norm_num)

theorem pr9542966906573 : Nat.Prime 9542966906573 :=
  pratt 9542966906573 2 [(2, 2), (11, 1), (47, 1), (4614587479, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr4614587479 | norm_num)

theorem pr289781733084995719 : Nat.Prime 289781733084995719 :=
  pratt 289781733084995719 3 [(2, 1), (3, 2), (7, 1), (241, 1), (9542966906573, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr9542966906573 | norm_num)

theorem pr6232841 : Nat.Prime 6232841 :=
  pratt 6232841 3 [(2, 3), (5, 1), (155821, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2614849 : Nat.Prime 2614849 :=
  pratt 2614849 11 [(2, 6), (3, 1), (13619, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr147389420715379 : Nat.Prime 147389420715379 :=
  pratt 147389420715379 2 [(2, 1), (3, 1), (17, 1), (552611, 1), (2614849, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr2614849 | norm_num)

theorem pr589557682861517 : Nat.Prime 589557682861517 :=
  pratt 589557682861517 2 [(2, 2), (147389420715379, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr147389420715379 | norm_num)

theorem pr38910807068860123 : Nat.Prime 38910807068860123 :=
  pratt 38910807068860123 2 [(2, 1), (3, 1), (11, 1), (589557682861517, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr589557682861517 | norm_num)

theorem pr6305646714688911145385519 : Nat.Prime 6305646714688911145385519 :=
  pratt 6305646714688911145385519 7 [(2, 1), (13, 1), (6232841, 1), (38910807068860123, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6232841 | exact pr38910807068860123 | norm_num)

theorem pr102326629059438683416596940731000632297217017 : Nat.Prime 102326629059438683416596940731000632297217017 :=
  pratt 102326629059438683416596940731000632297217017 3 [(2, 3), (7, 1), (289781733084995719, 1), (6305646714688911145385519, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr289781733084995719 | exact pr6305646714688911145385519 | norm_num)

theorem pr37241514898769802144201899874595817669924615232832472401124417230395707 : Nat.Prime 37241514898769802144201899874595817669924615232832472401124417230395707 :=
  pratt 37241514898769802144201899874595817669924615232832472401124417230395707 2 [(2, 1), (13, 1), (19, 1), (22907, 1), (1714871, 1), (18754783299151, 1), (102326629059438683416596940731000632297217017, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr18754783299151 | exact pr102326629059438683416596940731000632297217017 | norm_num)

theorem pr211122221112121211222111221122212222221212212112211111112212112221212221211122212111122212111221 : Nat.Prime 211122221112121211222111221122212222221212212112211111112212112221212221211122212111122212111221 :=
  pratt 211122221112121211222111221122212222221212212112211111112212112221212221211122212111122212111221 6 [(2, 2), (3, 2), (5, 1), (17, 1), (997, 1), (8291, 1), (22787, 1), (61057, 1), (161087, 1), (37241514898769802144201899874595817669924615232832472401124417230395707, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr37241514898769802144201899874595817669924615232832472401124417230395707 | norm_num)

theorem pr3195271 : Nat.Prime 3195271 :=
  pratt 3195271 3 [(2, 1), (3, 2), (5, 1), (13, 1), (2731, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr11644791889 : Nat.Prime 11644791889 :=
  pratt 11644791889 7 [(2, 4), (3, 1), (31, 1), (67, 1), (116803, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr908293767343 : Nat.Prime 908293767343 :=
  pratt 908293767343 3 [(2, 1), (3, 1), (13, 1), (11644791889, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr11644791889 | norm_num)

theorem pr21799050416233 : Nat.Prime 21799050416233 :=
  pratt 21799050416233 5 [(2, 3), (3, 1), (908293767343, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr908293767343 | norm_num)

theorem pr1174128983 : Nat.Prime 1174128983 :=
  pratt 1174128983 5 [(2, 1), (13, 1), (1759, 1), (25673, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4760734752797 : Nat.Prime 4760734752797 :=
  pratt 4760734752797 2 [(2, 2), (11, 1), (132947, 1), (813847, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr10959973118499141521 : Nat.Prime 10959973118499141521 :=
  pratt 10959973118499141521 3 [(2, 4), (5, 1), (7, 1), (4111, 1), (4760734752797, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4760734752797 | norm_num)

theorem pr6920328497 : Nat.Prime 6920328497 :=
  pratt 6920328497 3 [(2, 4), (43, 1), (241, 1), (41737, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr466388618726819 : Nat.Prime 466388618726819 :=
  pratt 466388618726819 2 [(2, 1), (31, 1), (1087, 1), (6920328497, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr6920328497 | norm_num)

theorem pr48504416347589177 : Nat.Prime 48504416347589177 :=
  pratt 48504416347589177 3 [(2, 3), (13, 1), (466388618726819, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr466388618726819 | norm_num)

theorem pr3478147 : Nat.Prime 3478147 :=
  pratt 3478147 2 [(2, 1), (3, 1), (7, 1), (82813, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1436030257 : Nat.Prime 1436030257 :=
  pratt 1436030257 11 [(2, 4), (3, 1), (17, 1), (1249, 1), (1409, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr66057391823 : Nat.Prime 66057391823 :=
  pratt 66057391823 5 [(2, 1), (23, 1), (1436030257, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1436030257 | norm_num)

theorem pr4341494303546360472977 : Nat.Prime 4341494303546360472977 :=
  pratt 4341494303546360472977 3 [(2, 4), (1181, 1), (3478147, 1), (66057391823, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr3478147 | exact pr66057391823 | norm_num)

theorem pr2122211121122122111112122221222212221222122222111112221111111112211111212212112211112111122122121 : Nat.Prime 2122211121122122111112122221222212221222122222111112221111111112211111212212112211112111122122121 :=
  pratt 2122211121122122111112122221222212221222122222111112221111111112211111212212112211112111122122121 3 [(2, 3), (5, 1), (37, 1), (419, 1), (18131, 1), (3195271, 1), (1174128983, 1), (21799050416233, 1), (48504416347589177, 1), (10959973118499141521, 1), (4341494303546360472977, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3195271 | exact pr1174128983 | exact pr21799050416233 | exact pr48504416347589177 | exact pr10959973118499141521 | exact pr4341494303546360472977 | norm_num)

theorem pr7861933 : Nat.Prime 7861933 :=
  pratt 7861933 2 [(2, 2), (3, 2), (13, 1), (107, 1), (157, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr172962527 : Nat.Prime 172962527 :=
  pratt 172962527 5 [(2, 1), (11, 1), (7861933, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr7861933 | norm_num)

theorem pr289385770022183 : Nat.Prime 289385770022183 :=
  pratt 289385770022183 5 [(2, 1), (17, 1), (59, 1), (67, 1), (7529, 1), (285979, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr2365427 : Nat.Prime 2365427 :=
  pratt 2365427 5 [(2, 1), (7, 2), (24137, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr4197909125503 : Nat.Prime 4197909125503 :=
  pratt 4197909125503 3 [(2, 1), (3, 2), (311, 1), (3023, 1), (248063, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr464703804951688532617 : Nat.Prime 464703804951688532617 :=
  pratt 464703804951688532617 5 [(2, 3), (3, 1), (1049, 1), (4397, 1), (4197909125503, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr4197909125503 | norm_num)

theorem pr16117103 : Nat.Prime 16117103 :=
  pratt 16117103 5 [(2, 1), (223, 1), (36137, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr16826255533 : Nat.Prime 16826255533 :=
  pratt 16826255533 2 [(2, 2), (3, 2), (29, 1), (16117103, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr16117103 | norm_num)

theorem pr3287819 : Nat.Prime 3287819 :=
  pratt 3287819 2 [(2, 1), (571, 1), (2879, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr343471875293 : Nat.Prime 343471875293 :=
  pratt 343471875293 2 [(2, 2), (7, 2), (13, 1), (41, 1), (3287819, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr3287819 | norm_num)

theorem pr686943750587 : Nat.Prime 686943750587 :=
  pratt 686943750587 2 [(2, 1), (343471875293, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr343471875293 | norm_num)

theorem pr1194324355364305328495640227749791795350205776010167 : Nat.Prime 1194324355364305328495640227749791795350205776010167 :=
  pratt 1194324355364305328495640227749791795350205776010167 5 [(2, 1), (47, 1), (2365427, 1), (16826255533, 1), (686943750587, 1), (464703804951688532617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2365427 | exact pr16826255533 | exact pr686943750587 | exact pr464703804951688532617 | norm_num)

theorem pr21928456239739880949279551517291200060885589521346568611576839 : Nat.Prime 21928456239739880949279551517291200060885589521346568611576839 :=
  pratt 21928456239739880949279551517291200060885589521346568611576839 13 [(2, 1), (53, 1), (1789, 1), (96821, 1), (1194324355364305328495640227749791795350205776010167, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr1194324355364305328495640227749791795350205776010167 | norm_num)

theorem pr12222122112122121221112211122121221112111222111212111111111111112212111111111112121111212222221211 : Nat.Prime 12222122112122121221112211122121221112111222111212111111111111112212111111111112121111212222221211 :=
  pratt 12222122112122121221112211122121221112111222111212111111111111112212111111111112121111212222221211 13 [(2, 1), (3, 2), (5, 1), (103, 1), (10531, 1), (114067, 1), (172962527, 1), (289385770022183, 1), (21928456239739880949279551517291200060885589521346568611576839, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr172962527 | exact pr289385770022183 | exact pr21928456239739880949279551517291200060885589521346568611576839 | norm_num)

theorem pr455943541 : Nat.Prime 455943541 :=
  pratt 455943541 6 [(2, 2), (3, 1), (5, 1), (13, 1), (71, 1), (8233, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr440441460607 : Nat.Prime 440441460607 :=
  pratt 440441460607 11 [(2, 1), (3, 1), (7, 1), (23, 1), (455943541, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr455943541 | norm_num)

theorem pr43409189 : Nat.Prime 43409189 :=
  pratt 43409189 2 [(2, 2), (23, 1), (43, 1), (10973, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr86818379 : Nat.Prime 86818379 :=
  pratt 86818379 2 [(2, 1), (43409189, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr43409189 | norm_num)

theorem pr446175450625979 : Nat.Prime 446175450625979 :=
  pratt 446175450625979 2 [(2, 1), (127, 1), (20233, 1), (86818379, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr86818379 | norm_num)

theorem pr1383844697 : Nat.Prime 1383844697 :=
  pratt 1383844697 3 [(2, 3), (13, 1), (37, 1), (107, 1), (3361, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr182236111 : Nat.Prime 182236111 :=
  pratt 182236111 12 [(2, 1), (3, 1), (5, 1), (7, 1), (127, 1), (6833, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr4569618941663671010041 : Nat.Prime 4569618941663671010041 :=
  pratt 4569618941663671010041 7 [(2, 3), (3, 1), (5, 1), (151, 1), (182236111, 1), (1383844697, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr182236111 | exact pr1383844697 | norm_num)

theorem pr3235963 : Nat.Prime 3235963 :=
  pratt 3235963 2 [(2, 1), (3, 1), (23, 1), (131, 1), (179, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr472350779 : Nat.Prime 472350779 :=
  pratt 472350779 2 [(2, 1), (199, 1), (1186811, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr913526406587 : Nat.Prime 913526406587 :=
  pratt 913526406587 2 [(2, 1), (967, 1), (472350779, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr472350779 | norm_num)

theorem pr10021297313236253825261092913569 : Nat.Prime 10021297313236253825261092913569 :=
  pratt 10021297313236253825261092913569 13 [(2, 5), (3, 2), (193, 1), (911, 1), (66947, 1), (3235963, 1), (913526406587, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3235963 | exact pr913526406587 | norm_num)

theorem pr781661190432427798370365247258383 : Nat.Prime 781661190432427798370365247258383 :=
  pratt 781661190432427798370365247258383 5 [(2, 1), (3, 1), (13, 1), (10021297313236253825261092913569, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr10021297313236253825261092913569 | norm_num)

theorem pr3295671177548819380601068770100684739921 : Nat.Prime 3295671177548819380601068770100684739921 :=
  pratt 3295671177548819380601068770100684739921 3 [(2, 4), (5, 1), (7, 1), (7529, 1), (781661190432427798370365247258383, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr781661190432427798370365247258383 | norm_num)

theorem pr13452208932558090780995706525877107321559855028934951266787012032386391741846039 : Nat.Prime 13452208932558090780995706525877107321559855028934951266787012032386391741846039 :=
  pratt 13452208932558090780995706525877107321559855028934951266787012032386391741846039 14 [(2, 1), (7, 1), (11, 1), (13, 1), (446175450625979, 1), (4569618941663671010041, 1), (3295671177548819380601068770100684739921, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr446175450625979 | exact pr4569618941663671010041 | exact pr3295671177548819380601068770100684739921 | norm_num)

theorem pr111122112121112112222122211121222222222111222212221111212111212221122121111222111221112221221112111 : Nat.Prime 111122112121112112222122211121222222222111222212221111212111212221122121111222111221112221221112111 :=
  pratt 111122112121112112222122211121222222222111222212221111212111212221122121111222111221112221221112111 6 [(2, 1), (3, 1), (5, 1), (625169, 1), (440441460607, 1), (13452208932558090780995706525877107321559855028934951266787012032386391741846039, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr440441460607 | exact pr13452208932558090780995706525877107321559855028934951266787012032386391741846039 | norm_num)

theorem pr2684737091 : Nat.Prime 2684737091 :=
  pratt 2684737091 6 [(2, 1), (5, 1), (7, 1), (83, 1), (167, 1), (2767, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr161084225461 : Nat.Prime 161084225461 :=
  pratt 161084225461 6 [(2, 2), (3, 1), (5, 1), (2684737091, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr2684737091 | norm_num)

theorem pr2079739 : Nat.Prime 2079739 :=
  pratt 2079739 2 [(2, 1), (3, 2), (43, 1), (2687, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr249832650437471 : Nat.Prime 249832650437471 :=
  pratt 249832650437471 17 [(2, 1), (5, 1), (19, 1), (59, 1), (132833, 1), (167779, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr1998661203499769 : Nat.Prime 1998661203499769 :=
  pratt 1998661203499769 3 [(2, 3), (249832650437471, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> first | exact pr249832650437471 | norm_num)

theorem pr2306455028838733427 : Nat.Prime 2306455028838733427 :=
  pratt 2306455028838733427 2 [(2, 1), (577, 1), (1998661203499769, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr1998661203499769 | norm_num)

theorem pr42169937 : Nat.Prime 42169937 :=
  pratt 42169937 3 [(2, 4), (37, 1), (71233, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> norm_num)

theorem pr2587049 : Nat.Prime 2587049 :=
  pratt 2587049 3 [(2, 3), (323381, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> norm_num)

theorem pr2262969552863431 : Nat.Prime 2262969552863431 :=
  pratt 2262969552863431 6 [(2, 1), (3, 3), (5, 1), (17, 1), (190573, 1), (2587049, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2587049 | norm_num)

theorem pr3741163 : Nat.Prime 3741163 :=
  pratt 3741163 5 [(2, 1), (3, 1), (277, 1), (2251, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num)

theorem pr28490593 : Nat.Prime 28490593 :=
  pratt 28490593 7 [(2, 5), (3, 1), (13, 1), (37, 1), (617, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num)

theorem pr6438874019 : Nat.Prime 6438874019 :=
  pratt 6438874019 2 [(2, 1), (113, 1), (28490593, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> first | exact pr28490593 | norm_num)

theorem pr41376741771483049093991 : Nat.Prime 41376741771483049093991 :=
  pratt 41376741771483049093991 17 [(2, 1), (5, 1), (29, 1), (5923, 1), (3741163, 1), (6438874019, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr3741163 | exact pr6438874019 | norm_num)

theorem pr5630636321138153608821944346914534933070974315603 : Nat.Prime 5630636321138153608821944346914534933070974315603 :=
  pratt 5630636321138153608821944346914534933070974315603 2 [(2, 1), (23, 1), (31, 1), (42169937, 1), (2262969552863431, 1), (41376741771483049093991, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr42169937 | exact pr2262969552863431 | exact pr41376741771483049093991 | norm_num)

theorem pr584229543144425590863279870452054738821677074413059244387 : Nat.Prime 584229543144425590863279870452054738821677074413059244387 :=
  pratt 584229543144425590863279870452054738821677074413059244387 2 [(2, 1), (3, 1), (11, 1), (109, 1), (14423, 1), (5630636321138153608821944346914534933070974315603, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr5630636321138153608821944346914534933070974315603 | norm_num)

theorem pr2690348708834851828659464339622598321188676434345499380912026730927900195410487370561 : Nat.Prime 2690348708834851828659464339622598321188676434345499380912026730927900195410487370561 :=
  pratt 2690348708834851828659464339622598321188676434345499380912026730927900195410487370561 26 [(2, 6), (3, 1), (5, 1), (2079739, 1), (2306455028838733427, 1), (584229543144425590863279870452054738821677074413059244387, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr2079739 | exact pr2306455028838733427 | exact pr584229543144425590863279870452054738821677074413059244387 | norm_num)

theorem pr1222111121111111111122112212112222212211211112122212121212222111122121212212121112222222122111211221 : Nat.Prime 1222111121111111111122112212112222212211211112122212121212222111122121212212121112222222122111211221 :=
  pratt 1222111121111111111122112212112222212211211112122212121212222111122121212212121112222222122111211221 2 [(2, 2), (3, 1), (5, 1), (47, 1), (161084225461, 1), (2690348708834851828659464339622598321188676434345499380912026730927900195410487370561, 1)] (by decide +kernel) (by norm_num)
    (by intro qk hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr161084225461 | exact pr2690348708834851828659464339622598321188676434345499380912026730927900195410487370561 | norm_num)

theorem OMA.solution : OMA.R_oeis_a036229_R1.H1 := by
  intro n _ hn
  interval_cases n
  · exact ⟨2, pr2, by decide +kernel⟩
  · exact ⟨11, pr11, by decide +kernel⟩
  · exact ⟨211, pr211, by decide +kernel⟩
  · exact ⟨2111, pr2111, by decide +kernel⟩
  · exact ⟨12211, pr12211, by decide +kernel⟩
  · exact ⟨111121, pr111121, by decide +kernel⟩
  · exact ⟨1111211, pr1111211, by decide +kernel⟩
  · exact ⟨11221211, pr11221211, by decide +kernel⟩
  · exact ⟨111112121, pr111112121, by decide +kernel⟩
  · exact ⟨1111111121, pr1111111121, by decide +kernel⟩
  · exact ⟨11111121121, pr11111121121, by decide +kernel⟩
  · exact ⟨111111211111, pr111111211111, by decide +kernel⟩
  · exact ⟨1111111121221, pr1111111121221, by decide +kernel⟩
  · exact ⟨11111111112221, pr11111111112221, by decide +kernel⟩
  · exact ⟨111111112111121, pr111111112111121, by decide +kernel⟩
  · exact ⟨1111111112122111, pr1111111112122111, by decide +kernel⟩
  · exact ⟨21212222211211121, pr21212222211211121, by decide +kernel⟩
  · exact ⟨122111122222122221, pr122111122222122221, by decide +kernel⟩
  · exact ⟨1212211212221211211, pr1212211212221211211, by decide +kernel⟩
  · exact ⟨11111222122112211221, pr11111222122112211221, by decide +kernel⟩
  · exact ⟨221122121112122111221, pr221122121112122111221, by decide +kernel⟩
  · exact ⟨1212211212212221122211, pr1212211212212221122211, by decide +kernel⟩
  · exact ⟨22222212222211212211111, pr22222212222211212211111, by decide +kernel⟩
  · exact ⟨112221122212212121211221, pr112221122212212121211221, by decide +kernel⟩
  · exact ⟨1221212221112212221221111, pr1221212221112212221221111, by decide +kernel⟩
  · exact ⟨12122211111211122122111221, pr12122211111211122122111221, by decide +kernel⟩
  · exact ⟨212122111122222221112111121, pr212122111122222221112111121, by decide +kernel⟩
  · exact ⟨2211211222212222111122121121, pr2211211222212222111122121121, by decide +kernel⟩
  · exact ⟨12121221121121221111121122111, pr12121221121121221111121122111, by decide +kernel⟩
  · exact ⟨121222121221222211111212122211, pr121222121221222211111212122211, by decide +kernel⟩
  · exact ⟨2221221222212111221212212212211, pr2221221222212111221212212212211, by decide +kernel⟩
  · exact ⟨12211221121122122222112112212211, pr12211221121122122222112112212211, by decide +kernel⟩
  · exact ⟨112211212221221211122111221211111, pr112211212221221211122111221211111, by decide +kernel⟩
  · exact ⟨1111121121211111111111112212222111, pr1111121121211111111111112212222111, by decide +kernel⟩
  · exact ⟨22212122111212111122121222122221221, pr22212122111212111122121222122221221, by decide +kernel⟩
  · exact ⟨221212111112122222211221122211121221, pr221212111112122222211221122211121221, by decide +kernel⟩
  · exact ⟨1212112121222112222221212111111112221, pr1212112121222112222221212111111112221, by decide +kernel⟩
  · exact ⟨11222211212122222111122222122222211211, pr11222211212122222111122222122222211211, by decide +kernel⟩
  · exact ⟨211111111111111112222222212212112221221, pr211111111111111112222222212212112221221, by decide +kernel⟩
  · exact ⟨1112121222221122122222122112111222222221, pr1112121222221122122222122112111222222221, by decide +kernel⟩
  · exact ⟨12212221222211212221221211111211221122221, pr12212221222211212221221211111211221122221, by decide +kernel⟩
  · exact ⟨111111221212212222122111121121212211122121, pr111111221212212222122111121121212211122121, by decide +kernel⟩
  · exact ⟨1222112221122111211211211221222111211112121, pr1222112221122111211211211221222111211112121, by decide +kernel⟩
  · exact ⟨21212121121212212222221211111111222112112211, pr21212121121212212222221211111111222112112211, by decide +kernel⟩
  · exact ⟨111122211112112222221212112111222212222112121, pr111122211112112222221212112111222212222112121, by decide +kernel⟩
  · exact ⟨2222211212212221111111121221221221222122222221, pr2222211212212221111111121221221221222122222221, by decide +kernel⟩
  · exact ⟨12212122122211212111122221122112212111111211111, pr12212122122211212111122221122112212111111211111, by decide +kernel⟩
  · exact ⟨122122122121112222121112112221221111212112111221, pr122122122121112222121112112221221111212112111221, by decide +kernel⟩
  · exact ⟨2211211212212222221111222111221221111212212122221, pr2211211212212222221111222111221221111212212122221, by decide +kernel⟩
  · exact ⟨22111222221111221212111122122221211121122121121111, pr22111222221111221212111122122221211121122121121111, by decide +kernel⟩
  · exact ⟨111212112111121212222222111121221121212112112122111, pr111212112111121212222222111121221121212112112122111, by decide +kernel⟩
  · exact ⟨2221121212122212222221221121121112111112121211221221, pr2221121212122212222221221121121112111112121211221221, by decide +kernel⟩
  · exact ⟨11111222212111112111212121111121112121112122221111111, pr11111222212111112111212121111121112121112122221111111, by decide +kernel⟩
  · exact ⟨211212221111221121112122121221121111112112222212212211, pr211212221111221121112122121221121111112112222212212211, by decide +kernel⟩
  · exact ⟨2221221222112222122121111211212111122121212222222212221, pr2221221222112222122121111211212111122121212222222212221, by decide +kernel⟩
  · exact ⟨22222211222121221221122212211122211121112121112112112221, pr22222211222121221221122212211122211121112121112112112221, by decide +kernel⟩
  · exact ⟨121222122212212121221121111112121221112112121111221122121, pr121222122212212121221121111112121221112112121111221122121, by decide +kernel⟩
  · exact ⟨2212112122121122121112112121121222111112121212111122111121, pr2212112122121122121112112121121222111112121212111122111121, by decide +kernel⟩
  · exact ⟨21121211222111122221112111111211212122222222222211112211221, pr21121211222111122221112111111211212122222222222211112211221, by decide +kernel⟩
  · exact ⟨111221112121222222112212121121222111212221221111222111222121, pr111221112121222222112212121121222111212221221111222111222121, by decide +kernel⟩
  · exact ⟨2111112111121221221122112222112212211221222222222222221212211, pr2111112111121221221122112222112212211221222222222222221212211, by decide +kernel⟩
  · exact ⟨11212121212112111112211222221121122221122122111212222111121211, pr11212121212112111112211222221121122221122122111212222111121211, by decide +kernel⟩
  · exact ⟨121112111221111121112122122122112112221112211122111221222121111, pr121112111221111121112122122122112112221112211122111221222121111, by decide +kernel⟩
  · exact ⟨1111122222111121111222122122211111222211222222122222222212221111, pr1111122222111121111222122122211111222211222222122222222212221111, by decide +kernel⟩
  · exact ⟨12221221221222122211212212222111221121122221111211111221111112221, pr12221221221222122211212212222111221121122221111211111221111112221, by decide +kernel⟩
  · exact ⟨212221111211112122222212122211212121221111112122121221111111112111, pr212221111211112122222212122211212121221111112122121221111111112111, by decide +kernel⟩
  · exact ⟨1111222222121122121222222112221122122121121122112211112222211121211, pr1111222222121122121222222112221122122121121122112211112222211121211, by decide +kernel⟩
  · exact ⟨22211221212112222212112112222221112221212111211212121212222211122221, pr22211221212112222212112112222221112221212111211212121212222211122221, by decide +kernel⟩
  · exact ⟨112222222211122222122112112212112111221211121111111211112111222211211, pr112222222211122222122112112212112111221211121111111211112111222211211, by decide +kernel⟩
  · exact ⟨1222111211221212112211112222112111212122222111221222112222211111212111, pr1222111211221212112211112222112111212122222111221222112222211111212111, by decide +kernel⟩
  · exact ⟨11121212121221121111121121211111211121121222121211211211122222222212221, pr11121212121221121111121121211111211121121222121211211211122222222212221, by decide +kernel⟩
  · exact ⟨221112121211112111212222112122212222211122221111222222112211111112212221, pr221112121211112111212222112122212222211122221111222222112211111112212221, by decide +kernel⟩
  · exact ⟨1121122111122221222211212211121122221211111211211121122221111122122121221, pr1121122111122221222211212211121122221211111211211121122221111122122121221, by decide +kernel⟩
  · exact ⟨11211112221212112221112122222112212112121221212111221122221211111222111121, pr11211112221212112221112122222112212112121221212111221122221211111222111121, by decide +kernel⟩
  · exact ⟨221221112211112221121221212112222121212122122122111212222212212222121221121, pr221221112211112221121221212112222121212122122122111212222212212222121221121, by decide +kernel⟩
  · exact ⟨1121111112111112111221121112121121111121212221221122121222111121211122212111, pr1121111112111112111221121112121121111121212221221122121222111121211122212111, by decide +kernel⟩
  · exact ⟨21122212111212212122111212222221112212112221211112121212111221121212212111111, pr21122212111212212122111212222221112212112221211112121212111221121212212111111, by decide +kernel⟩
  · exact ⟨111211121111221112112222221122121222112111212211121121211221212112211121222211, pr111211121111221112112222221122121222112111212211121121211221212112211121222211, by decide +kernel⟩
  · exact ⟨2221121111122212212221221112111221211112212222222122211111211222112211211211121, pr2221121111122212212221221112111221211112212222222122211111211222112211211211121, by decide +kernel⟩
  · exact ⟨22222122212222112212122121221122212111112221211212222212222111111212221111221211, pr22222122212222112212122121221122212111112221211212222212222111111212221111221211, by decide +kernel⟩
  · exact ⟨221221222222212122111212221222111222211212222222121221222221211111112222211121211, pr221221222222212122111212221222111222211212222222121221222221211111112222211121211, by decide +kernel⟩
  · exact ⟨1221122222212112211122222221121222212221122212112212112121122121122122122122212111, pr1221122222212112211122222221121222212221122212112212112121122121122122122122212111, by decide +kernel⟩
  · exact ⟨11212221222111222111122112122122111211122111221111111111212211111221211211112211121, pr11212221222111222111122112122122111211122111221111111111212211111221211211112211121, by decide +kernel⟩
  · exact ⟨222122122221121122211222111212211211121122222122222222211122222112122121121212121121, pr222122122221121122211222111212211211121122222122222222211122222112122121121212121121, by decide +kernel⟩
  · exact ⟨2211221211221121211212112112122221221111111211112212121212222121111112111212211221121, pr2211221211221121211212112112122221221111111211112212121212222121111112111212211221121, by decide +kernel⟩
  · exact ⟨21121112111222222222221111112112121121112221122111122222122122211121121222111212212111, pr21121112111222222222221111112112121121112221122111122222122122211121121222111212212111, by decide +kernel⟩
  · exact ⟨122121221211211222221111121212221221222211111211112112111121221212222121221211222211121, pr122121221211211222221111121212221221222211111211112112111121221212222121221211222211121, by decide +kernel⟩
  · exact ⟨1122121112221121112222112121121121121212212111112122122122221122121111112221112212111121, pr1122121112221121112222112121121121121212212111112122122122221122121111112221112212111121, by decide +kernel⟩
  · exact ⟨22222222211211221121212122122111222112122221211221112222112111111121122111211121121221121, pr22222222211211221121212122122111222112122221211221112222112111111121122111211121121221121, by decide +kernel⟩
  · exact ⟨111111121121212112111222222211211221221122211211121211112121111212111211211112122222222111, pr111111121121212112111222222211211221221122211211121211112121111212111211211112122222222111, by decide +kernel⟩
  · exact ⟨2212112222222112111222212211212222121122211111222112112221222212121212221222111221111222121, pr2212112222222112111222212211212222121122211111222112112221222212121212221222111221111222121, by decide +kernel⟩
  · exact ⟨12212222111112122221212112211222211212221212222212211221122222212211222221211221222121122121, pr12212222111112122221212112211222211212221212222212211221122222212211222221211221222121122121, by decide +kernel⟩
  · exact ⟨112211122122222122111222111211111122212112211111112122211121122212122111112121121111121211111, pr112211122122222122111222111211111122212112211111112122211121122212122111112121121111121211111, by decide +kernel⟩
  · exact ⟨1212122212121212222211111112211121221112212211122122221112211122112221121112111111222222211121, pr1212122212121212222211111112211121221112212211122122221112211122112221121112111111222222211121, by decide +kernel⟩
  · exact ⟨12121122211112221111212212111121112121121211222111221212112221122111121122222221121122221112221, pr12121122211112221111212212111121112121121211222111221212112221122111121122222221121122221112221, by decide +kernel⟩
  · exact ⟨211122221112121211222111221122212222221212212112211111112212112221212221211122212111122212111221, pr211122221112121211222111221122212222221212212112211111112212112221212221211122212111122212111221, by decide +kernel⟩
  · exact ⟨2122211121122122111112122221222212221222122222111112221111111112211111212212112211112111122122121, pr2122211121122122111112122221222212221222122222111112221111111112211111212212112211112111122122121, by decide +kernel⟩
  · exact ⟨12222122112122121221112211122121221112111222111212111111111111112212111111111112121111212222221211, pr12222122112122121221112211122121221112111222111212111111111111112212111111111112121111212222221211, by decide +kernel⟩
  · exact ⟨111122112121112112222122211121222222222111222212221111212111212221122121111222111221112221221112111, pr111122112121112112222122211121222222222111222212221111212111212221122121111222111221112221221112111, by decide +kernel⟩
  · exact ⟨1222111121111111111122112212112222212211211112122212121212222111122121212212121112222222122111211221, pr1222111121111111111122112212112222212211211112122212121212222111122121212212121112222222122111211221, by decide +kernel⟩
