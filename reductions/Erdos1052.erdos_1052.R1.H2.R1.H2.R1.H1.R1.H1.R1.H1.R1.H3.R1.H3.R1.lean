import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-!
Split the ninth Fermat branch by the ordinary cyclotomic factors of
`2424833 ^ n.factorization 2424833 + 1`. In the first three cases, new
forced prime powers receive all their valuation from odd components:
the binary component has no contribution to any of these primes.
The last case requires `256 ∣ n.factorization 2424833`.

The order argument uses the same prime-power mechanism as in the parent
reduction. The dyadic exclusion at 128 follows the certificate of #43719.
The ordinary blocks are inspired by the separate 274177 case (note #224424).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17
  (neg_one_of_dvd neg_one_ne_one no_div)

private theorem prime_of_certificate {p g : ℕ} {F : List (ℕ × ℕ)}
    (hfac : p - 1 = (F.map (fun x => x.1 ^ x.2)).prod)
    (hpow : (g : ZMod p) ^ (p - 1) = 1)
    (hF : ∀ x ∈ F, x.1.Prime ∧ (g : ZMod p) ^ ((p - 1) / x.1) ≠ 1) :
    p.Prime := by
  refine lucas_primality p (g : ZMod p) hpow (fun q hq hd => ?_)
  rw [hfac] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hxprime, hxpow⟩ := hF x hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqy)
  exact heq.symm ▸ hxpow

private theorem prime_3896443 : Nat.Prime 3896443 := by
  refine prime_of_certificate (g := 3) (F := [(2, 1), (3, 2), (11, 2), (1789, 1)]) (by norm_num) ?_ ?_
  · rw [show 3896443 - 1 = 3896442 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (3896443 - 1) / (2 : ℕ) = 1948221 by norm_num]
      have h : ((3 : ℕ) : ZMod 3896443) ^ 1948221 = ((3896442 : ℕ) : ZMod 3896443) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (3896443 - 1) / (3 : ℕ) = 1298814 by norm_num]
      have h : ((3 : ℕ) : ZMod 3896443) ^ 1298814 = ((296334 : ℕ) : ZMod 3896443) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (3896443 - 1) / (11 : ℕ) = 354222 by norm_num]
      have h : ((3 : ℕ) : ZMod 3896443) ^ 354222 = ((1200660 : ℕ) : ZMod 3896443) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (3896443 - 1) / (1789 : ℕ) = 2178 by norm_num]
      have h : ((3 : ℕ) : ZMod 3896443) ^ 2178 = ((1629572 : ℕ) : ZMod 3896443) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_136841 : Nat.Prime 136841 := by
  refine prime_of_certificate (g := 3) (F := [(2, 3), (5, 1), (11, 1), (311, 1)]) (by norm_num) ?_ ?_
  · rw [show 136841 - 1 = 136840 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (136841 - 1) / (2 : ℕ) = 68420 by norm_num]
      have h : ((3 : ℕ) : ZMod 136841) ^ 68420 = ((136840 : ℕ) : ZMod 136841) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (136841 - 1) / (5 : ℕ) = 27368 by norm_num]
      have h : ((3 : ℕ) : ZMod 136841) ^ 27368 = ((50954 : ℕ) : ZMod 136841) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (136841 - 1) / (11 : ℕ) = 12440 by norm_num]
      have h : ((3 : ℕ) : ZMod 136841) ^ 12440 = ((83462 : ℕ) : ZMod 136841) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (136841 - 1) / (311 : ℕ) = 440 by norm_num]
      have h : ((3 : ℕ) : ZMod 136841) ^ 440 = ((8005 : ℕ) : ZMod 136841) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_521153 : Nat.Prime 521153 := by
  refine prime_of_certificate (g := 3) (F := [(2, 6), (17, 1), (479, 1)]) (by norm_num) ?_ ?_
  · rw [show 521153 - 1 = 521152 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (521153 - 1) / (2 : ℕ) = 260576 by norm_num]
      have h : ((3 : ℕ) : ZMod 521153) ^ 260576 = ((521152 : ℕ) : ZMod 521153) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (521153 - 1) / (17 : ℕ) = 30656 by norm_num]
      have h : ((3 : ℕ) : ZMod 521153) ^ 30656 = ((165881 : ℕ) : ZMod 521153) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (521153 - 1) / (479 : ℕ) = 1088 by norm_num]
      have h : ((3 : ℕ) : ZMod 521153) ^ 1088 = ((499166 : ℕ) : ZMod 521153) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_141753617 : Nat.Prime 141753617 := by
  refine prime_of_certificate (g := 5) (F := [(2, 4), (17, 1), (521153, 1)]) (by norm_num) ?_ ?_
  · rw [show 141753617 - 1 = 141753616 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (141753617 - 1) / (2 : ℕ) = 70876808 by norm_num]
      have h : ((5 : ℕ) : ZMod 141753617) ^ 70876808 = ((141753616 : ℕ) : ZMod 141753617) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (141753617 - 1) / (17 : ℕ) = 8338448 by norm_num]
      have h : ((5 : ℕ) : ZMod 141753617) ^ 8338448 = ((58708983 : ℕ) : ZMod 141753617) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_521153, ?_⟩
      rw [show (141753617 - 1) / (521153 : ℕ) = 272 by norm_num]
      have h : ((5 : ℕ) : ZMod 141753617) ^ 272 = ((31928892 : ℕ) : ZMod 141753617) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_28740737 : Nat.Prime 28740737 := by
  refine prime_of_certificate (g := 3) (F := [(2, 7), (151, 1), (1487, 1)]) (by norm_num) ?_ ?_
  · rw [show 28740737 - 1 = 28740736 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (28740737 - 1) / (2 : ℕ) = 14370368 by norm_num]
      have h : ((3 : ℕ) : ZMod 28740737) ^ 14370368 = ((28740736 : ℕ) : ZMod 28740737) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (28740737 - 1) / (151 : ℕ) = 190336 by norm_num]
      have h : ((3 : ℕ) : ZMod 28740737) ^ 190336 = ((16834010 : ℕ) : ZMod 28740737) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (28740737 - 1) / (1487 : ℕ) = 19328 by norm_num]
      have h : ((3 : ℕ) : ZMod 28740737) ^ 19328 = ((13600684 : ℕ) : ZMod 28740737) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_62343089 : Nat.Prime 62343089 := by
  refine prime_of_certificate (g := 3) (F := [(2, 4), (3896443, 1)]) (by norm_num) ?_ ?_
  · rw [show 62343089 - 1 = 62343088 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (62343089 - 1) / (2 : ℕ) = 31171544 by norm_num]
      have h : ((3 : ℕ) : ZMod 62343089) ^ 31171544 = ((62343088 : ℕ) : ZMod 62343089) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_3896443, ?_⟩
      rw [show (62343089 - 1) / (3896443 : ℕ) = 16 by norm_num]
      have h : ((3 : ℕ) : ZMod 62343089) ^ 16 = ((43046721 : ℕ) : ZMod 62343089) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_9647418577 : Nat.Prime 9647418577 := by
  refine prime_of_certificate (g := 7) (F := [(2, 4), (3, 1), (7229, 1), (27803, 1)]) (by norm_num) ?_ ?_
  · rw [show 9647418577 - 1 = 9647418576 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (9647418577 - 1) / (2 : ℕ) = 4823709288 by norm_num]
      have h : ((7 : ℕ) : ZMod 9647418577) ^ 4823709288 = ((9647418576 : ℕ) : ZMod 9647418577) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (9647418577 - 1) / (3 : ℕ) = 3215806192 by norm_num]
      have h : ((7 : ℕ) : ZMod 9647418577) ^ 3215806192 = ((8060658286 : ℕ) : ZMod 9647418577) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (9647418577 - 1) / (7229 : ℕ) = 1334544 by norm_num]
      have h : ((7 : ℕ) : ZMod 9647418577) ^ 1334544 = ((9105341650 : ℕ) : ZMod 9647418577) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (9647418577 - 1) / (27803 : ℕ) = 346992 by norm_num]
      have h : ((7 : ℕ) : ZMod 9647418577) ^ 346992 = ((2078647725 : ℕ) : ZMod 9647418577) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_43789121 : Nat.Prime 43789121 := by
  refine prime_of_certificate (g := 3) (F := [(2, 6), (5, 1), (136841, 1)]) (by norm_num) ?_ ?_
  · rw [show 43789121 - 1 = 43789120 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (43789121 - 1) / (2 : ℕ) = 21894560 by norm_num]
      have h : ((3 : ℕ) : ZMod 43789121) ^ 21894560 = ((43789120 : ℕ) : ZMod 43789121) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (43789121 - 1) / (5 : ℕ) = 8757824 by norm_num]
      have h : ((3 : ℕ) : ZMod 43789121) ^ 8757824 = ((37246853 : ℕ) : ZMod 43789121) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_136841, ?_⟩
      rw [show (43789121 - 1) / (136841 : ℕ) = 320 by norm_num]
      have h : ((3 : ℕ) : ZMod 43789121) ^ 320 = ((19459832 : ℕ) : ZMod 43789121) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_18144462977 : Nat.Prime 18144462977 := by
  refine prime_of_certificate (g := 3) (F := [(2, 7), (141753617, 1)]) (by norm_num) ?_ ?_
  · rw [show 18144462977 - 1 = 18144462976 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (18144462977 - 1) / (2 : ℕ) = 9072231488 by norm_num]
      have h : ((3 : ℕ) : ZMod 18144462977) ^ 9072231488 = ((18144462976 : ℕ) : ZMod 18144462977) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨prime_141753617, ?_⟩
      rw [show (18144462977 - 1) / (141753617 : ℕ) = 128 by norm_num]
      have h : ((3 : ℕ) : ZMod 18144462977) ^ 128 = ((6186678712 : ℕ) : ZMod 18144462977) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_530343671647873 : Nat.Prime 530343671647873 := by
  refine prime_of_certificate (g := 5) (F := [(2, 7), (3, 1), (2287, 1), (18307, 1), (32987, 1)]) (by norm_num) ?_ ?_
  · rw [show 530343671647873 - 1 = 530343671647872 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (530343671647873 - 1) / (2 : ℕ) = 265171835823936 by norm_num]
      have h : ((5 : ℕ) : ZMod 530343671647873) ^ 265171835823936 = ((530343671647872 : ℕ) : ZMod 530343671647873) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (530343671647873 - 1) / (3 : ℕ) = 176781223882624 by norm_num]
      have h : ((5 : ℕ) : ZMod 530343671647873) ^ 176781223882624 = ((506792596276405 : ℕ) : ZMod 530343671647873) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (530343671647873 - 1) / (2287 : ℕ) = 231894915456 by norm_num]
      have h : ((5 : ℕ) : ZMod 530343671647873) ^ 231894915456 = ((443786997075973 : ℕ) : ZMod 530343671647873) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (530343671647873 - 1) / (18307 : ℕ) = 28969447296 by norm_num]
      have h : ((5 : ℕ) : ZMod 530343671647873) ^ 28969447296 = ((199077107940740 : ℕ) : ZMod 530343671647873) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (530343671647873 - 1) / (32987 : ℕ) = 16077353856 by norm_num]
      have h : ((5 : ℕ) : ZMod 530343671647873) ^ 16077353856 = ((42654588072017 : ℕ) : ZMod 530343671647873) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_5619305729 : Nat.Prime 5619305729 := by
  refine prime_of_certificate (g := 3) (F := [(2, 8), (173, 1), (181, 1), (701, 1)]) (by norm_num) ?_ ?_
  · rw [show 5619305729 - 1 = 5619305728 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (5619305729 - 1) / (2 : ℕ) = 2809652864 by norm_num]
      have h : ((3 : ℕ) : ZMod 5619305729) ^ 2809652864 = ((5619305728 : ℕ) : ZMod 5619305729) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (5619305729 - 1) / (173 : ℕ) = 32481536 by norm_num]
      have h : ((3 : ℕ) : ZMod 5619305729) ^ 32481536 = ((181831854 : ℕ) : ZMod 5619305729) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (5619305729 - 1) / (181 : ℕ) = 31045888 by norm_num]
      have h : ((3 : ℕ) : ZMod 5619305729) ^ 31045888 = ((5615109149 : ℕ) : ZMod 5619305729) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (5619305729 - 1) / (701 : ℕ) = 8016128 by norm_num]
      have h : ((3 : ℕ) : ZMod 5619305729) ^ 8016128 = ((1292748339 : ℕ) : ZMod 5619305729) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem prime_151553 : Nat.Prime 151553 := by
  refine prime_of_certificate (g := 3) (F := [(2, 12), (37, 1)]) (by norm_num) ?_ ?_
  · rw [show 151553 - 1 = 151552 by norm_num]; push_cast; reduce_mod_char
  · intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨(by norm_num), ?_⟩
      rw [show (151553 - 1) / (2 : ℕ) = 75776 by norm_num]
      have h : ((3 : ℕ) : ZMod 151553) ^ 75776 = ((151552 : ℕ) : ZMod 151553) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · refine ⟨(by norm_num), ?_⟩
      rw [show (151553 - 1) / (37 : ℕ) = 4096 by norm_num]
      have h : ((3 : ℕ) : ZMod 151553) ^ 4096 = ((80754 : ℕ) : ZMod 151553) := by
        push_cast; reduce_mod_char
      rw [h]
      exact natCast_ne_one_zmod (by norm_num) (by norm_num)

private theorem seed_congruence {q a : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (ha : 512 ∣ a) (hd : q ∣ 2 ^ a + 1) : q % 1024 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, rfl⟩ := ha
  have hneg := neg_one_of_dvd hd
  have hpow : ((2 : ZMod q) ^ m) ^ 512 = -1 := by
    rw [← pow_mul, mul_comm]
    exact hneg
  have hord : orderOf ((2 : ZMod q) ^ m) = 2 ^ (9 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 9)
      (by rw [show (2 : ℕ) ^ 9 = 512 by norm_num, hpow]; exact neg_one_ne_one hq2)
      (by rw [show (2 : ℕ) ^ (9 + 1) = 512 * 2 by norm_num, pow_mul, hpow]; norm_num)
  have hnonzero : (2 : ZMod q) ^ m ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hpow
    exact one_ne_zero (neg_eq_zero.mp hpow.symm)
  obtain ⟨k, hk⟩ := hord ▸ ZMod.orderOf_dvd_card_sub_one hnonzero
  norm_num at hk
  omega

private theorem odd_supply {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h₂ : 2 ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hseed : ¬ q ∣ 2 ^ padicValNat 2 n + 1) :
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization q) =
      n.factorization q := by
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have h2M := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h₂, hn0⟩
  have hfact := congrArg (fun m : ℕ => m.factorization q) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn0] at hfact
  have hnot2 : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hz : (1 + 2 ^ n.factorization 2).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    simpa [Nat.factorization_def _ Nat.prime_two, add_comm] using hseed
  rw [← Finset.sum_erase_add _ _ h2M, hz] at hfact
  simpa only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot2, zero_add, add_zero]
    using hfact

private theorem block_4 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ p ∈ S, 2626 ≤ p)
    (hno : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (hP : 2424833 ∣ n) (h₂ : 2 ∣ n) (ha : 512 ∣ padicValNat 2 n)
    (he : n.factorization 2424833 % 8 = 4) :
    (28740737 ^ 4 ∣ n ∧ 4 ∣ n.factorization 28740737 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 28740737) =
        n.factorization 28740737) ∧
    (62343089 ^ 16 ∣ n ∧ 16 ∣ n.factorization 62343089 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 62343089) =
        n.factorization 62343089) ∧
    (9647418577 ^ 64 ∣ n ∧ 64 ∣ n.factorization 9647418577 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 9647418577) =
        n.factorization 9647418577) := by
  have hd28740737 : 28740737 ∣ n :=
    required_divisor hn prime_F9_1 hP (by norm_num)
      (dvd_pow_add_one_of_eq (q := 28740737) (b := 2424833) (k := 4) (by norm_num) (by push_cast; reduce_mod_char)) he
  have h28740737_1 : 1 ∣ n.factorization 28740737 := one_dvd _
  have h28740737_2 : 2 ∣ n.factorization 28740737 := by
    apply lift_power_of_two (d := 1) (by decide) h28740737_1
    exact excluded_residue_pair hn hS hge prime_28740737 hd28740737
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 3) (b := 28740737) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
  have h28740737_4 : 4 ∣ n.factorization 28740737 := by
    apply lift_power_of_two (d := 2) (by decide) h28740737_2
    exact excluded_residue_pair hn hS hge prime_28740737 hd28740737
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 5) (b := 28740737) (k := 2) (by norm_num) (by push_cast; reduce_mod_char))
  have hpow28740737 : 28740737 ^ 4 ∣ n :=
    power_divides hn prime_28740737 hd28740737 h28740737_4
  have hseed28740737 : ¬ 28740737 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    (by decide : 28740737 % 1024 ≠ 1) (seed_congruence prime_28740737 (by norm_num) ha hd)
  have hd62343089 : 62343089 ∣ n :=
    required_divisor hn prime_F9_1 hP (by norm_num)
      (dvd_pow_add_one_of_eq (q := 62343089) (b := 2424833) (k := 4) (by norm_num) (by push_cast; reduce_mod_char)) he
  have h62343089_1 : 1 ∣ n.factorization 62343089 := one_dvd _
  have h62343089_2 : 2 ∣ n.factorization 62343089 := by
    apply lift_power_of_two (d := 1) (by decide) h62343089_1
    exact excluded_residue_pair hn hS hge prime_62343089 hd62343089
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 3) (b := 62343089) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
  have h62343089_4 : 4 ∣ n.factorization 62343089 := by
    apply lift_power_of_two (d := 2) (by decide) h62343089_2
    exact excluded_residue hn prime_62343089 hd62343089 (q := 269) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 269) (b := 62343089) (k := 2) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 269 (by norm_num) (by norm_num) (by decide))
  have h62343089_8 : 8 ∣ n.factorization 62343089 := by
    apply lift_power_of_two (d := 4) (by decide) h62343089_4
    exact excluded_residue hn prime_62343089 hd62343089 (q := 17) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 17) (b := 62343089) (k := 4) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 17 (by norm_num) (by norm_num) (by decide))
  have h62343089_16 : 16 ∣ n.factorization 62343089 := by
    apply lift_power_of_two (d := 8) (by decide) h62343089_8
    exact excluded_residue hn prime_62343089 hd62343089 (q := 1297) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 1297) (b := 62343089) (k := 8) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 1297 (by norm_num) (by norm_num) (by decide))
  have hpow62343089 : 62343089 ^ 16 ∣ n :=
    power_divides hn prime_62343089 hd62343089 h62343089_16
  have hseed62343089 : ¬ 62343089 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    (by decide : 62343089 % 1024 ≠ 1) (seed_congruence prime_62343089 (by norm_num) ha hd)
  have hd9647418577 : 9647418577 ∣ n :=
    required_divisor hn prime_F9_1 hP (by norm_num)
      (dvd_pow_add_one_of_eq (q := 9647418577) (b := 2424833) (k := 4) (by norm_num) (by push_cast; reduce_mod_char)) he
  have h9647418577_1 : 1 ∣ n.factorization 9647418577 := one_dvd _
  have h9647418577_2 : 2 ∣ n.factorization 9647418577 := by
    apply lift_power_of_two (d := 1) (by decide) h9647418577_1
    exact excluded_residue_pair hn hS hge prime_9647418577 hd9647418577
      (r := 223) (q := 7) (by norm_num) (by norm_num) h223 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 7) (b := 9647418577) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
  have h9647418577_4 : 4 ∣ n.factorization 9647418577 := by
    apply lift_power_of_two (d := 2) (by decide) h9647418577_2
    exact excluded_residue_pair hn hS hge prime_9647418577 hd9647418577
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 5) (b := 9647418577) (k := 2) (by norm_num) (by push_cast; reduce_mod_char))
  have h9647418577_8 : 8 ∣ n.factorization 9647418577 := by
    apply lift_power_of_two (d := 4) (by decide) h9647418577_4
    exact excluded_residue hn prime_9647418577 hd9647418577 (q := 73) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 73) (b := 9647418577) (k := 4) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 73 (by norm_num) (by norm_num) (by decide))
  have h9647418577_16 : 16 ∣ n.factorization 9647418577 := by
    apply lift_power_of_two (d := 8) (by decide) h9647418577_8
    exact excluded_residue hn prime_9647418577 hd9647418577 (q := 17) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 17) (b := 9647418577) (k := 8) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 17 (by norm_num) (by norm_num) (by decide))
  have h9647418577_32 : 32 ∣ n.factorization 9647418577 := by
    apply lift_power_of_two (d := 16) (by decide) h9647418577_16
    exact excluded_residue hn prime_9647418577 hd9647418577 (q := 97) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 97) (b := 9647418577) (k := 16) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 97 (by norm_num) (by norm_num) (by decide))
  have h9647418577_64 : 64 ∣ n.factorization 9647418577 := by
    apply lift_power_of_two (d := 32) (by decide) h9647418577_32
    exact excluded_residue hn prime_9647418577 hd9647418577 (q := 257) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 257) (b := 9647418577) (k := 32) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 257 (by norm_num) (by norm_num) (by decide))
  have hpow9647418577 : 9647418577 ^ 64 ∣ n :=
    power_divides hn prime_9647418577 hd9647418577 h9647418577_64
  have hseed9647418577 : ¬ 9647418577 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    (by decide : 9647418577 % 1024 ≠ 1) (seed_congruence prime_9647418577 (by norm_num) ha hd)
  exact ⟨⟨hpow28740737, h28740737_4, odd_supply hn h₂ prime_28740737 (by norm_num) hseed28740737⟩,
    ⟨hpow62343089, h62343089_16, odd_supply hn h₂ prime_62343089 (by norm_num) hseed62343089⟩,
    ⟨hpow9647418577, h9647418577_64, odd_supply hn h₂ prime_9647418577 (by norm_num) hseed9647418577⟩⟩

private theorem block_16 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ p ∈ S, 2626 ≤ p)
    (hno : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hP : 2424833 ∣ n) (h₂ : 2 ∣ n) (ha : 512 ∣ padicValNat 2 n)
    (he : n.factorization 2424833 % 32 = 16) :
    (43789121 ^ 2 ∣ n ∧ 2 ∣ n.factorization 43789121 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 43789121) =
        n.factorization 43789121) ∧
    (18144462977 ^ 256 ∣ n ∧ 256 ∣ n.factorization 18144462977 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 18144462977) =
        n.factorization 18144462977) ∧
    (530343671647873 ^ 8 ∣ n ∧ 8 ∣ n.factorization 530343671647873 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 530343671647873) =
        n.factorization 530343671647873) := by
  have hd43789121 : 43789121 ∣ n :=
    required_divisor hn prime_F9_1 hP (by norm_num)
      (dvd_pow_add_one_of_eq (q := 43789121) (b := 2424833) (k := 16) (by norm_num) (by push_cast; reduce_mod_char)) he
  have h43789121_1 : 1 ∣ n.factorization 43789121 := one_dvd _
  have h43789121_2 : 2 ∣ n.factorization 43789121 := by
    apply lift_power_of_two (d := 1) (by decide) h43789121_1
    exact excluded_residue_pair hn hS hge prime_43789121 hd43789121
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 3) (b := 43789121) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
  have hpow43789121 : 43789121 ^ 2 ∣ n :=
    power_divides hn prime_43789121 hd43789121 h43789121_2
  have hseed43789121 : ¬ 43789121 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    (by decide : 43789121 % 1024 ≠ 1) (seed_congruence prime_43789121 (by norm_num) ha hd)
  have hd18144462977 : 18144462977 ∣ n :=
    required_divisor hn prime_F9_1 hP (by norm_num)
      (dvd_pow_add_one_of_eq (q := 18144462977) (b := 2424833) (k := 16) (by norm_num) (by push_cast; reduce_mod_char)) he
  have h18144462977_1 : 1 ∣ n.factorization 18144462977 := one_dvd _
  have h18144462977_2 : 2 ∣ n.factorization 18144462977 := by
    apply lift_power_of_two (d := 1) (by decide) h18144462977_1
    exact excluded_residue_pair hn hS hge prime_18144462977 hd18144462977
      (r := 5) (q := 3) (by norm_num) (by norm_num) h5 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 3) (b := 18144462977) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
  have h18144462977_4 : 4 ∣ n.factorization 18144462977 := by
    apply lift_power_of_two (d := 2) (by decide) h18144462977_2
    exact excluded_residue_pair hn hS hge prime_18144462977 hd18144462977
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 5) (b := 18144462977) (k := 2) (by norm_num) (by push_cast; reduce_mod_char))
  have h18144462977_8 : 8 ∣ n.factorization 18144462977 := by
    apply lift_power_of_two (d := 4) (by decide) h18144462977_4
    exact excluded_residue hn prime_18144462977 hd18144462977 (q := 641) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 641) (b := 18144462977) (k := 4) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 641 (by norm_num) (by norm_num) (by decide))
  have h18144462977_16 : 16 ∣ n.factorization 18144462977 := by
    apply lift_power_of_two (d := 8) (by decide) h18144462977_8
    exact excluded_residue hn prime_18144462977 hd18144462977 (q := 17) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 17) (b := 18144462977) (k := 8) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 17 (by norm_num) (by norm_num) (by decide))
  have h18144462977_32 : 32 ∣ n.factorization 18144462977 := by
    apply lift_power_of_two (d := 16) (by decide) h18144462977_16
    exact excluded_residue hn prime_18144462977 hd18144462977 (q := 97) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 97) (b := 18144462977) (k := 16) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 97 (by norm_num) (by norm_num) (by decide))
  have h18144462977_64 : 64 ∣ n.factorization 18144462977 := by
    apply lift_power_of_two (d := 32) (by decide) h18144462977_32
    exact excluded_residue hn prime_18144462977 hd18144462977 (q := 193) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 193) (b := 18144462977) (k := 32) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 193 (by norm_num) (by norm_num) (by decide))
  have h18144462977_128 : 128 ∣ n.factorization 18144462977 := by
    apply lift_power_of_two (d := 64) (by decide) h18144462977_64
    exact excluded_residue hn prime_18144462977 hd18144462977 (q := 769) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 769) (b := 18144462977) (k := 64) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 769 (by norm_num) (by norm_num) (by decide))
  have h18144462977_256 : 256 ∣ n.factorization 18144462977 := by
    apply lift_power_of_two (d := 128) (by decide) h18144462977_128
    exact excluded_residue hn prime_18144462977 hd18144462977 (q := 257) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 257) (b := 18144462977) (k := 128) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 257 (by norm_num) (by norm_num) (by decide))
  have hpow18144462977 : 18144462977 ^ 256 ∣ n :=
    power_divides hn prime_18144462977 hd18144462977 h18144462977_256
  have hseed18144462977 : ¬ 18144462977 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    (by decide : 18144462977 % 1024 ≠ 1) (seed_congruence prime_18144462977 (by norm_num) ha hd)
  have hd530343671647873 : 530343671647873 ∣ n :=
    required_divisor hn prime_F9_1 hP (by norm_num)
      (dvd_pow_add_one_of_eq (q := 530343671647873) (b := 2424833) (k := 16) (by norm_num) (by push_cast; reduce_mod_char)) he
  have h530343671647873_1 : 1 ∣ n.factorization 530343671647873 := one_dvd _
  have h530343671647873_2 : 2 ∣ n.factorization 530343671647873 := by
    apply lift_power_of_two (d := 1) (by decide) h530343671647873_1
    exact excluded_residue hn prime_530343671647873 hd530343671647873 (q := 17) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 17) (b := 530343671647873) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 17 (by norm_num) (by norm_num) (by decide))
  have h530343671647873_4 : 4 ∣ n.factorization 530343671647873 := by
    apply lift_power_of_two (d := 2) (by decide) h530343671647873_2
    exact excluded_residue_pair hn hS hge prime_530343671647873 hd530343671647873
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 5) (b := 530343671647873) (k := 2) (by norm_num) (by push_cast; reduce_mod_char))
  have h530343671647873_8 : 8 ∣ n.factorization 530343671647873 := by
    apply lift_power_of_two (d := 4) (by decide) h530343671647873_4
    exact excluded_residue hn prime_530343671647873 hd530343671647873 (q := 41) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 41) (b := 530343671647873) (k := 4) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 41 (by norm_num) (by norm_num) (by decide))
  have hpow530343671647873 : 530343671647873 ^ 8 ∣ n :=
    power_divides hn prime_530343671647873 hd530343671647873 h530343671647873_8
  have hseed530343671647873 : ¬ 530343671647873 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    (by decide : 530343671647873 % 1024 ≠ 1) (seed_congruence prime_530343671647873 (by norm_num) ha hd)
  exact ⟨⟨hpow43789121, h43789121_2, odd_supply hn h₂ prime_43789121 (by norm_num) hseed43789121⟩,
    ⟨hpow18144462977, h18144462977_256, odd_supply hn h₂ prime_18144462977 (by norm_num) hseed18144462977⟩,
    ⟨hpow530343671647873, h530343671647873_8, odd_supply hn h₂ prime_530343671647873 (by norm_num) hseed530343671647873⟩⟩

private theorem block_32 {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hno : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n)
    (hP : 2424833 ∣ n) (h₂ : 2 ∣ n) (ha : 512 ∣ padicValNat 2 n)
    (he : n.factorization 2424833 % 64 = 32) :
    (5619305729 ^ 16 ∣ n ∧ 16 ∣ n.factorization 5619305729 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 5619305729) =
        n.factorization 5619305729) := by
  have hd5619305729 : 5619305729 ∣ n :=
    required_divisor hn prime_F9_1 hP (by norm_num)
      (dvd_pow_add_one_of_eq (q := 5619305729) (b := 2424833) (k := 32) (by norm_num) (by push_cast; reduce_mod_char)) he
  have h5619305729_1 : 1 ∣ n.factorization 5619305729 := one_dvd _
  have h5619305729_2 : 2 ∣ n.factorization 5619305729 := by
    apply lift_power_of_two (d := 1) (by decide) h5619305729_1
    exact excluded_residue hn prime_5619305729 hd5619305729 (q := 59) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 59) (b := 5619305729) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 59 (by norm_num) (by norm_num) (by decide))
  have h5619305729_4 : 4 ∣ n.factorization 5619305729 := by
    apply lift_power_of_two (d := 2) (by decide) h5619305729_2
    exact excluded_residue hn prime_5619305729 hd5619305729 (q := 89) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 89) (b := 5619305729) (k := 2) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 89 (by norm_num) (by norm_num) (by decide))
  have h5619305729_8 : 8 ∣ n.factorization 5619305729 := by
    apply lift_power_of_two (d := 4) (by decide) h5619305729_4
    exact excluded_residue hn prime_5619305729 hd5619305729 (q := 401) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 401) (b := 5619305729) (k := 4) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 401 (by norm_num) (by norm_num) (by decide))
  have h5619305729_16 : 16 ∣ n.factorization 5619305729 := by
    apply lift_power_of_two (d := 8) (by decide) h5619305729_8
    exact excluded_residue hn prime_5619305729 hd5619305729 (q := 17) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 17) (b := 5619305729) (k := 8) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 17 (by norm_num) (by norm_num) (by decide))
  have hpow5619305729 : 5619305729 ^ 16 ∣ n :=
    power_divides hn prime_5619305729 hd5619305729 h5619305729_16
  have hseed5619305729 : ¬ 5619305729 ∣ 2 ^ padicValNat 2 n + 1 := fun hd =>
    (by decide : 5619305729 % 1024 ≠ 1) (seed_congruence prime_5619305729 (by norm_num) ha hd)
  exact ⟨hpow5619305729, h5619305729_16, odd_supply hn h₂ prime_5619305729 (by norm_num) hseed5619305729⟩

private theorem block_64 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ p ∈ S, 2626 ≤ p)
    (hno : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n)
    (h19 : 19 ∣ n)
    (hP : 2424833 ∣ n) (h₂ : 2 ∣ n) (ha : 512 ∣ padicValNat 2 n)
    (he : n.factorization 2424833 % 128 = 64) :
    (151553 ^ 8 ∣ n ∧ 8 ∣ n.factorization 151553 ∧
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 151553) =
        n.factorization 151553) := by
  have hd151553 : 151553 ∣ n :=
    required_divisor hn prime_F9_1 hP (by norm_num)
      (dvd_pow_add_one_of_eq (q := 151553) (b := 2424833) (k := 64) (by norm_num) (by push_cast; reduce_mod_char)) he
  have h151553_1 : 1 ∣ n.factorization 151553 := one_dvd _
  have h151553_2 : 2 ∣ n.factorization 151553 := by
    apply lift_power_of_two (d := 1) (by decide) h151553_1
    exact excluded_residue hn prime_151553 hd151553 (q := 13) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 13) (b := 151553) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 13 (by norm_num) (by norm_num) (by decide))
  have h151553_4 : 4 ∣ n.factorization 151553 := by
    apply lift_power_of_two (d := 2) (by decide) h151553_2
    exact excluded_residue_pair hn hS hge prime_151553 hd151553
      (r := 19) (q := 5) (by norm_num) (by norm_num) h19 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 5) (b := 151553) (k := 2) (by norm_num) (by push_cast; reduce_mod_char))
  have h151553_8 : 8 ∣ n.factorization 151553 := by
    apply lift_power_of_two (d := 4) (by decide) h151553_4
    exact excluded_residue hn prime_151553 hd151553 (q := 17) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 17) (b := 151553) (k := 4) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 17 (by norm_num) (by norm_num) (by decide))
  have hpow151553 : 151553 ^ 8 ∣ n :=
    power_divides hn prime_151553 hd151553 h151553_8
  have hseed151553 : ¬ 151553 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hZ : ((2 : ZMod 151553) ^ 512) ^ 37 = 1 := by reduce_mod_char
    have hNZ : ((2 ^ 512) ^ 37 : ℕ) % 151553 = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff' ((2 ^ 512) ^ 37 : ℕ) 1 151553).mp
        (by push_cast; exact hZ)
      simpa only [Nat.mod_eq_of_lt (show 1 < 151553 by decide)] using h
    exact fun hd => no_div (by decide) (t := 37) (by decide) hNZ ha hd
  exact ⟨hpow151553, h151553_8, odd_supply hn h₂ prime_151553 (by norm_num) hseed151553⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    (n.factorization 2424833 % 8 = 4 ∧
      (28740737 ^ 4 ∣ n ∧ 4 ∣ n.factorization 28740737 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 28740737) =
          n.factorization 28740737) ∧
      (62343089 ^ 16 ∣ n ∧ 16 ∣ n.factorization 62343089 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 62343089) =
          n.factorization 62343089) ∧
      (9647418577 ^ 64 ∣ n ∧ 64 ∣ n.factorization 9647418577 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 9647418577) =
          n.factorization 9647418577)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    (n.factorization 2424833 % 32 = 16 ∧
      (43789121 ^ 2 ∣ n ∧ 2 ∣ n.factorization 43789121 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 43789121) =
          n.factorization 43789121) ∧
      (18144462977 ^ 256 ∣ n ∧ 256 ∣ n.factorization 18144462977 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 18144462977) =
          n.factorization 18144462977) ∧
      (530343671647873 ^ 8 ∣ n ∧ 8 ∣ n.factorization 530343671647873 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 530343671647873) =
          n.factorization 530343671647873)) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    ((n.factorization 2424833 % 64 = 32 ∧
      (5619305729 ^ 16 ∣ n ∧ 16 ∣ n.factorization 5619305729 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 5619305729) =
          n.factorization 5619305729)) ∨
     (n.factorization 2424833 % 128 = 64 ∧
      (151553 ^ 8 ∣ n ∧ 8 ∣ n.factorization 151553 ∧
        (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 151553) =
          n.factorization 151553))) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 1024 = 512 →
    2424833 ^ 4 ∣ n → n.factorization 2424833 % 16 ≠ 8 →
    256 ∣ n.factorization 2424833 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩ ⟨A₄, h₄⟩
  refine ⟨max (max A₁ A₂) (max A₃ A₄), ?_⟩
  intro n hn hsq S hS hSlo hadm h4 h3 h5 h7 h19 hsup h16 h64 h31 hlist h223 h607
    h48 hthick hc2 hc44 hge hsmall h512 hP he8
  have hno : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n := by
    intro q hq hqlo hqnot hqn
    apply hqnot
    simpa using hlist q hq hqn hqlo
  have hPd : 2424833 ∣ n := (dvd_pow_self _ (by decide : 4 ≠ 0)).trans hP
  have ha : 512 ∣ padicValNat 2 n := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd _ (show 512 ∣ 1024 by decide), h512]
  have h2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization
    (sum_udiv_of_isUnitaryPerfect hn).1.ne').2 (by
      rw [Nat.factorization_def _ Nat.prime_two]
      exact (by decide : 1 ≤ 48).trans h48)
  have he1 : n.factorization 2424833 % 2 ≠ 1 :=
    excluded_residue hn prime_F9_1 hPd (q := 107) (d := 1) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 107) (b := 2424833) (k := 1) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 107 (by norm_num) (by norm_num) (by decide))
  have he2 : n.factorization 2424833 % 4 ≠ 2 :=
    excluded_residue hn prime_F9_1 hPd (q := 13) (d := 2) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 13) (b := 2424833) (k := 2) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 13 (by norm_num) (by norm_num) (by decide))
  have he128 : n.factorization 2424833 % 256 ≠ 128 :=
    excluded_residue hn prime_F9_1 hPd (q := 257) (d := 128) (by norm_num)
      (dvd_pow_add_one_of_eq (q := 257) (b := 2424833) (k := 128) (by norm_num) (by push_cast; reduce_mod_char))
      (hno 257 (by norm_num) (by norm_num) (by decide))
  have e2 : 2 ∣ n.factorization 2424833 :=
    lift_power_of_two (d := 1) (by decide) (one_dvd _) he1
  have e4 : 4 ∣ n.factorization 2424833 :=
    lift_power_of_two (d := 2) (by decide) e2 he2
  by_cases hcase4 : n.factorization 2424833 % 8 = 4
  · have result := h₁ n hn hsq S hS hSlo hadm h4 h3 h5 h7 h19 hsup h16 h64 h31 hlist
        h223 h607 h48 hthick hc2 hc44 hge hsmall h512 hP he8
        ⟨hcase4, block_4 hn hS hge hno h5 h19 h223 hPd h2 ha hcase4⟩
    exact result.trans ((le_max_left A₁ A₂).trans (le_max_left _ _))
  have e8 : 8 ∣ n.factorization 2424833 :=
    lift_power_of_two (d := 4) (by decide) e4 hcase4
  have e16 : 16 ∣ n.factorization 2424833 :=
    lift_power_of_two (d := 8) (by decide) e8 he8
  by_cases hcase16 : n.factorization 2424833 % 32 = 16
  · have result := h₂ n hn hsq S hS hSlo hadm h4 h3 h5 h7 h19 hsup h16 h64 h31 hlist
        h223 h607 h48 hthick hc2 hc44 hge hsmall h512 hP he8
        ⟨hcase16, block_16 hn hS hge hno h5 h19 hPd h2 ha hcase16⟩
    exact result.trans ((le_max_right A₁ A₂).trans (le_max_left _ _))
  have e32 : 32 ∣ n.factorization 2424833 :=
    lift_power_of_two (d := 16) (by decide) e16 hcase16
  by_cases hcase32 : n.factorization 2424833 % 64 = 32
  · have result := h₃ n hn hsq S hS hSlo hadm h4 h3 h5 h7 h19 hsup h16 h64 h31 hlist
        h223 h607 h48 hthick hc2 hc44 hge hsmall h512 hP he8
        (Or.inl ⟨hcase32, block_32 hn hno hPd h2 ha hcase32⟩)
    exact result.trans ((le_max_left A₃ A₄).trans (le_max_right _ _))
  have e64 : 64 ∣ n.factorization 2424833 :=
    lift_power_of_two (d := 32) (by decide) e32 hcase32
  by_cases hcase64 : n.factorization 2424833 % 128 = 64
  · have result := h₃ n hn hsq S hS hSlo hadm h4 h3 h5 h7 h19 hsup h16 h64 h31 hlist
        h223 h607 h48 hthick hc2 hc44 hge hsmall h512 hP he8
        (Or.inr ⟨hcase64, block_64 hn hS hge hno h19 hPd h2 ha hcase64⟩)
    exact result.trans ((le_max_left A₃ A₄).trans (le_max_right _ _))
  have e128 : 128 ∣ n.factorization 2424833 :=
    lift_power_of_two (d := 64) (by decide) e64 hcase64
  have e256 : 256 ∣ n.factorization 2424833 :=
    lift_power_of_two (d := 128) (by decide) e128 he128
  have result := h₄ n hn hsq S hS hSlo hadm h4 h3 h5 h7 h19 hsup h16 h64 h31 hlist
    h223 h607 h48 hthick hc2 hc44 hge hsmall h512 hP he8 e256
  exact result.trans ((le_max_right A₃ A₄).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
