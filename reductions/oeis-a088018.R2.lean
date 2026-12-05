import OMAStatements.S_oeis_a088018

-- Reduction oeis-a088018.R2 of A088018: Number of twin-prime pairs between n and 2n (inclusive).
-- Credit: @hafidh561
--
-- Split: every `n <= 100000` is proved here without hypotheses, by an explicit
-- covering chain of twin-prime pairs (the interval `[(p+3)/2, p]` of each pair
-- `p, p+2` covers part of `[7, 100000]`; the chain is contiguous). H1/H2 are the
-- even and odd halves of the remaining tail `n > 100000`, a case split.

namespace OMA.R_oeis_a088018_R2

private lemma blk0 (n : ℕ) (h1 : 7 ≤ n) (h2 : n ≤ 11) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1 (n : ℕ) (h1 : 10 ≤ n) (h2 : n ≤ 17) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk2 (n : ℕ) (h1 : 16 ≤ n) (h2 : n ≤ 29) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk3 (n : ℕ) (h1 : 22 ≤ n) (h2 : n ≤ 41) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk4 (n : ℕ) (h1 : 31 ≤ n) (h2 : n ≤ 59) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk5 (n : ℕ) (h1 : 37 ≤ n) (h2 : n ≤ 71) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk6 (n : ℕ) (h1 : 52 ≤ n) (h2 : n ≤ 101) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨101, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk7 (n : ℕ) (h1 : 55 ≤ n) (h2 : n ≤ 107) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨107, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk8 (n : ℕ) (h1 : 70 ≤ n) (h2 : n ≤ 137) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨137, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk9 (n : ℕ) (h1 : 76 ≤ n) (h2 : n ≤ 149) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨149, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk10 (n : ℕ) (h1 : 91 ≤ n) (h2 : n ≤ 179) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨179, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk11 (n : ℕ) (h1 : 97 ≤ n) (h2 : n ≤ 191) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨191, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk12 (n : ℕ) (h1 : 100 ≤ n) (h2 : n ≤ 197) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨197, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk13 (n : ℕ) (h1 : 115 ≤ n) (h2 : n ≤ 227) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨227, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk14 (n : ℕ) (h1 : 121 ≤ n) (h2 : n ≤ 239) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨239, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk15 (n : ℕ) (h1 : 136 ≤ n) (h2 : n ≤ 269) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨269, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk16 (n : ℕ) (h1 : 142 ≤ n) (h2 : n ≤ 281) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨281, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk17 (n : ℕ) (h1 : 157 ≤ n) (h2 : n ≤ 311) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨311, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk18 (n : ℕ) (h1 : 175 ≤ n) (h2 : n ≤ 347) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨347, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk19 (n : ℕ) (h1 : 211 ≤ n) (h2 : n ≤ 419) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨419, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk20 (n : ℕ) (h1 : 217 ≤ n) (h2 : n ≤ 431) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨431, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk21 (n : ℕ) (h1 : 232 ≤ n) (h2 : n ≤ 461) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨461, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk22 (n : ℕ) (h1 : 262 ≤ n) (h2 : n ≤ 521) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨521, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk23 (n : ℕ) (h1 : 286 ≤ n) (h2 : n ≤ 569) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨569, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk24 (n : ℕ) (h1 : 301 ≤ n) (h2 : n ≤ 599) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨599, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk25 (n : ℕ) (h1 : 310 ≤ n) (h2 : n ≤ 617) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨617, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk26 (n : ℕ) (h1 : 322 ≤ n) (h2 : n ≤ 641) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨641, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk27 (n : ℕ) (h1 : 331 ≤ n) (h2 : n ≤ 659) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨659, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk28 (n : ℕ) (h1 : 406 ≤ n) (h2 : n ≤ 809) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨809, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk29 (n : ℕ) (h1 : 412 ≤ n) (h2 : n ≤ 821) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨821, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk30 (n : ℕ) (h1 : 415 ≤ n) (h2 : n ≤ 827) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨827, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk31 (n : ℕ) (h1 : 430 ≤ n) (h2 : n ≤ 857) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨857, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk32 (n : ℕ) (h1 : 442 ≤ n) (h2 : n ≤ 881) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨881, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk33 (n : ℕ) (h1 : 511 ≤ n) (h2 : n ≤ 1019) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1019, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk34 (n : ℕ) (h1 : 517 ≤ n) (h2 : n ≤ 1031) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1031, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk35 (n : ℕ) (h1 : 526 ≤ n) (h2 : n ≤ 1049) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1049, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk36 (n : ℕ) (h1 : 532 ≤ n) (h2 : n ≤ 1061) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1061, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk37 (n : ℕ) (h1 : 547 ≤ n) (h2 : n ≤ 1091) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1091, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk38 (n : ℕ) (h1 : 577 ≤ n) (h2 : n ≤ 1151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk39 (n : ℕ) (h1 : 616 ≤ n) (h2 : n ≤ 1229) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1229, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk40 (n : ℕ) (h1 : 640 ≤ n) (h2 : n ≤ 1277) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1277, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk41 (n : ℕ) (h1 : 646 ≤ n) (h2 : n ≤ 1289) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1289, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk42 (n : ℕ) (h1 : 652 ≤ n) (h2 : n ≤ 1301) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1301, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk43 (n : ℕ) (h1 : 661 ≤ n) (h2 : n ≤ 1319) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1319, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk44 (n : ℕ) (h1 : 715 ≤ n) (h2 : n ≤ 1427) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1427, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk45 (n : ℕ) (h1 : 727 ≤ n) (h2 : n ≤ 1451) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1451, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk46 (n : ℕ) (h1 : 742 ≤ n) (h2 : n ≤ 1481) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1481, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk47 (n : ℕ) (h1 : 745 ≤ n) (h2 : n ≤ 1487) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1487, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk48 (n : ℕ) (h1 : 805 ≤ n) (h2 : n ≤ 1607) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1607, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk49 (n : ℕ) (h1 : 811 ≤ n) (h2 : n ≤ 1619) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1619, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk50 (n : ℕ) (h1 : 835 ≤ n) (h2 : n ≤ 1667) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1667, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk51 (n : ℕ) (h1 : 850 ≤ n) (h2 : n ≤ 1697) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1697, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk52 (n : ℕ) (h1 : 862 ≤ n) (h2 : n ≤ 1721) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1721, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk53 (n : ℕ) (h1 : 895 ≤ n) (h2 : n ≤ 1787) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1787, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk54 (n : ℕ) (h1 : 937 ≤ n) (h2 : n ≤ 1871) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1871, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk55 (n : ℕ) (h1 : 940 ≤ n) (h2 : n ≤ 1877) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1877, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk56 (n : ℕ) (h1 : 967 ≤ n) (h2 : n ≤ 1931) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1931, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk57 (n : ℕ) (h1 : 976 ≤ n) (h2 : n ≤ 1949) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1949, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk58 (n : ℕ) (h1 : 1000 ≤ n) (h2 : n ≤ 1997) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨1997, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk59 (n : ℕ) (h1 : 1015 ≤ n) (h2 : n ≤ 2027) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2027, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk60 (n : ℕ) (h1 : 1042 ≤ n) (h2 : n ≤ 2081) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2081, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk61 (n : ℕ) (h1 : 1045 ≤ n) (h2 : n ≤ 2087) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2087, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk62 (n : ℕ) (h1 : 1057 ≤ n) (h2 : n ≤ 2111) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2111, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk63 (n : ℕ) (h1 : 1066 ≤ n) (h2 : n ≤ 2129) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2129, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk64 (n : ℕ) (h1 : 1072 ≤ n) (h2 : n ≤ 2141) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2141, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk65 (n : ℕ) (h1 : 1120 ≤ n) (h2 : n ≤ 2237) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2237, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk66 (n : ℕ) (h1 : 1135 ≤ n) (h2 : n ≤ 2267) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2267, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk67 (n : ℕ) (h1 : 1156 ≤ n) (h2 : n ≤ 2309) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2309, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk68 (n : ℕ) (h1 : 1171 ≤ n) (h2 : n ≤ 2339) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2339, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk69 (n : ℕ) (h1 : 1192 ≤ n) (h2 : n ≤ 2381) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2381, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk70 (n : ℕ) (h1 : 1276 ≤ n) (h2 : n ≤ 2549) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2549, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk71 (n : ℕ) (h1 : 1297 ≤ n) (h2 : n ≤ 2591) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2591, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk72 (n : ℕ) (h1 : 1330 ≤ n) (h2 : n ≤ 2657) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2657, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk73 (n : ℕ) (h1 : 1345 ≤ n) (h2 : n ≤ 2687) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2687, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk74 (n : ℕ) (h1 : 1357 ≤ n) (h2 : n ≤ 2711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk75 (n : ℕ) (h1 : 1366 ≤ n) (h2 : n ≤ 2729) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2729, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk76 (n : ℕ) (h1 : 1396 ≤ n) (h2 : n ≤ 2789) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2789, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk77 (n : ℕ) (h1 : 1402 ≤ n) (h2 : n ≤ 2801) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2801, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk78 (n : ℕ) (h1 : 1486 ≤ n) (h2 : n ≤ 2969) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2969, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk79 (n : ℕ) (h1 : 1501 ≤ n) (h2 : n ≤ 2999) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨2999, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk80 (n : ℕ) (h1 : 1561 ≤ n) (h2 : n ≤ 3119) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3119, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk81 (n : ℕ) (h1 : 1585 ≤ n) (h2 : n ≤ 3167) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3167, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk82 (n : ℕ) (h1 : 1627 ≤ n) (h2 : n ≤ 3251) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3251, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk83 (n : ℕ) (h1 : 1630 ≤ n) (h2 : n ≤ 3257) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3257, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk84 (n : ℕ) (h1 : 1651 ≤ n) (h2 : n ≤ 3299) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3299, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk85 (n : ℕ) (h1 : 1666 ≤ n) (h2 : n ≤ 3329) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3329, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk86 (n : ℕ) (h1 : 1681 ≤ n) (h2 : n ≤ 3359) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3359, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk87 (n : ℕ) (h1 : 1687 ≤ n) (h2 : n ≤ 3371) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3371, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk88 (n : ℕ) (h1 : 1696 ≤ n) (h2 : n ≤ 3389) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3389, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk89 (n : ℕ) (h1 : 1732 ≤ n) (h2 : n ≤ 3461) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3461, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk90 (n : ℕ) (h1 : 1735 ≤ n) (h2 : n ≤ 3467) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3467, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk91 (n : ℕ) (h1 : 1765 ≤ n) (h2 : n ≤ 3527) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3527, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk92 (n : ℕ) (h1 : 1771 ≤ n) (h2 : n ≤ 3539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk93 (n : ℕ) (h1 : 1780 ≤ n) (h2 : n ≤ 3557) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3557, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk94 (n : ℕ) (h1 : 1792 ≤ n) (h2 : n ≤ 3581) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3581, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk95 (n : ℕ) (h1 : 1837 ≤ n) (h2 : n ≤ 3671) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3671, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk96 (n : ℕ) (h1 : 1885 ≤ n) (h2 : n ≤ 3767) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3767, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk97 (n : ℕ) (h1 : 1912 ≤ n) (h2 : n ≤ 3821) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3821, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk98 (n : ℕ) (h1 : 1927 ≤ n) (h2 : n ≤ 3851) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3851, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk99 (n : ℕ) (h1 : 1960 ≤ n) (h2 : n ≤ 3917) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3917, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk100 (n : ℕ) (h1 : 1966 ≤ n) (h2 : n ≤ 3929) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨3929, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk101 (n : ℕ) (h1 : 2002 ≤ n) (h2 : n ≤ 4001) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4001, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk102 (n : ℕ) (h1 : 2011 ≤ n) (h2 : n ≤ 4019) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4019, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk103 (n : ℕ) (h1 : 2026 ≤ n) (h2 : n ≤ 4049) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4049, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk104 (n : ℕ) (h1 : 2047 ≤ n) (h2 : n ≤ 4091) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4091, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk105 (n : ℕ) (h1 : 2065 ≤ n) (h2 : n ≤ 4127) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4127, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk106 (n : ℕ) (h1 : 2080 ≤ n) (h2 : n ≤ 4157) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4157, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk107 (n : ℕ) (h1 : 2110 ≤ n) (h2 : n ≤ 4217) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4217, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk108 (n : ℕ) (h1 : 2116 ≤ n) (h2 : n ≤ 4229) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4229, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk109 (n : ℕ) (h1 : 2122 ≤ n) (h2 : n ≤ 4241) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4241, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk110 (n : ℕ) (h1 : 2131 ≤ n) (h2 : n ≤ 4259) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4259, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk111 (n : ℕ) (h1 : 2137 ≤ n) (h2 : n ≤ 4271) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4271, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk112 (n : ℕ) (h1 : 2170 ≤ n) (h2 : n ≤ 4337) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4337, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk113 (n : ℕ) (h1 : 2212 ≤ n) (h2 : n ≤ 4421) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4421, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk114 (n : ℕ) (h1 : 2242 ≤ n) (h2 : n ≤ 4481) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4481, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk115 (n : ℕ) (h1 : 2260 ≤ n) (h2 : n ≤ 4517) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4517, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk116 (n : ℕ) (h1 : 2275 ≤ n) (h2 : n ≤ 4547) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4547, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk117 (n : ℕ) (h1 : 2320 ≤ n) (h2 : n ≤ 4637) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4637, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk118 (n : ℕ) (h1 : 2326 ≤ n) (h2 : n ≤ 4649) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4649, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk119 (n : ℕ) (h1 : 2362 ≤ n) (h2 : n ≤ 4721) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4721, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk120 (n : ℕ) (h1 : 2395 ≤ n) (h2 : n ≤ 4787) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4787, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk121 (n : ℕ) (h1 : 2401 ≤ n) (h2 : n ≤ 4799) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4799, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk122 (n : ℕ) (h1 : 2467 ≤ n) (h2 : n ≤ 4931) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4931, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk123 (n : ℕ) (h1 : 2485 ≤ n) (h2 : n ≤ 4967) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨4967, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk124 (n : ℕ) (h1 : 2506 ≤ n) (h2 : n ≤ 5009) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5009, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk125 (n : ℕ) (h1 : 2512 ≤ n) (h2 : n ≤ 5021) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5021, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk126 (n : ℕ) (h1 : 2551 ≤ n) (h2 : n ≤ 5099) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5099, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk127 (n : ℕ) (h1 : 2617 ≤ n) (h2 : n ≤ 5231) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5231, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk128 (n : ℕ) (h1 : 2641 ≤ n) (h2 : n ≤ 5279) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5279, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk129 (n : ℕ) (h1 : 2710 ≤ n) (h2 : n ≤ 5417) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5417, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk130 (n : ℕ) (h1 : 2722 ≤ n) (h2 : n ≤ 5441) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5441, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk131 (n : ℕ) (h1 : 2740 ≤ n) (h2 : n ≤ 5477) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5477, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk132 (n : ℕ) (h1 : 2752 ≤ n) (h2 : n ≤ 5501) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5501, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk133 (n : ℕ) (h1 : 2761 ≤ n) (h2 : n ≤ 5519) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5519, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk134 (n : ℕ) (h1 : 2821 ≤ n) (h2 : n ≤ 5639) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5639, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk135 (n : ℕ) (h1 : 2827 ≤ n) (h2 : n ≤ 5651) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5651, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk136 (n : ℕ) (h1 : 2830 ≤ n) (h2 : n ≤ 5657) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5657, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk137 (n : ℕ) (h1 : 2872 ≤ n) (h2 : n ≤ 5741) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5741, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk138 (n : ℕ) (h1 : 2926 ≤ n) (h2 : n ≤ 5849) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5849, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk139 (n : ℕ) (h1 : 2935 ≤ n) (h2 : n ≤ 5867) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5867, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk140 (n : ℕ) (h1 : 2941 ≤ n) (h2 : n ≤ 5879) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨5879, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk141 (n : ℕ) (h1 : 3046 ≤ n) (h2 : n ≤ 6089) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6089, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk142 (n : ℕ) (h1 : 3067 ≤ n) (h2 : n ≤ 6131) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6131, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk143 (n : ℕ) (h1 : 3100 ≤ n) (h2 : n ≤ 6197) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6197, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk144 (n : ℕ) (h1 : 3136 ≤ n) (h2 : n ≤ 6269) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6269, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk145 (n : ℕ) (h1 : 3151 ≤ n) (h2 : n ≤ 6299) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6299, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk146 (n : ℕ) (h1 : 3181 ≤ n) (h2 : n ≤ 6359) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6359, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk147 (n : ℕ) (h1 : 3226 ≤ n) (h2 : n ≤ 6449) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6449, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk148 (n : ℕ) (h1 : 3277 ≤ n) (h2 : n ≤ 6551) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6551, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk149 (n : ℕ) (h1 : 3286 ≤ n) (h2 : n ≤ 6569) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6569, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk150 (n : ℕ) (h1 : 3331 ≤ n) (h2 : n ≤ 6659) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6659, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk151 (n : ℕ) (h1 : 3346 ≤ n) (h2 : n ≤ 6689) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6689, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk152 (n : ℕ) (h1 : 3352 ≤ n) (h2 : n ≤ 6701) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6701, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk153 (n : ℕ) (h1 : 3382 ≤ n) (h2 : n ≤ 6761) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6761, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk154 (n : ℕ) (h1 : 3391 ≤ n) (h2 : n ≤ 6779) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6779, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk155 (n : ℕ) (h1 : 3397 ≤ n) (h2 : n ≤ 6791) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6791, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk156 (n : ℕ) (h1 : 3415 ≤ n) (h2 : n ≤ 6827) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6827, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk157 (n : ℕ) (h1 : 3436 ≤ n) (h2 : n ≤ 6869) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6869, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk158 (n : ℕ) (h1 : 3475 ≤ n) (h2 : n ≤ 6947) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6947, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk159 (n : ℕ) (h1 : 3481 ≤ n) (h2 : n ≤ 6959) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨6959, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk160 (n : ℕ) (h1 : 3565 ≤ n) (h2 : n ≤ 7127) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7127, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk161 (n : ℕ) (h1 : 3607 ≤ n) (h2 : n ≤ 7211) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7211, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk162 (n : ℕ) (h1 : 3655 ≤ n) (h2 : n ≤ 7307) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7307, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk163 (n : ℕ) (h1 : 3667 ≤ n) (h2 : n ≤ 7331) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7331, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk164 (n : ℕ) (h1 : 3676 ≤ n) (h2 : n ≤ 7349) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7349, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk165 (n : ℕ) (h1 : 3730 ≤ n) (h2 : n ≤ 7457) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7457, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk166 (n : ℕ) (h1 : 3745 ≤ n) (h2 : n ≤ 7487) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7487, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk167 (n : ℕ) (h1 : 3775 ≤ n) (h2 : n ≤ 7547) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7547, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk168 (n : ℕ) (h1 : 3781 ≤ n) (h2 : n ≤ 7559) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7559, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk169 (n : ℕ) (h1 : 3796 ≤ n) (h2 : n ≤ 7589) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7589, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk170 (n : ℕ) (h1 : 3880 ≤ n) (h2 : n ≤ 7757) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7757, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk171 (n : ℕ) (h1 : 3940 ≤ n) (h2 : n ≤ 7877) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7877, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk172 (n : ℕ) (h1 : 3976 ≤ n) (h2 : n ≤ 7949) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨7949, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk173 (n : ℕ) (h1 : 4006 ≤ n) (h2 : n ≤ 8009) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8009, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk174 (n : ℕ) (h1 : 4045 ≤ n) (h2 : n ≤ 8087) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8087, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk175 (n : ℕ) (h1 : 4111 ≤ n) (h2 : n ≤ 8219) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8219, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk176 (n : ℕ) (h1 : 4117 ≤ n) (h2 : n ≤ 8231) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8231, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk177 (n : ℕ) (h1 : 4147 ≤ n) (h2 : n ≤ 8291) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8291, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk178 (n : ℕ) (h1 : 4195 ≤ n) (h2 : n ≤ 8387) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8387, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk179 (n : ℕ) (h1 : 4216 ≤ n) (h2 : n ≤ 8429) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8429, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk180 (n : ℕ) (h1 : 4270 ≤ n) (h2 : n ≤ 8537) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8537, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk181 (n : ℕ) (h1 : 4300 ≤ n) (h2 : n ≤ 8597) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8597, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk182 (n : ℕ) (h1 : 4315 ≤ n) (h2 : n ≤ 8627) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8627, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk183 (n : ℕ) (h1 : 4411 ≤ n) (h2 : n ≤ 8819) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8819, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk184 (n : ℕ) (h1 : 4420 ≤ n) (h2 : n ≤ 8837) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8837, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk185 (n : ℕ) (h1 : 4432 ≤ n) (h2 : n ≤ 8861) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8861, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk186 (n : ℕ) (h1 : 4486 ≤ n) (h2 : n ≤ 8969) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8969, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk187 (n : ℕ) (h1 : 4501 ≤ n) (h2 : n ≤ 8999) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨8999, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk188 (n : ℕ) (h1 : 4507 ≤ n) (h2 : n ≤ 9011) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9011, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk189 (n : ℕ) (h1 : 4522 ≤ n) (h2 : n ≤ 9041) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9041, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk190 (n : ℕ) (h1 : 4621 ≤ n) (h2 : n ≤ 9239) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9239, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk191 (n : ℕ) (h1 : 4642 ≤ n) (h2 : n ≤ 9281) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9281, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk192 (n : ℕ) (h1 : 4672 ≤ n) (h2 : n ≤ 9341) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9341, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk193 (n : ℕ) (h1 : 4711 ≤ n) (h2 : n ≤ 9419) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9419, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk194 (n : ℕ) (h1 : 4717 ≤ n) (h2 : n ≤ 9431) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9431, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk195 (n : ℕ) (h1 : 4720 ≤ n) (h2 : n ≤ 9437) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9437, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk196 (n : ℕ) (h1 : 4732 ≤ n) (h2 : n ≤ 9461) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9461, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk197 (n : ℕ) (h1 : 4816 ≤ n) (h2 : n ≤ 9629) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9629, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk198 (n : ℕ) (h1 : 4840 ≤ n) (h2 : n ≤ 9677) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9677, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk199 (n : ℕ) (h1 : 4861 ≤ n) (h2 : n ≤ 9719) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9719, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk200 (n : ℕ) (h1 : 4885 ≤ n) (h2 : n ≤ 9767) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9767, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk201 (n : ℕ) (h1 : 4930 ≤ n) (h2 : n ≤ 9857) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9857, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk202 (n : ℕ) (h1 : 4966 ≤ n) (h2 : n ≤ 9929) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨9929, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk203 (n : ℕ) (h1 : 5005 ≤ n) (h2 : n ≤ 10007) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10007, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk204 (n : ℕ) (h1 : 5020 ≤ n) (h2 : n ≤ 10037) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10037, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk205 (n : ℕ) (h1 : 5035 ≤ n) (h2 : n ≤ 10067) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10067, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk206 (n : ℕ) (h1 : 5047 ≤ n) (h2 : n ≤ 10091) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10091, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk207 (n : ℕ) (h1 : 5071 ≤ n) (h2 : n ≤ 10139) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10139, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk208 (n : ℕ) (h1 : 5137 ≤ n) (h2 : n ≤ 10271) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10271, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk209 (n : ℕ) (h1 : 5152 ≤ n) (h2 : n ≤ 10301) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10301, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk210 (n : ℕ) (h1 : 5167 ≤ n) (h2 : n ≤ 10331) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10331, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk211 (n : ℕ) (h1 : 5215 ≤ n) (h2 : n ≤ 10427) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10427, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk212 (n : ℕ) (h1 : 5230 ≤ n) (h2 : n ≤ 10457) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10457, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk213 (n : ℕ) (h1 : 5251 ≤ n) (h2 : n ≤ 10499) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10499, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk214 (n : ℕ) (h1 : 5266 ≤ n) (h2 : n ≤ 10529) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10529, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk215 (n : ℕ) (h1 : 5356 ≤ n) (h2 : n ≤ 10709) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10709, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk216 (n : ℕ) (h1 : 5431 ≤ n) (h2 : n ≤ 10859) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10859, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk217 (n : ℕ) (h1 : 5446 ≤ n) (h2 : n ≤ 10889) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10889, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk218 (n : ℕ) (h1 : 5470 ≤ n) (h2 : n ≤ 10937) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨10937, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk219 (n : ℕ) (h1 : 5530 ≤ n) (h2 : n ≤ 11057) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11057, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk220 (n : ℕ) (h1 : 5536 ≤ n) (h2 : n ≤ 11069) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11069, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk221 (n : ℕ) (h1 : 5560 ≤ n) (h2 : n ≤ 11117) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11117, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk222 (n : ℕ) (h1 : 5581 ≤ n) (h2 : n ≤ 11159) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11159, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk223 (n : ℕ) (h1 : 5587 ≤ n) (h2 : n ≤ 11171) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11171, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk224 (n : ℕ) (h1 : 5677 ≤ n) (h2 : n ≤ 11351) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11351, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk225 (n : ℕ) (h1 : 5746 ≤ n) (h2 : n ≤ 11489) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11489, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk226 (n : ℕ) (h1 : 5776 ≤ n) (h2 : n ≤ 11549) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11549, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk227 (n : ℕ) (h1 : 5851 ≤ n) (h2 : n ≤ 11699) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11699, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk228 (n : ℕ) (h1 : 5860 ≤ n) (h2 : n ≤ 11717) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11717, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk229 (n : ℕ) (h1 : 5890 ≤ n) (h2 : n ≤ 11777) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11777, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk230 (n : ℕ) (h1 : 5917 ≤ n) (h2 : n ≤ 11831) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11831, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk231 (n : ℕ) (h1 : 5971 ≤ n) (h2 : n ≤ 11939) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11939, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk232 (n : ℕ) (h1 : 5986 ≤ n) (h2 : n ≤ 11969) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨11969, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk233 (n : ℕ) (h1 : 6022 ≤ n) (h2 : n ≤ 12041) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12041, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk234 (n : ℕ) (h1 : 6037 ≤ n) (h2 : n ≤ 12071) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12071, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk235 (n : ℕ) (h1 : 6055 ≤ n) (h2 : n ≤ 12107) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12107, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk236 (n : ℕ) (h1 : 6082 ≤ n) (h2 : n ≤ 12161) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12161, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk237 (n : ℕ) (h1 : 6121 ≤ n) (h2 : n ≤ 12239) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12239, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk238 (n : ℕ) (h1 : 6127 ≤ n) (h2 : n ≤ 12251) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12251, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk239 (n : ℕ) (h1 : 6190 ≤ n) (h2 : n ≤ 12377) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12377, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk240 (n : ℕ) (h1 : 6271 ≤ n) (h2 : n ≤ 12539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk241 (n : ℕ) (h1 : 6307 ≤ n) (h2 : n ≤ 12611) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12611, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk242 (n : ℕ) (h1 : 6412 ≤ n) (h2 : n ≤ 12821) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12821, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk243 (n : ℕ) (h1 : 6460 ≤ n) (h2 : n ≤ 12917) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨12917, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk244 (n : ℕ) (h1 : 6502 ≤ n) (h2 : n ≤ 13001) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13001, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk245 (n : ℕ) (h1 : 6505 ≤ n) (h2 : n ≤ 13007) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13007, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk246 (n : ℕ) (h1 : 6610 ≤ n) (h2 : n ≤ 13217) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13217, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk247 (n : ℕ) (h1 : 6670 ≤ n) (h2 : n ≤ 13337) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13337, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk248 (n : ℕ) (h1 : 6700 ≤ n) (h2 : n ≤ 13397) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13397, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk249 (n : ℕ) (h1 : 6841 ≤ n) (h2 : n ≤ 13679) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13679, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk250 (n : ℕ) (h1 : 6847 ≤ n) (h2 : n ≤ 13691) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13691, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk251 (n : ℕ) (h1 : 6856 ≤ n) (h2 : n ≤ 13709) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13709, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk252 (n : ℕ) (h1 : 6862 ≤ n) (h2 : n ≤ 13721) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13721, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk253 (n : ℕ) (h1 : 6880 ≤ n) (h2 : n ≤ 13757) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13757, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk254 (n : ℕ) (h1 : 6916 ≤ n) (h2 : n ≤ 13829) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13829, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk255 (n : ℕ) (h1 : 6940 ≤ n) (h2 : n ≤ 13877) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13877, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk256 (n : ℕ) (h1 : 6952 ≤ n) (h2 : n ≤ 13901) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13901, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk257 (n : ℕ) (h1 : 6967 ≤ n) (h2 : n ≤ 13931) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13931, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk258 (n : ℕ) (h1 : 7000 ≤ n) (h2 : n ≤ 13997) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨13997, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk259 (n : ℕ) (h1 : 7006 ≤ n) (h2 : n ≤ 14009) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14009, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk260 (n : ℕ) (h1 : 7042 ≤ n) (h2 : n ≤ 14081) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14081, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk261 (n : ℕ) (h1 : 7126 ≤ n) (h2 : n ≤ 14249) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14249, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk262 (n : ℕ) (h1 : 7162 ≤ n) (h2 : n ≤ 14321) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14321, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk263 (n : ℕ) (h1 : 7195 ≤ n) (h2 : n ≤ 14387) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14387, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk264 (n : ℕ) (h1 : 7225 ≤ n) (h2 : n ≤ 14447) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14447, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk265 (n : ℕ) (h1 : 7276 ≤ n) (h2 : n ≤ 14549) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14549, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk266 (n : ℕ) (h1 : 7282 ≤ n) (h2 : n ≤ 14561) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14561, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk267 (n : ℕ) (h1 : 7297 ≤ n) (h2 : n ≤ 14591) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14591, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk268 (n : ℕ) (h1 : 7315 ≤ n) (h2 : n ≤ 14627) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14627, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk269 (n : ℕ) (h1 : 7435 ≤ n) (h2 : n ≤ 14867) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨14867, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk270 (n : ℕ) (h1 : 7570 ≤ n) (h2 : n ≤ 15137) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15137, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk271 (n : ℕ) (h1 : 7636 ≤ n) (h2 : n ≤ 15269) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15269, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk272 (n : ℕ) (h1 : 7645 ≤ n) (h2 : n ≤ 15287) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15287, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk273 (n : ℕ) (h1 : 7666 ≤ n) (h2 : n ≤ 15329) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15329, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk274 (n : ℕ) (h1 : 7681 ≤ n) (h2 : n ≤ 15359) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15359, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk275 (n : ℕ) (h1 : 7792 ≤ n) (h2 : n ≤ 15581) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15581, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk276 (n : ℕ) (h1 : 7822 ≤ n) (h2 : n ≤ 15641) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15641, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk277 (n : ℕ) (h1 : 7825 ≤ n) (h2 : n ≤ 15647) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15647, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk278 (n : ℕ) (h1 : 7867 ≤ n) (h2 : n ≤ 15731) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15731, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk279 (n : ℕ) (h1 : 7870 ≤ n) (h2 : n ≤ 15737) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15737, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk280 (n : ℕ) (h1 : 7945 ≤ n) (h2 : n ≤ 15887) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15887, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk281 (n : ℕ) (h1 : 7987 ≤ n) (h2 : n ≤ 15971) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨15971, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk282 (n : ℕ) (h1 : 8032 ≤ n) (h2 : n ≤ 16061) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16061, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk283 (n : ℕ) (h1 : 8035 ≤ n) (h2 : n ≤ 16067) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16067, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk284 (n : ℕ) (h1 : 8071 ≤ n) (h2 : n ≤ 16139) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16139, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk285 (n : ℕ) (h1 : 8095 ≤ n) (h2 : n ≤ 16187) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16187, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk286 (n : ℕ) (h1 : 8116 ≤ n) (h2 : n ≤ 16229) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16229, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk287 (n : ℕ) (h1 : 8182 ≤ n) (h2 : n ≤ 16361) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16361, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk288 (n : ℕ) (h1 : 8227 ≤ n) (h2 : n ≤ 16451) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16451, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk289 (n : ℕ) (h1 : 8317 ≤ n) (h2 : n ≤ 16631) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16631, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk290 (n : ℕ) (h1 : 8326 ≤ n) (h2 : n ≤ 16649) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16649, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk291 (n : ℕ) (h1 : 8347 ≤ n) (h2 : n ≤ 16691) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16691, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk292 (n : ℕ) (h1 : 8416 ≤ n) (h2 : n ≤ 16829) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16829, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk293 (n : ℕ) (h1 : 8452 ≤ n) (h2 : n ≤ 16901) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16901, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk294 (n : ℕ) (h1 : 8491 ≤ n) (h2 : n ≤ 16979) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨16979, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk295 (n : ℕ) (h1 : 8515 ≤ n) (h2 : n ≤ 17027) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17027, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk296 (n : ℕ) (h1 : 8596 ≤ n) (h2 : n ≤ 17189) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17189, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk297 (n : ℕ) (h1 : 8605 ≤ n) (h2 : n ≤ 17207) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17207, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk298 (n : ℕ) (h1 : 8647 ≤ n) (h2 : n ≤ 17291) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17291, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk299 (n : ℕ) (h1 : 8695 ≤ n) (h2 : n ≤ 17387) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17387, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk300 (n : ℕ) (h1 : 8710 ≤ n) (h2 : n ≤ 17417) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17417, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk301 (n : ℕ) (h1 : 8746 ≤ n) (h2 : n ≤ 17489) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17489, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk302 (n : ℕ) (h1 : 8791 ≤ n) (h2 : n ≤ 17579) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17579, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk303 (n : ℕ) (h1 : 8800 ≤ n) (h2 : n ≤ 17597) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17597, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk304 (n : ℕ) (h1 : 8830 ≤ n) (h2 : n ≤ 17657) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17657, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk305 (n : ℕ) (h1 : 8842 ≤ n) (h2 : n ≤ 17681) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17681, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk306 (n : ℕ) (h1 : 8875 ≤ n) (h2 : n ≤ 17747) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17747, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk307 (n : ℕ) (h1 : 8896 ≤ n) (h2 : n ≤ 17789) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17789, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk308 (n : ℕ) (h1 : 8920 ≤ n) (h2 : n ≤ 17837) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17837, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk309 (n : ℕ) (h1 : 8956 ≤ n) (h2 : n ≤ 17909) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17909, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk310 (n : ℕ) (h1 : 8962 ≤ n) (h2 : n ≤ 17921) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17921, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk311 (n : ℕ) (h1 : 8980 ≤ n) (h2 : n ≤ 17957) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17957, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk312 (n : ℕ) (h1 : 8995 ≤ n) (h2 : n ≤ 17987) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨17987, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk313 (n : ℕ) (h1 : 9022 ≤ n) (h2 : n ≤ 18041) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18041, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk314 (n : ℕ) (h1 : 9025 ≤ n) (h2 : n ≤ 18047) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18047, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk315 (n : ℕ) (h1 : 9031 ≤ n) (h2 : n ≤ 18059) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18059, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk316 (n : ℕ) (h1 : 9061 ≤ n) (h2 : n ≤ 18119) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18119, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk317 (n : ℕ) (h1 : 9067 ≤ n) (h2 : n ≤ 18131) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18131, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk318 (n : ℕ) (h1 : 9127 ≤ n) (h2 : n ≤ 18251) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18251, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk319 (n : ℕ) (h1 : 9145 ≤ n) (h2 : n ≤ 18287) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18287, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk320 (n : ℕ) (h1 : 9157 ≤ n) (h2 : n ≤ 18311) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18311, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk321 (n : ℕ) (h1 : 9262 ≤ n) (h2 : n ≤ 18521) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18521, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk322 (n : ℕ) (h1 : 9271 ≤ n) (h2 : n ≤ 18539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk323 (n : ℕ) (h1 : 9457 ≤ n) (h2 : n ≤ 18911) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18911, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk324 (n : ℕ) (h1 : 9460 ≤ n) (h2 : n ≤ 18917) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨18917, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk325 (n : ℕ) (h1 : 9541 ≤ n) (h2 : n ≤ 19079) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19079, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk326 (n : ℕ) (h1 : 9571 ≤ n) (h2 : n ≤ 19139) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19139, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk327 (n : ℕ) (h1 : 9592 ≤ n) (h2 : n ≤ 19181) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19181, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk328 (n : ℕ) (h1 : 9607 ≤ n) (h2 : n ≤ 19211) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19211, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk329 (n : ℕ) (h1 : 9691 ≤ n) (h2 : n ≤ 19379) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19379, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk330 (n : ℕ) (h1 : 9712 ≤ n) (h2 : n ≤ 19421) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19421, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk331 (n : ℕ) (h1 : 9715 ≤ n) (h2 : n ≤ 19427) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19427, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk332 (n : ℕ) (h1 : 9736 ≤ n) (h2 : n ≤ 19469) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19469, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk333 (n : ℕ) (h1 : 9772 ≤ n) (h2 : n ≤ 19541) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19541, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk334 (n : ℕ) (h1 : 9850 ≤ n) (h2 : n ≤ 19697) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19697, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk335 (n : ℕ) (h1 : 9877 ≤ n) (h2 : n ≤ 19751) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19751, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk336 (n : ℕ) (h1 : 9922 ≤ n) (h2 : n ≤ 19841) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19841, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk337 (n : ℕ) (h1 : 9946 ≤ n) (h2 : n ≤ 19889) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19889, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk338 (n : ℕ) (h1 : 9982 ≤ n) (h2 : n ≤ 19961) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19961, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk339 (n : ℕ) (h1 : 9997 ≤ n) (h2 : n ≤ 19991) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨19991, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk340 (n : ℕ) (h1 : 10012 ≤ n) (h2 : n ≤ 20021) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20021, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk341 (n : ℕ) (h1 : 10075 ≤ n) (h2 : n ≤ 20147) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20147, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk342 (n : ℕ) (h1 : 10117 ≤ n) (h2 : n ≤ 20231) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20231, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk343 (n : ℕ) (h1 : 10180 ≤ n) (h2 : n ≤ 20357) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20357, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk344 (n : ℕ) (h1 : 10222 ≤ n) (h2 : n ≤ 20441) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20441, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk345 (n : ℕ) (h1 : 10240 ≤ n) (h2 : n ≤ 20477) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20477, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk346 (n : ℕ) (h1 : 10255 ≤ n) (h2 : n ≤ 20507) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20507, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk347 (n : ℕ) (h1 : 10276 ≤ n) (h2 : n ≤ 20549) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20549, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk348 (n : ℕ) (h1 : 10321 ≤ n) (h2 : n ≤ 20639) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20639, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk349 (n : ℕ) (h1 : 10360 ≤ n) (h2 : n ≤ 20717) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20717, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk350 (n : ℕ) (h1 : 10375 ≤ n) (h2 : n ≤ 20747) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20747, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk351 (n : ℕ) (h1 : 10387 ≤ n) (h2 : n ≤ 20771) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20771, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk352 (n : ℕ) (h1 : 10405 ≤ n) (h2 : n ≤ 20807) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20807, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk353 (n : ℕ) (h1 : 10450 ≤ n) (h2 : n ≤ 20897) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20897, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk354 (n : ℕ) (h1 : 10492 ≤ n) (h2 : n ≤ 20981) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨20981, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk355 (n : ℕ) (h1 : 10507 ≤ n) (h2 : n ≤ 21011) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21011, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk356 (n : ℕ) (h1 : 10510 ≤ n) (h2 : n ≤ 21017) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21017, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk357 (n : ℕ) (h1 : 10531 ≤ n) (h2 : n ≤ 21059) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21059, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk358 (n : ℕ) (h1 : 10597 ≤ n) (h2 : n ≤ 21191) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21191, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk359 (n : ℕ) (h1 : 10660 ≤ n) (h2 : n ≤ 21317) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21317, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk360 (n : ℕ) (h1 : 10690 ≤ n) (h2 : n ≤ 21377) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21377, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk361 (n : ℕ) (h1 : 10747 ≤ n) (h2 : n ≤ 21491) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21491, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk362 (n : ℕ) (h1 : 10762 ≤ n) (h2 : n ≤ 21521) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21521, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk363 (n : ℕ) (h1 : 10780 ≤ n) (h2 : n ≤ 21557) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21557, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk364 (n : ℕ) (h1 : 10795 ≤ n) (h2 : n ≤ 21587) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21587, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk365 (n : ℕ) (h1 : 10801 ≤ n) (h2 : n ≤ 21599) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21599, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk366 (n : ℕ) (h1 : 10807 ≤ n) (h2 : n ≤ 21611) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21611, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk367 (n : ℕ) (h1 : 10825 ≤ n) (h2 : n ≤ 21647) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21647, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk368 (n : ℕ) (h1 : 10870 ≤ n) (h2 : n ≤ 21737) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21737, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk369 (n : ℕ) (h1 : 10921 ≤ n) (h2 : n ≤ 21839) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨21839, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk370 (n : ℕ) (h1 : 11020 ≤ n) (h2 : n ≤ 22037) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22037, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk371 (n : ℕ) (h1 : 11047 ≤ n) (h2 : n ≤ 22091) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22091, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk372 (n : ℕ) (h1 : 11056 ≤ n) (h2 : n ≤ 22109) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22109, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk373 (n : ℕ) (h1 : 11080 ≤ n) (h2 : n ≤ 22157) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22157, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk374 (n : ℕ) (h1 : 11137 ≤ n) (h2 : n ≤ 22271) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22271, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk375 (n : ℕ) (h1 : 11140 ≤ n) (h2 : n ≤ 22277) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22277, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk376 (n : ℕ) (h1 : 11185 ≤ n) (h2 : n ≤ 22367) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22367, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk377 (n : ℕ) (h1 : 11242 ≤ n) (h2 : n ≤ 22481) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22481, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk378 (n : ℕ) (h1 : 11272 ≤ n) (h2 : n ≤ 22541) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22541, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk379 (n : ℕ) (h1 : 11287 ≤ n) (h2 : n ≤ 22571) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22571, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk380 (n : ℕ) (h1 : 11311 ≤ n) (h2 : n ≤ 22619) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22619, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk381 (n : ℕ) (h1 : 11320 ≤ n) (h2 : n ≤ 22637) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22637, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk382 (n : ℕ) (h1 : 11350 ≤ n) (h2 : n ≤ 22697) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22697, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk383 (n : ℕ) (h1 : 11371 ≤ n) (h2 : n ≤ 22739) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22739, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk384 (n : ℕ) (h1 : 11431 ≤ n) (h2 : n ≤ 22859) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22859, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk385 (n : ℕ) (h1 : 11482 ≤ n) (h2 : n ≤ 22961) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨22961, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk386 (n : ℕ) (h1 : 11515 ≤ n) (h2 : n ≤ 23027) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23027, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk387 (n : ℕ) (h1 : 11521 ≤ n) (h2 : n ≤ 23039) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23039, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk388 (n : ℕ) (h1 : 11530 ≤ n) (h2 : n ≤ 23057) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23057, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk389 (n : ℕ) (h1 : 11602 ≤ n) (h2 : n ≤ 23201) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23201, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk390 (n : ℕ) (h1 : 11647 ≤ n) (h2 : n ≤ 23291) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23291, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk391 (n : ℕ) (h1 : 11686 ≤ n) (h2 : n ≤ 23369) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23369, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk392 (n : ℕ) (h1 : 11770 ≤ n) (h2 : n ≤ 23537) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23537, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk393 (n : ℕ) (h1 : 11782 ≤ n) (h2 : n ≤ 23561) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23561, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk394 (n : ℕ) (h1 : 11815 ≤ n) (h2 : n ≤ 23627) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23627, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk395 (n : ℕ) (h1 : 11836 ≤ n) (h2 : n ≤ 23669) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23669, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk396 (n : ℕ) (h1 : 11845 ≤ n) (h2 : n ≤ 23687) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23687, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk397 (n : ℕ) (h1 : 11872 ≤ n) (h2 : n ≤ 23741) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23741, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk398 (n : ℕ) (h1 : 11917 ≤ n) (h2 : n ≤ 23831) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23831, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk399 (n : ℕ) (h1 : 11956 ≤ n) (h2 : n ≤ 23909) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨23909, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk400 (n : ℕ) (h1 : 12055 ≤ n) (h2 : n ≤ 24107) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨24107, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk401 (n : ℕ) (h1 : 12091 ≤ n) (h2 : n ≤ 24179) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨24179, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk402 (n : ℕ) (h1 : 12187 ≤ n) (h2 : n ≤ 24371) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨24371, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk403 (n : ℕ) (h1 : 12211 ≤ n) (h2 : n ≤ 24419) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨24419, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk404 (n : ℕ) (h1 : 12460 ≤ n) (h2 : n ≤ 24917) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨24917, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk405 (n : ℕ) (h1 : 12490 ≤ n) (h2 : n ≤ 24977) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨24977, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk406 (n : ℕ) (h1 : 12517 ≤ n) (h2 : n ≤ 25031) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25031, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk407 (n : ℕ) (h1 : 12586 ≤ n) (h2 : n ≤ 25169) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25169, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk408 (n : ℕ) (h1 : 12652 ≤ n) (h2 : n ≤ 25301) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25301, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk409 (n : ℕ) (h1 : 12655 ≤ n) (h2 : n ≤ 25307) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25307, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk410 (n : ℕ) (h1 : 12706 ≤ n) (h2 : n ≤ 25409) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25409, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk411 (n : ℕ) (h1 : 12736 ≤ n) (h2 : n ≤ 25469) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25469, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk412 (n : ℕ) (h1 : 12790 ≤ n) (h2 : n ≤ 25577) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25577, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk413 (n : ℕ) (h1 : 12802 ≤ n) (h2 : n ≤ 25601) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25601, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk414 (n : ℕ) (h1 : 12901 ≤ n) (h2 : n ≤ 25799) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25799, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk415 (n : ℕ) (h1 : 12925 ≤ n) (h2 : n ≤ 25847) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25847, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk416 (n : ℕ) (h1 : 12967 ≤ n) (h2 : n ≤ 25931) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25931, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk417 (n : ℕ) (h1 : 13000 ≤ n) (h2 : n ≤ 25997) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨25997, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk418 (n : ℕ) (h1 : 13057 ≤ n) (h2 : n ≤ 26111) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26111, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk419 (n : ℕ) (h1 : 13126 ≤ n) (h2 : n ≤ 26249) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26249, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk420 (n : ℕ) (h1 : 13132 ≤ n) (h2 : n ≤ 26261) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26261, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk421 (n : ℕ) (h1 : 13342 ≤ n) (h2 : n ≤ 26681) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26681, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk422 (n : ℕ) (h1 : 13351 ≤ n) (h2 : n ≤ 26699) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26699, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk423 (n : ℕ) (h1 : 13357 ≤ n) (h2 : n ≤ 26711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk424 (n : ℕ) (h1 : 13366 ≤ n) (h2 : n ≤ 26729) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26729, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk425 (n : ℕ) (h1 : 13432 ≤ n) (h2 : n ≤ 26861) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26861, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk426 (n : ℕ) (h1 : 13441 ≤ n) (h2 : n ≤ 26879) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26879, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk427 (n : ℕ) (h1 : 13447 ≤ n) (h2 : n ≤ 26891) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26891, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk428 (n : ℕ) (h1 : 13477 ≤ n) (h2 : n ≤ 26951) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨26951, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk429 (n : ℕ) (h1 : 13531 ≤ n) (h2 : n ≤ 27059) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27059, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk430 (n : ℕ) (h1 : 13555 ≤ n) (h2 : n ≤ 27107) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27107, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk431 (n : ℕ) (h1 : 13621 ≤ n) (h2 : n ≤ 27239) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27239, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk432 (n : ℕ) (h1 : 13642 ≤ n) (h2 : n ≤ 27281) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27281, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk433 (n : ℕ) (h1 : 13705 ≤ n) (h2 : n ≤ 27407) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27407, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk434 (n : ℕ) (h1 : 13741 ≤ n) (h2 : n ≤ 27479) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27479, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk435 (n : ℕ) (h1 : 13765 ≤ n) (h2 : n ≤ 27527) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27527, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk436 (n : ℕ) (h1 : 13771 ≤ n) (h2 : n ≤ 27539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk437 (n : ℕ) (h1 : 13792 ≤ n) (h2 : n ≤ 27581) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27581, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk438 (n : ℕ) (h1 : 13846 ≤ n) (h2 : n ≤ 27689) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27689, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk439 (n : ℕ) (h1 : 13870 ≤ n) (h2 : n ≤ 27737) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27737, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk440 (n : ℕ) (h1 : 13876 ≤ n) (h2 : n ≤ 27749) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27749, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk441 (n : ℕ) (h1 : 13897 ≤ n) (h2 : n ≤ 27791) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27791, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk442 (n : ℕ) (h1 : 13960 ≤ n) (h2 : n ≤ 27917) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27917, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk443 (n : ℕ) (h1 : 13972 ≤ n) (h2 : n ≤ 27941) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨27941, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk444 (n : ℕ) (h1 : 14050 ≤ n) (h2 : n ≤ 28097) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28097, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk445 (n : ℕ) (h1 : 14056 ≤ n) (h2 : n ≤ 28109) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28109, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk446 (n : ℕ) (h1 : 14092 ≤ n) (h2 : n ≤ 28181) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28181, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk447 (n : ℕ) (h1 : 14140 ≤ n) (h2 : n ≤ 28277) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28277, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk448 (n : ℕ) (h1 : 14155 ≤ n) (h2 : n ≤ 28307) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28307, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk449 (n : ℕ) (h1 : 14176 ≤ n) (h2 : n ≤ 28349) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28349, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk450 (n : ℕ) (h1 : 14206 ≤ n) (h2 : n ≤ 28409) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28409, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk451 (n : ℕ) (h1 : 14275 ≤ n) (h2 : n ≤ 28547) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28547, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk452 (n : ℕ) (h1 : 14287 ≤ n) (h2 : n ≤ 28571) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28571, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk453 (n : ℕ) (h1 : 14311 ≤ n) (h2 : n ≤ 28619) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28619, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk454 (n : ℕ) (h1 : 14332 ≤ n) (h2 : n ≤ 28661) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28661, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk455 (n : ℕ) (h1 : 14377 ≤ n) (h2 : n ≤ 28751) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨28751, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk456 (n : ℕ) (h1 : 14512 ≤ n) (h2 : n ≤ 29021) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29021, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk457 (n : ℕ) (h1 : 14566 ≤ n) (h2 : n ≤ 29129) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29129, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk458 (n : ℕ) (h1 : 14605 ≤ n) (h2 : n ≤ 29207) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29207, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk459 (n : ℕ) (h1 : 14695 ≤ n) (h2 : n ≤ 29387) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29387, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk460 (n : ℕ) (h1 : 14701 ≤ n) (h2 : n ≤ 29399) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29399, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk461 (n : ℕ) (h1 : 14785 ≤ n) (h2 : n ≤ 29567) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29567, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk462 (n : ℕ) (h1 : 14836 ≤ n) (h2 : n ≤ 29669) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29669, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk463 (n : ℕ) (h1 : 14881 ≤ n) (h2 : n ≤ 29759) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29759, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk464 (n : ℕ) (h1 : 14941 ≤ n) (h2 : n ≤ 29879) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨29879, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk465 (n : ℕ) (h1 : 15007 ≤ n) (h2 : n ≤ 30011) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30011, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk466 (n : ℕ) (h1 : 15046 ≤ n) (h2 : n ≤ 30089) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30089, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk467 (n : ℕ) (h1 : 15070 ≤ n) (h2 : n ≤ 30137) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30137, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk468 (n : ℕ) (h1 : 15136 ≤ n) (h2 : n ≤ 30269) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30269, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk469 (n : ℕ) (h1 : 15196 ≤ n) (h2 : n ≤ 30389) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30389, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk470 (n : ℕ) (h1 : 15235 ≤ n) (h2 : n ≤ 30467) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30467, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk471 (n : ℕ) (h1 : 15247 ≤ n) (h2 : n ≤ 30491) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30491, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk472 (n : ℕ) (h1 : 15280 ≤ n) (h2 : n ≤ 30557) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30557, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk473 (n : ℕ) (h1 : 15421 ≤ n) (h2 : n ≤ 30839) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30839, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk474 (n : ℕ) (h1 : 15427 ≤ n) (h2 : n ≤ 30851) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30851, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk475 (n : ℕ) (h1 : 15436 ≤ n) (h2 : n ≤ 30869) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨30869, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk476 (n : ℕ) (h1 : 15541 ≤ n) (h2 : n ≤ 31079) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31079, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk477 (n : ℕ) (h1 : 15562 ≤ n) (h2 : n ≤ 31121) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31121, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk478 (n : ℕ) (h1 : 15577 ≤ n) (h2 : n ≤ 31151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk479 (n : ℕ) (h1 : 15592 ≤ n) (h2 : n ≤ 31181) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31181, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk480 (n : ℕ) (h1 : 15625 ≤ n) (h2 : n ≤ 31247) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31247, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk481 (n : ℕ) (h1 : 15661 ≤ n) (h2 : n ≤ 31319) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31319, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk482 (n : ℕ) (h1 : 15697 ≤ n) (h2 : n ≤ 31391) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31391, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk483 (n : ℕ) (h1 : 15757 ≤ n) (h2 : n ≤ 31511) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31511, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk484 (n : ℕ) (h1 : 15772 ≤ n) (h2 : n ≤ 31541) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31541, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk485 (n : ℕ) (h1 : 15862 ≤ n) (h2 : n ≤ 31721) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31721, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk486 (n : ℕ) (h1 : 15865 ≤ n) (h2 : n ≤ 31727) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31727, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk487 (n : ℕ) (h1 : 15886 ≤ n) (h2 : n ≤ 31769) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31769, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk488 (n : ℕ) (h1 : 15925 ≤ n) (h2 : n ≤ 31847) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨31847, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk489 (n : ℕ) (h1 : 16015 ≤ n) (h2 : n ≤ 32027) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32027, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk490 (n : ℕ) (h1 : 16030 ≤ n) (h2 : n ≤ 32057) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32057, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk491 (n : ℕ) (h1 : 16060 ≤ n) (h2 : n ≤ 32117) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32117, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk492 (n : ℕ) (h1 : 16072 ≤ n) (h2 : n ≤ 32141) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32141, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk493 (n : ℕ) (h1 : 16096 ≤ n) (h2 : n ≤ 32189) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32189, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk494 (n : ℕ) (h1 : 16150 ≤ n) (h2 : n ≤ 32297) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32297, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk495 (n : ℕ) (h1 : 16162 ≤ n) (h2 : n ≤ 32321) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32321, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk496 (n : ℕ) (h1 : 16186 ≤ n) (h2 : n ≤ 32369) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32369, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk497 (n : ℕ) (h1 : 16207 ≤ n) (h2 : n ≤ 32411) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32411, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk498 (n : ℕ) (h1 : 16222 ≤ n) (h2 : n ≤ 32441) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32441, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk499 (n : ℕ) (h1 : 16267 ≤ n) (h2 : n ≤ 32531) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32531, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk500 (n : ℕ) (h1 : 16282 ≤ n) (h2 : n ≤ 32561) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32561, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk501 (n : ℕ) (h1 : 16306 ≤ n) (h2 : n ≤ 32609) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32609, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk502 (n : ℕ) (h1 : 16360 ≤ n) (h2 : n ≤ 32717) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32717, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk503 (n : ℕ) (h1 : 16402 ≤ n) (h2 : n ≤ 32801) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32801, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk504 (n : ℕ) (h1 : 16417 ≤ n) (h2 : n ≤ 32831) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32831, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk505 (n : ℕ) (h1 : 16456 ≤ n) (h2 : n ≤ 32909) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32909, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk506 (n : ℕ) (h1 : 16471 ≤ n) (h2 : n ≤ 32939) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32939, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk507 (n : ℕ) (h1 : 16486 ≤ n) (h2 : n ≤ 32969) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨32969, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk508 (n : ℕ) (h1 : 16537 ≤ n) (h2 : n ≤ 33071) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33071, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk509 (n : ℕ) (h1 : 16576 ≤ n) (h2 : n ≤ 33149) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33149, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk510 (n : ℕ) (h1 : 16591 ≤ n) (h2 : n ≤ 33179) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33179, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk511 (n : ℕ) (h1 : 16645 ≤ n) (h2 : n ≤ 33287) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33287, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk512 (n : ℕ) (h1 : 16666 ≤ n) (h2 : n ≤ 33329) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33329, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk513 (n : ℕ) (h1 : 16675 ≤ n) (h2 : n ≤ 33347) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33347, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk514 (n : ℕ) (h1 : 16795 ≤ n) (h2 : n ≤ 33587) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33587, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk515 (n : ℕ) (h1 : 16801 ≤ n) (h2 : n ≤ 33599) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33599, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk516 (n : ℕ) (h1 : 16810 ≤ n) (h2 : n ≤ 33617) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33617, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk517 (n : ℕ) (h1 : 16876 ≤ n) (h2 : n ≤ 33749) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33749, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk518 (n : ℕ) (h1 : 16885 ≤ n) (h2 : n ≤ 33767) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33767, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk519 (n : ℕ) (h1 : 16906 ≤ n) (h2 : n ≤ 33809) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33809, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk520 (n : ℕ) (h1 : 16915 ≤ n) (h2 : n ≤ 33827) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨33827, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk521 (n : ℕ) (h1 : 17017 ≤ n) (h2 : n ≤ 34031) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34031, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk522 (n : ℕ) (h1 : 17065 ≤ n) (h2 : n ≤ 34127) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34127, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk523 (n : ℕ) (h1 : 17080 ≤ n) (h2 : n ≤ 34157) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34157, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk524 (n : ℕ) (h1 : 17107 ≤ n) (h2 : n ≤ 34211) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34211, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk525 (n : ℕ) (h1 : 17131 ≤ n) (h2 : n ≤ 34259) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34259, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk526 (n : ℕ) (h1 : 17152 ≤ n) (h2 : n ≤ 34301) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34301, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk527 (n : ℕ) (h1 : 17185 ≤ n) (h2 : n ≤ 34367) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34367, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk528 (n : ℕ) (h1 : 17236 ≤ n) (h2 : n ≤ 34469) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34469, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk529 (n : ℕ) (h1 : 17251 ≤ n) (h2 : n ≤ 34499) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34499, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk530 (n : ℕ) (h1 : 17257 ≤ n) (h2 : n ≤ 34511) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34511, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk531 (n : ℕ) (h1 : 17296 ≤ n) (h2 : n ≤ 34589) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34589, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk532 (n : ℕ) (h1 : 17326 ≤ n) (h2 : n ≤ 34649) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34649, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk533 (n : ℕ) (h1 : 17380 ≤ n) (h2 : n ≤ 34757) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34757, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk534 (n : ℕ) (h1 : 17422 ≤ n) (h2 : n ≤ 34841) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34841, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk535 (n : ℕ) (h1 : 17425 ≤ n) (h2 : n ≤ 34847) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34847, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk536 (n : ℕ) (h1 : 17482 ≤ n) (h2 : n ≤ 34961) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨34961, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk537 (n : ℕ) (h1 : 17527 ≤ n) (h2 : n ≤ 35051) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35051, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk538 (n : ℕ) (h1 : 17542 ≤ n) (h2 : n ≤ 35081) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35081, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk539 (n : ℕ) (h1 : 17641 ≤ n) (h2 : n ≤ 35279) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35279, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk540 (n : ℕ) (h1 : 17725 ≤ n) (h2 : n ≤ 35447) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35447, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk541 (n : ℕ) (h1 : 17755 ≤ n) (h2 : n ≤ 35507) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35507, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk542 (n : ℕ) (h1 : 17767 ≤ n) (h2 : n ≤ 35531) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35531, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk543 (n : ℕ) (h1 : 17797 ≤ n) (h2 : n ≤ 35591) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35591, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk544 (n : ℕ) (h1 : 17866 ≤ n) (h2 : n ≤ 35729) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35729, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk545 (n : ℕ) (h1 : 17902 ≤ n) (h2 : n ≤ 35801) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35801, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk546 (n : ℕ) (h1 : 17920 ≤ n) (h2 : n ≤ 35837) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35837, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk547 (n : ℕ) (h1 : 17950 ≤ n) (h2 : n ≤ 35897) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨35897, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk548 (n : ℕ) (h1 : 18007 ≤ n) (h2 : n ≤ 36011) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36011, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk549 (n : ℕ) (h1 : 18055 ≤ n) (h2 : n ≤ 36107) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36107, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk550 (n : ℕ) (h1 : 18172 ≤ n) (h2 : n ≤ 36341) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36341, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk551 (n : ℕ) (h1 : 18235 ≤ n) (h2 : n ≤ 36467) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36467, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk552 (n : ℕ) (h1 : 18265 ≤ n) (h2 : n ≤ 36527) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36527, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk553 (n : ℕ) (h1 : 18391 ≤ n) (h2 : n ≤ 36779) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36779, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk554 (n : ℕ) (h1 : 18397 ≤ n) (h2 : n ≤ 36791) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36791, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk555 (n : ℕ) (h1 : 18451 ≤ n) (h2 : n ≤ 36899) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36899, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk556 (n : ℕ) (h1 : 18466 ≤ n) (h2 : n ≤ 36929) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨36929, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk557 (n : ℕ) (h1 : 18511 ≤ n) (h2 : n ≤ 37019) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37019, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk558 (n : ℕ) (h1 : 18601 ≤ n) (h2 : n ≤ 37199) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37199, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk559 (n : ℕ) (h1 : 18655 ≤ n) (h2 : n ≤ 37307) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37307, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk560 (n : ℕ) (h1 : 18670 ≤ n) (h2 : n ≤ 37337) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37337, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk561 (n : ℕ) (h1 : 18682 ≤ n) (h2 : n ≤ 37361) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37361, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk562 (n : ℕ) (h1 : 18775 ≤ n) (h2 : n ≤ 37547) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37547, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk563 (n : ℕ) (h1 : 18787 ≤ n) (h2 : n ≤ 37571) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37571, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk564 (n : ℕ) (h1 : 18796 ≤ n) (h2 : n ≤ 37589) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37589, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk565 (n : ℕ) (h1 : 18847 ≤ n) (h2 : n ≤ 37691) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37691, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk566 (n : ℕ) (h1 : 18892 ≤ n) (h2 : n ≤ 37781) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37781, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk567 (n : ℕ) (h1 : 18907 ≤ n) (h2 : n ≤ 37811) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37811, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk568 (n : ℕ) (h1 : 18997 ≤ n) (h2 : n ≤ 37991) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨37991, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk569 (n : ℕ) (h1 : 19120 ≤ n) (h2 : n ≤ 38237) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38237, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk570 (n : ℕ) (h1 : 19165 ≤ n) (h2 : n ≤ 38327) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38327, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk571 (n : ℕ) (h1 : 19225 ≤ n) (h2 : n ≤ 38447) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38447, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk572 (n : ℕ) (h1 : 19231 ≤ n) (h2 : n ≤ 38459) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38459, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk573 (n : ℕ) (h1 : 19285 ≤ n) (h2 : n ≤ 38567) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38567, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk574 (n : ℕ) (h1 : 19306 ≤ n) (h2 : n ≤ 38609) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38609, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk575 (n : ℕ) (h1 : 19327 ≤ n) (h2 : n ≤ 38651) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38651, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk576 (n : ℕ) (h1 : 19336 ≤ n) (h2 : n ≤ 38669) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38669, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk577 (n : ℕ) (h1 : 19357 ≤ n) (h2 : n ≤ 38711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk578 (n : ℕ) (h1 : 19375 ≤ n) (h2 : n ≤ 38747) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38747, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk579 (n : ℕ) (h1 : 19462 ≤ n) (h2 : n ≤ 38921) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨38921, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk580 (n : ℕ) (h1 : 19522 ≤ n) (h2 : n ≤ 39041) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39041, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk581 (n : ℕ) (h1 : 19582 ≤ n) (h2 : n ≤ 39161) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39161, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk582 (n : ℕ) (h1 : 19615 ≤ n) (h2 : n ≤ 39227) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39227, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk583 (n : ℕ) (h1 : 19621 ≤ n) (h2 : n ≤ 39239) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39239, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk584 (n : ℕ) (h1 : 19672 ≤ n) (h2 : n ≤ 39341) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39341, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk585 (n : ℕ) (h1 : 19687 ≤ n) (h2 : n ≤ 39371) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39371, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk586 (n : ℕ) (h1 : 19756 ≤ n) (h2 : n ≤ 39509) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39509, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk587 (n : ℕ) (h1 : 19915 ≤ n) (h2 : n ≤ 39827) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39827, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk588 (n : ℕ) (h1 : 19921 ≤ n) (h2 : n ≤ 39839) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨39839, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk589 (n : ℕ) (h1 : 20020 ≤ n) (h2 : n ≤ 40037) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨40037, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk590 (n : ℕ) (h1 : 20065 ≤ n) (h2 : n ≤ 40127) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨40127, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk591 (n : ℕ) (h1 : 20077 ≤ n) (h2 : n ≤ 40151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨40151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk592 (n : ℕ) (h1 : 20215 ≤ n) (h2 : n ≤ 40427) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨40427, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk593 (n : ℕ) (h1 : 20266 ≤ n) (h2 : n ≤ 40529) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨40529, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk594 (n : ℕ) (h1 : 20320 ≤ n) (h2 : n ≤ 40637) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨40637, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk595 (n : ℕ) (h1 : 20350 ≤ n) (h2 : n ≤ 40697) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨40697, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk596 (n : ℕ) (h1 : 20425 ≤ n) (h2 : n ≤ 40847) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨40847, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk597 (n : ℕ) (h1 : 20572 ≤ n) (h2 : n ≤ 41141) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41141, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk598 (n : ℕ) (h1 : 20590 ≤ n) (h2 : n ≤ 41177) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41177, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk599 (n : ℕ) (h1 : 20602 ≤ n) (h2 : n ≤ 41201) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41201, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk600 (n : ℕ) (h1 : 20617 ≤ n) (h2 : n ≤ 41231) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41231, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk601 (n : ℕ) (h1 : 20695 ≤ n) (h2 : n ≤ 41387) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41387, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk602 (n : ℕ) (h1 : 20707 ≤ n) (h2 : n ≤ 41411) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41411, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk603 (n : ℕ) (h1 : 20761 ≤ n) (h2 : n ≤ 41519) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41519, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk604 (n : ℕ) (h1 : 20806 ≤ n) (h2 : n ≤ 41609) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41609, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk605 (n : ℕ) (h1 : 20881 ≤ n) (h2 : n ≤ 41759) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41759, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk606 (n : ℕ) (h1 : 20926 ≤ n) (h2 : n ≤ 41849) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41849, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk607 (n : ℕ) (h1 : 20980 ≤ n) (h2 : n ≤ 41957) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41957, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk608 (n : ℕ) (h1 : 20992 ≤ n) (h2 : n ≤ 41981) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨41981, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk609 (n : ℕ) (h1 : 21010 ≤ n) (h2 : n ≤ 42017) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42017, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk610 (n : ℕ) (h1 : 21037 ≤ n) (h2 : n ≤ 42071) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42071, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk611 (n : ℕ) (h1 : 21091 ≤ n) (h2 : n ≤ 42179) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42179, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk612 (n : ℕ) (h1 : 21112 ≤ n) (h2 : n ≤ 42221) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42221, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk613 (n : ℕ) (h1 : 21142 ≤ n) (h2 : n ≤ 42281) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42281, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk614 (n : ℕ) (h1 : 21205 ≤ n) (h2 : n ≤ 42407) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42407, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk615 (n : ℕ) (h1 : 21232 ≤ n) (h2 : n ≤ 42461) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42461, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk616 (n : ℕ) (h1 : 21286 ≤ n) (h2 : n ≤ 42569) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42569, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk617 (n : ℕ) (h1 : 21322 ≤ n) (h2 : n ≤ 42641) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42641, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk618 (n : ℕ) (h1 : 21352 ≤ n) (h2 : n ≤ 42701) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42701, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk619 (n : ℕ) (h1 : 21421 ≤ n) (h2 : n ≤ 42839) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42839, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk620 (n : ℕ) (h1 : 21451 ≤ n) (h2 : n ≤ 42899) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨42899, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk621 (n : ℕ) (h1 : 21526 ≤ n) (h2 : n ≤ 43049) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43049, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk622 (n : ℕ) (h1 : 21661 ≤ n) (h2 : n ≤ 43319) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43319, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk623 (n : ℕ) (h1 : 21700 ≤ n) (h2 : n ≤ 43397) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43397, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk624 (n : ℕ) (h1 : 21772 ≤ n) (h2 : n ≤ 43541) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43541, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk625 (n : ℕ) (h1 : 21790 ≤ n) (h2 : n ≤ 43577) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43577, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk626 (n : ℕ) (h1 : 21805 ≤ n) (h2 : n ≤ 43607) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43607, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk627 (n : ℕ) (h1 : 21826 ≤ n) (h2 : n ≤ 43649) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43649, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk628 (n : ℕ) (h1 : 21892 ≤ n) (h2 : n ≤ 43781) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43781, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk629 (n : ℕ) (h1 : 21895 ≤ n) (h2 : n ≤ 43787) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43787, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk630 (n : ℕ) (h1 : 21946 ≤ n) (h2 : n ≤ 43889) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43889, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk631 (n : ℕ) (h1 : 21982 ≤ n) (h2 : n ≤ 43961) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨43961, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk632 (n : ℕ) (h1 : 22015 ≤ n) (h2 : n ≤ 44027) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44027, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk633 (n : ℕ) (h1 : 22045 ≤ n) (h2 : n ≤ 44087) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44087, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk634 (n : ℕ) (h1 : 22066 ≤ n) (h2 : n ≤ 44129) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44129, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk635 (n : ℕ) (h1 : 22102 ≤ n) (h2 : n ≤ 44201) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44201, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk636 (n : ℕ) (h1 : 22135 ≤ n) (h2 : n ≤ 44267) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44267, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk637 (n : ℕ) (h1 : 22141 ≤ n) (h2 : n ≤ 44279) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44279, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk638 (n : ℕ) (h1 : 22192 ≤ n) (h2 : n ≤ 44381) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44381, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk639 (n : ℕ) (h1 : 22267 ≤ n) (h2 : n ≤ 44531) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44531, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk640 (n : ℕ) (h1 : 22312 ≤ n) (h2 : n ≤ 44621) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44621, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk641 (n : ℕ) (h1 : 22351 ≤ n) (h2 : n ≤ 44699) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44699, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk642 (n : ℕ) (h1 : 22387 ≤ n) (h2 : n ≤ 44771) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨44771, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk643 (n : ℕ) (h1 : 22561 ≤ n) (h2 : n ≤ 45119) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨45119, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk644 (n : ℕ) (h1 : 22570 ≤ n) (h2 : n ≤ 45137) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨45137, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk645 (n : ℕ) (h1 : 22591 ≤ n) (h2 : n ≤ 45179) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨45179, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk646 (n : ℕ) (h1 : 22660 ≤ n) (h2 : n ≤ 45317) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨45317, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk647 (n : ℕ) (h1 : 22672 ≤ n) (h2 : n ≤ 45341) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨45341, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk648 (n : ℕ) (h1 : 22795 ≤ n) (h2 : n ≤ 45587) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨45587, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk649 (n : ℕ) (h1 : 22912 ≤ n) (h2 : n ≤ 45821) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨45821, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk650 (n : ℕ) (h1 : 23026 ≤ n) (h2 : n ≤ 46049) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46049, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk651 (n : ℕ) (h1 : 23047 ≤ n) (h2 : n ≤ 46091) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46091, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk652 (n : ℕ) (h1 : 23092 ≤ n) (h2 : n ≤ 46181) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46181, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk653 (n : ℕ) (h1 : 23137 ≤ n) (h2 : n ≤ 46271) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46271, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk654 (n : ℕ) (h1 : 23155 ≤ n) (h2 : n ≤ 46307) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46307, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk655 (n : ℕ) (h1 : 23176 ≤ n) (h2 : n ≤ 46349) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46349, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk656 (n : ℕ) (h1 : 23221 ≤ n) (h2 : n ≤ 46439) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46439, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk657 (n : ℕ) (h1 : 23296 ≤ n) (h2 : n ≤ 46589) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46589, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk658 (n : ℕ) (h1 : 23341 ≤ n) (h2 : n ≤ 46679) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46679, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk659 (n : ℕ) (h1 : 23386 ≤ n) (h2 : n ≤ 46769) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46769, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk660 (n : ℕ) (h1 : 23410 ≤ n) (h2 : n ≤ 46817) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46817, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk661 (n : ℕ) (h1 : 23416 ≤ n) (h2 : n ≤ 46829) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨46829, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk662 (n : ℕ) (h1 : 23530 ≤ n) (h2 : n ≤ 47057) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47057, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk663 (n : ℕ) (h1 : 23575 ≤ n) (h2 : n ≤ 47147) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47147, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk664 (n : ℕ) (h1 : 23677 ≤ n) (h2 : n ≤ 47351) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47351, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk665 (n : ℕ) (h1 : 23695 ≤ n) (h2 : n ≤ 47387) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47387, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk666 (n : ℕ) (h1 : 23710 ≤ n) (h2 : n ≤ 47417) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47417, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk667 (n : ℕ) (h1 : 23830 ≤ n) (h2 : n ≤ 47657) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47657, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk668 (n : ℕ) (h1 : 23851 ≤ n) (h2 : n ≤ 47699) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47699, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk669 (n : ℕ) (h1 : 23857 ≤ n) (h2 : n ≤ 47711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk670 (n : ℕ) (h1 : 23872 ≤ n) (h2 : n ≤ 47741) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47741, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk671 (n : ℕ) (h1 : 23890 ≤ n) (h2 : n ≤ 47777) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47777, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk672 (n : ℕ) (h1 : 23905 ≤ n) (h2 : n ≤ 47807) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨47807, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk673 (n : ℕ) (h1 : 24061 ≤ n) (h2 : n ≤ 48119) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48119, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk674 (n : ℕ) (h1 : 24157 ≤ n) (h2 : n ≤ 48311) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48311, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk675 (n : ℕ) (h1 : 24205 ≤ n) (h2 : n ≤ 48407) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48407, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk676 (n : ℕ) (h1 : 24241 ≤ n) (h2 : n ≤ 48479) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48479, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk677 (n : ℕ) (h1 : 24271 ≤ n) (h2 : n ≤ 48539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk678 (n : ℕ) (h1 : 24325 ≤ n) (h2 : n ≤ 48647) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48647, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk679 (n : ℕ) (h1 : 24340 ≤ n) (h2 : n ≤ 48677) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48677, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk680 (n : ℕ) (h1 : 24367 ≤ n) (h2 : n ≤ 48731) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48731, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk681 (n : ℕ) (h1 : 24391 ≤ n) (h2 : n ≤ 48779) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48779, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk682 (n : ℕ) (h1 : 24412 ≤ n) (h2 : n ≤ 48821) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48821, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk683 (n : ℕ) (h1 : 24430 ≤ n) (h2 : n ≤ 48857) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48857, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk684 (n : ℕ) (h1 : 24436 ≤ n) (h2 : n ≤ 48869) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48869, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk685 (n : ℕ) (h1 : 24496 ≤ n) (h2 : n ≤ 48989) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨48989, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk686 (n : ℕ) (h1 : 24517 ≤ n) (h2 : n ≤ 49031) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49031, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk687 (n : ℕ) (h1 : 24562 ≤ n) (h2 : n ≤ 49121) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49121, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk688 (n : ℕ) (h1 : 24586 ≤ n) (h2 : n ≤ 49169) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49169, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk689 (n : ℕ) (h1 : 24601 ≤ n) (h2 : n ≤ 49199) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49199, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk690 (n : ℕ) (h1 : 24640 ≤ n) (h2 : n ≤ 49277) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49277, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk691 (n : ℕ) (h1 : 24667 ≤ n) (h2 : n ≤ 49331) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49331, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk692 (n : ℕ) (h1 : 24685 ≤ n) (h2 : n ≤ 49367) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49367, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk693 (n : ℕ) (h1 : 24697 ≤ n) (h2 : n ≤ 49391) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49391, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk694 (n : ℕ) (h1 : 24706 ≤ n) (h2 : n ≤ 49409) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49409, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk695 (n : ℕ) (h1 : 24766 ≤ n) (h2 : n ≤ 49529) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49529, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk696 (n : ℕ) (h1 : 24775 ≤ n) (h2 : n ≤ 49547) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49547, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk697 (n : ℕ) (h1 : 24835 ≤ n) (h2 : n ≤ 49667) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49667, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk698 (n : ℕ) (h1 : 24871 ≤ n) (h2 : n ≤ 49739) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49739, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk699 (n : ℕ) (h1 : 24895 ≤ n) (h2 : n ≤ 49787) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49787, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk700 (n : ℕ) (h1 : 24961 ≤ n) (h2 : n ≤ 49919) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49919, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk701 (n : ℕ) (h1 : 24970 ≤ n) (h2 : n ≤ 49937) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49937, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk702 (n : ℕ) (h1 : 24997 ≤ n) (h2 : n ≤ 49991) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨49991, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk703 (n : ℕ) (h1 : 25012 ≤ n) (h2 : n ≤ 50021) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50021, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk704 (n : ℕ) (h1 : 25027 ≤ n) (h2 : n ≤ 50051) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50051, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk705 (n : ℕ) (h1 : 25066 ≤ n) (h2 : n ≤ 50129) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50129, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk706 (n : ℕ) (h1 : 25132 ≤ n) (h2 : n ≤ 50261) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50261, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk707 (n : ℕ) (h1 : 25231 ≤ n) (h2 : n ≤ 50459) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50459, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk708 (n : ℕ) (h1 : 25276 ≤ n) (h2 : n ≤ 50549) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50549, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk709 (n : ℕ) (h1 : 25297 ≤ n) (h2 : n ≤ 50591) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50591, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk710 (n : ℕ) (h1 : 25447 ≤ n) (h2 : n ≤ 50891) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50891, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk711 (n : ℕ) (h1 : 25486 ≤ n) (h2 : n ≤ 50969) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨50969, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk712 (n : ℕ) (h1 : 25531 ≤ n) (h2 : n ≤ 51059) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51059, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk713 (n : ℕ) (h1 : 25567 ≤ n) (h2 : n ≤ 51131) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51131, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk714 (n : ℕ) (h1 : 25600 ≤ n) (h2 : n ≤ 51197) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51197, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk715 (n : ℕ) (h1 : 25621 ≤ n) (h2 : n ≤ 51239) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51239, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk716 (n : ℕ) (h1 : 25672 ≤ n) (h2 : n ≤ 51341) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51341, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk717 (n : ℕ) (h1 : 25675 ≤ n) (h2 : n ≤ 51347) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51347, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk718 (n : ℕ) (h1 : 25711 ≤ n) (h2 : n ≤ 51419) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51419, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk719 (n : ℕ) (h1 : 25720 ≤ n) (h2 : n ≤ 51437) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51437, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk720 (n : ℕ) (h1 : 25741 ≤ n) (h2 : n ≤ 51479) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51479, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk721 (n : ℕ) (h1 : 25861 ≤ n) (h2 : n ≤ 51719) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51719, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk722 (n : ℕ) (h1 : 25885 ≤ n) (h2 : n ≤ 51767) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51767, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk723 (n : ℕ) (h1 : 25915 ≤ n) (h2 : n ≤ 51827) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51827, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk724 (n : ℕ) (h1 : 25936 ≤ n) (h2 : n ≤ 51869) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51869, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk725 (n : ℕ) (h1 : 25987 ≤ n) (h2 : n ≤ 51971) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨51971, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk726 (n : ℕ) (h1 : 26035 ≤ n) (h2 : n ≤ 52067) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨52067, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk727 (n : ℕ) (h1 : 26092 ≤ n) (h2 : n ≤ 52181) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨52181, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk728 (n : ℕ) (h1 : 26146 ≤ n) (h2 : n ≤ 52289) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨52289, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk729 (n : ℕ) (h1 : 26182 ≤ n) (h2 : n ≤ 52361) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨52361, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk730 (n : ℕ) (h1 : 26272 ≤ n) (h2 : n ≤ 52541) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨52541, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk731 (n : ℕ) (h1 : 26356 ≤ n) (h2 : n ≤ 52709) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨52709, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk732 (n : ℕ) (h1 : 26431 ≤ n) (h2 : n ≤ 52859) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨52859, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk733 (n : ℕ) (h1 : 26452 ≤ n) (h2 : n ≤ 52901) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨52901, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk734 (n : ℕ) (h1 : 26545 ≤ n) (h2 : n ≤ 53087) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53087, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk735 (n : ℕ) (h1 : 26575 ≤ n) (h2 : n ≤ 53147) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53147, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk736 (n : ℕ) (h1 : 26587 ≤ n) (h2 : n ≤ 53171) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53171, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk737 (n : ℕ) (h1 : 26617 ≤ n) (h2 : n ≤ 53231) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53231, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk738 (n : ℕ) (h1 : 26635 ≤ n) (h2 : n ≤ 53267) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53267, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk739 (n : ℕ) (h1 : 26641 ≤ n) (h2 : n ≤ 53279) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53279, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk740 (n : ℕ) (h1 : 26776 ≤ n) (h2 : n ≤ 53549) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53549, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk741 (n : ℕ) (h1 : 26797 ≤ n) (h2 : n ≤ 53591) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53591, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk742 (n : ℕ) (h1 : 26806 ≤ n) (h2 : n ≤ 53609) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53609, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk743 (n : ℕ) (h1 : 26860 ≤ n) (h2 : n ≤ 53717) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53717, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk744 (n : ℕ) (h1 : 26950 ≤ n) (h2 : n ≤ 53897) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨53897, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk745 (n : ℕ) (h1 : 27007 ≤ n) (h2 : n ≤ 54011) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨54011, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk746 (n : ℕ) (h1 : 27202 ≤ n) (h2 : n ≤ 54401) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨54401, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk747 (n : ℕ) (h1 : 27211 ≤ n) (h2 : n ≤ 54419) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨54419, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk748 (n : ℕ) (h1 : 27250 ≤ n) (h2 : n ≤ 54497) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨54497, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk749 (n : ℕ) (h1 : 27271 ≤ n) (h2 : n ≤ 54539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨54539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk750 (n : ℕ) (h1 : 27292 ≤ n) (h2 : n ≤ 54581) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨54581, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk751 (n : ℕ) (h1 : 27316 ≤ n) (h2 : n ≤ 54629) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨54629, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk752 (n : ℕ) (h1 : 27460 ≤ n) (h2 : n ≤ 54917) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨54917, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk753 (n : ℕ) (h1 : 27526 ≤ n) (h2 : n ≤ 55049) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55049, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk754 (n : ℕ) (h1 : 27610 ≤ n) (h2 : n ≤ 55217) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55217, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk755 (n : ℕ) (h1 : 27667 ≤ n) (h2 : n ≤ 55331) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55331, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk756 (n : ℕ) (h1 : 27670 ≤ n) (h2 : n ≤ 55337) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55337, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk757 (n : ℕ) (h1 : 27721 ≤ n) (h2 : n ≤ 55439) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55439, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk758 (n : ℕ) (h1 : 27811 ≤ n) (h2 : n ≤ 55619) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55619, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk759 (n : ℕ) (h1 : 27817 ≤ n) (h2 : n ≤ 55631) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55631, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk760 (n : ℕ) (h1 : 27832 ≤ n) (h2 : n ≤ 55661) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55661, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk761 (n : ℕ) (h1 : 27910 ≤ n) (h2 : n ≤ 55817) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55817, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk762 (n : ℕ) (h1 : 27952 ≤ n) (h2 : n ≤ 55901) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55901, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk763 (n : ℕ) (h1 : 27967 ≤ n) (h2 : n ≤ 55931) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨55931, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk764 (n : ℕ) (h1 : 28021 ≤ n) (h2 : n ≤ 56039) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56039, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk765 (n : ℕ) (h1 : 28051 ≤ n) (h2 : n ≤ 56099) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56099, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk766 (n : ℕ) (h1 : 28105 ≤ n) (h2 : n ≤ 56207) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56207, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk767 (n : ℕ) (h1 : 28120 ≤ n) (h2 : n ≤ 56237) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56237, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk768 (n : ℕ) (h1 : 28135 ≤ n) (h2 : n ≤ 56267) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56267, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk769 (n : ℕ) (h1 : 28240 ≤ n) (h2 : n ≤ 56477) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56477, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk770 (n : ℕ) (h1 : 28252 ≤ n) (h2 : n ≤ 56501) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56501, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk771 (n : ℕ) (h1 : 28267 ≤ n) (h2 : n ≤ 56531) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56531, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk772 (n : ℕ) (h1 : 28300 ≤ n) (h2 : n ≤ 56597) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56597, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk773 (n : ℕ) (h1 : 28357 ≤ n) (h2 : n ≤ 56711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk774 (n : ℕ) (h1 : 28405 ≤ n) (h2 : n ≤ 56807) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56807, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk775 (n : ℕ) (h1 : 28447 ≤ n) (h2 : n ≤ 56891) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56891, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk776 (n : ℕ) (h1 : 28456 ≤ n) (h2 : n ≤ 56909) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56909, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk777 (n : ℕ) (h1 : 28462 ≤ n) (h2 : n ≤ 56921) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨56921, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk778 (n : ℕ) (h1 : 28597 ≤ n) (h2 : n ≤ 57191) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57191, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk779 (n : ℕ) (h1 : 28612 ≤ n) (h2 : n ≤ 57221) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57221, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk780 (n : ℕ) (h1 : 28636 ≤ n) (h2 : n ≤ 57269) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57269, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk781 (n : ℕ) (h1 : 28666 ≤ n) (h2 : n ≤ 57329) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57329, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk782 (n : ℕ) (h1 : 28675 ≤ n) (h2 : n ≤ 57347) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57347, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk783 (n : ℕ) (h1 : 28765 ≤ n) (h2 : n ≤ 57527) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57527, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk784 (n : ℕ) (h1 : 28780 ≤ n) (h2 : n ≤ 57557) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57557, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk785 (n : ℕ) (h1 : 28897 ≤ n) (h2 : n ≤ 57791) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57791, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk786 (n : ℕ) (h1 : 28951 ≤ n) (h2 : n ≤ 57899) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨57899, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk787 (n : ℕ) (h1 : 29056 ≤ n) (h2 : n ≤ 58109) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58109, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk788 (n : ℕ) (h1 : 29077 ≤ n) (h2 : n ≤ 58151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk789 (n : ℕ) (h1 : 29086 ≤ n) (h2 : n ≤ 58169) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58169, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk790 (n : ℕ) (h1 : 29116 ≤ n) (h2 : n ≤ 58229) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58229, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk791 (n : ℕ) (h1 : 29185 ≤ n) (h2 : n ≤ 58367) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58367, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk792 (n : ℕ) (h1 : 29197 ≤ n) (h2 : n ≤ 58391) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58391, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk793 (n : ℕ) (h1 : 29221 ≤ n) (h2 : n ≤ 58439) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58439, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk794 (n : ℕ) (h1 : 29227 ≤ n) (h2 : n ≤ 58451) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58451, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk795 (n : ℕ) (h1 : 29302 ≤ n) (h2 : n ≤ 58601) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58601, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk796 (n : ℕ) (h1 : 29395 ≤ n) (h2 : n ≤ 58787) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58787, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk797 (n : ℕ) (h1 : 29455 ≤ n) (h2 : n ≤ 58907) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨58907, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk798 (n : ℕ) (h1 : 29506 ≤ n) (h2 : n ≤ 59009) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59009, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk799 (n : ℕ) (h1 : 29512 ≤ n) (h2 : n ≤ 59021) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59021, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk800 (n : ℕ) (h1 : 29527 ≤ n) (h2 : n ≤ 59051) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59051, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk801 (n : ℕ) (h1 : 29605 ≤ n) (h2 : n ≤ 59207) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59207, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk802 (n : ℕ) (h1 : 29611 ≤ n) (h2 : n ≤ 59219) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59219, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk803 (n : ℕ) (h1 : 29680 ≤ n) (h2 : n ≤ 59357) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59357, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk804 (n : ℕ) (h1 : 29710 ≤ n) (h2 : n ≤ 59417) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59417, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk805 (n : ℕ) (h1 : 29722 ≤ n) (h2 : n ≤ 59441) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59441, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk806 (n : ℕ) (h1 : 29737 ≤ n) (h2 : n ≤ 59471) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59471, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk807 (n : ℕ) (h1 : 29815 ≤ n) (h2 : n ≤ 59627) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59627, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk808 (n : ℕ) (h1 : 29836 ≤ n) (h2 : n ≤ 59669) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨59669, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk809 (n : ℕ) (h1 : 30046 ≤ n) (h2 : n ≤ 60089) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60089, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk810 (n : ℕ) (h1 : 30052 ≤ n) (h2 : n ≤ 60101) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60101, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk811 (n : ℕ) (h1 : 30085 ≤ n) (h2 : n ≤ 60167) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60167, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk812 (n : ℕ) (h1 : 30130 ≤ n) (h2 : n ≤ 60257) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60257, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk813 (n : ℕ) (h1 : 30325 ≤ n) (h2 : n ≤ 60647) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60647, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk814 (n : ℕ) (h1 : 30331 ≤ n) (h2 : n ≤ 60659) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60659, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk815 (n : ℕ) (h1 : 30382 ≤ n) (h2 : n ≤ 60761) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60761, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk816 (n : ℕ) (h1 : 30445 ≤ n) (h2 : n ≤ 60887) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60887, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk817 (n : ℕ) (h1 : 30451 ≤ n) (h2 : n ≤ 60899) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60899, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk818 (n : ℕ) (h1 : 30460 ≤ n) (h2 : n ≤ 60917) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨60917, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk819 (n : ℕ) (h1 : 30577 ≤ n) (h2 : n ≤ 61151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨61151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk820 (n : ℕ) (h1 : 30667 ≤ n) (h2 : n ≤ 61331) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨61331, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk821 (n : ℕ) (h1 : 30691 ≤ n) (h2 : n ≤ 61379) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨61379, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk822 (n : ℕ) (h1 : 30736 ≤ n) (h2 : n ≤ 61469) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨61469, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk823 (n : ℕ) (h1 : 30781 ≤ n) (h2 : n ≤ 61559) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨61559, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk824 (n : ℕ) (h1 : 30991 ≤ n) (h2 : n ≤ 61979) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨61979, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk825 (n : ℕ) (h1 : 31066 ≤ n) (h2 : n ≤ 62129) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨62129, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk826 (n : ℕ) (h1 : 31072 ≤ n) (h2 : n ≤ 62141) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨62141, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk827 (n : ℕ) (h1 : 31096 ≤ n) (h2 : n ≤ 62189) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨62189, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk828 (n : ℕ) (h1 : 31150 ≤ n) (h2 : n ≤ 62297) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨62297, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk829 (n : ℕ) (h1 : 31465 ≤ n) (h2 : n ≤ 62927) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨62927, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk830 (n : ℕ) (h1 : 31486 ≤ n) (h2 : n ≤ 62969) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨62969, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk831 (n : ℕ) (h1 : 31492 ≤ n) (h2 : n ≤ 62981) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨62981, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk832 (n : ℕ) (h1 : 31495 ≤ n) (h2 : n ≤ 62987) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨62987, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk833 (n : ℕ) (h1 : 31516 ≤ n) (h2 : n ≤ 63029) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63029, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk834 (n : ℕ) (h1 : 31600 ≤ n) (h2 : n ≤ 63197) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63197, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk835 (n : ℕ) (h1 : 31657 ≤ n) (h2 : n ≤ 63311) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63311, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk836 (n : ℕ) (h1 : 31696 ≤ n) (h2 : n ≤ 63389) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63389, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk837 (n : ℕ) (h1 : 31711 ≤ n) (h2 : n ≤ 63419) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63419, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk838 (n : ℕ) (h1 : 31795 ≤ n) (h2 : n ≤ 63587) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63587, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk839 (n : ℕ) (h1 : 31801 ≤ n) (h2 : n ≤ 63599) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63599, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk840 (n : ℕ) (h1 : 31825 ≤ n) (h2 : n ≤ 63647) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63647, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk841 (n : ℕ) (h1 : 31846 ≤ n) (h2 : n ≤ 63689) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63689, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk842 (n : ℕ) (h1 : 31921 ≤ n) (h2 : n ≤ 63839) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨63839, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk843 (n : ℕ) (h1 : 32077 ≤ n) (h2 : n ≤ 64151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk844 (n : ℕ) (h1 : 32095 ≤ n) (h2 : n ≤ 64187) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64187, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk845 (n : ℕ) (h1 : 32152 ≤ n) (h2 : n ≤ 64301) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64301, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk846 (n : ℕ) (h1 : 32227 ≤ n) (h2 : n ≤ 64451) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64451, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk847 (n : ℕ) (h1 : 32290 ≤ n) (h2 : n ≤ 64577) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64577, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk848 (n : ℕ) (h1 : 32332 ≤ n) (h2 : n ≤ 64661) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64661, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk849 (n : ℕ) (h1 : 32392 ≤ n) (h2 : n ≤ 64781) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64781, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk850 (n : ℕ) (h1 : 32440 ≤ n) (h2 : n ≤ 64877) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64877, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk851 (n : ℕ) (h1 : 32461 ≤ n) (h2 : n ≤ 64919) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨64919, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk852 (n : ℕ) (h1 : 32515 ≤ n) (h2 : n ≤ 65027) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65027, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk853 (n : ℕ) (h1 : 32551 ≤ n) (h2 : n ≤ 65099) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65099, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk854 (n : ℕ) (h1 : 32587 ≤ n) (h2 : n ≤ 65171) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65171, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk855 (n : ℕ) (h1 : 32635 ≤ n) (h2 : n ≤ 65267) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65267, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk856 (n : ℕ) (h1 : 32725 ≤ n) (h2 : n ≤ 65447) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65447, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk857 (n : ℕ) (h1 : 32761 ≤ n) (h2 : n ≤ 65519) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65519, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk858 (n : ℕ) (h1 : 32770 ≤ n) (h2 : n ≤ 65537) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65537, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk859 (n : ℕ) (h1 : 32791 ≤ n) (h2 : n ≤ 65579) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65579, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk860 (n : ℕ) (h1 : 32851 ≤ n) (h2 : n ≤ 65699) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65699, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk861 (n : ℕ) (h1 : 32860 ≤ n) (h2 : n ≤ 65717) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65717, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk862 (n : ℕ) (h1 : 32866 ≤ n) (h2 : n ≤ 65729) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65729, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk863 (n : ℕ) (h1 : 32920 ≤ n) (h2 : n ≤ 65837) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65837, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk864 (n : ℕ) (h1 : 32965 ≤ n) (h2 : n ≤ 65927) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65927, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk865 (n : ℕ) (h1 : 32992 ≤ n) (h2 : n ≤ 65981) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨65981, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk866 (n : ℕ) (h1 : 33055 ≤ n) (h2 : n ≤ 66107) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨66107, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk867 (n : ℕ) (h1 : 33181 ≤ n) (h2 : n ≤ 66359) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨66359, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk868 (n : ℕ) (h1 : 33286 ≤ n) (h2 : n ≤ 66569) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨66569, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk869 (n : ℕ) (h1 : 33376 ≤ n) (h2 : n ≤ 66749) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨66749, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk870 (n : ℕ) (h1 : 33427 ≤ n) (h2 : n ≤ 66851) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨66851, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk871 (n : ℕ) (h1 : 33475 ≤ n) (h2 : n ≤ 66947) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨66947, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk872 (n : ℕ) (h1 : 33571 ≤ n) (h2 : n ≤ 67139) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67139, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk873 (n : ℕ) (h1 : 33595 ≤ n) (h2 : n ≤ 67187) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67187, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk874 (n : ℕ) (h1 : 33607 ≤ n) (h2 : n ≤ 67211) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67211, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk875 (n : ℕ) (h1 : 33610 ≤ n) (h2 : n ≤ 67217) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67217, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk876 (n : ℕ) (h1 : 33637 ≤ n) (h2 : n ≤ 67271) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67271, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk877 (n : ℕ) (h1 : 33706 ≤ n) (h2 : n ≤ 67409) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67409, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk878 (n : ℕ) (h1 : 33715 ≤ n) (h2 : n ≤ 67427) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67427, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk879 (n : ℕ) (h1 : 33790 ≤ n) (h2 : n ≤ 67577) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67577, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk880 (n : ℕ) (h1 : 33880 ≤ n) (h2 : n ≤ 67757) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67757, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk881 (n : ℕ) (h1 : 33967 ≤ n) (h2 : n ≤ 67931) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨67931, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk882 (n : ℕ) (h1 : 34057 ≤ n) (h2 : n ≤ 68111) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68111, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk883 (n : ℕ) (h1 : 34105 ≤ n) (h2 : n ≤ 68207) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68207, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk884 (n : ℕ) (h1 : 34141 ≤ n) (h2 : n ≤ 68279) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68279, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk885 (n : ℕ) (h1 : 34225 ≤ n) (h2 : n ≤ 68447) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68447, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk886 (n : ℕ) (h1 : 34246 ≤ n) (h2 : n ≤ 68489) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68489, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk887 (n : ℕ) (h1 : 34357 ≤ n) (h2 : n ≤ 68711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk888 (n : ℕ) (h1 : 34411 ≤ n) (h2 : n ≤ 68819) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68819, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk889 (n : ℕ) (h1 : 34441 ≤ n) (h2 : n ≤ 68879) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68879, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk890 (n : ℕ) (h1 : 34450 ≤ n) (h2 : n ≤ 68897) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨68897, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk891 (n : ℕ) (h1 : 34516 ≤ n) (h2 : n ≤ 69029) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69029, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk892 (n : ℕ) (h1 : 34576 ≤ n) (h2 : n ≤ 69149) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69149, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk893 (n : ℕ) (h1 : 34597 ≤ n) (h2 : n ≤ 69191) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69191, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk894 (n : ℕ) (h1 : 34630 ≤ n) (h2 : n ≤ 69257) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69257, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk895 (n : ℕ) (h1 : 34702 ≤ n) (h2 : n ≤ 69401) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69401, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk896 (n : ℕ) (h1 : 34747 ≤ n) (h2 : n ≤ 69491) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69491, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk897 (n : ℕ) (h1 : 34750 ≤ n) (h2 : n ≤ 69497) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69497, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk898 (n : ℕ) (h1 : 34870 ≤ n) (h2 : n ≤ 69737) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69737, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk899 (n : ℕ) (h1 : 34882 ≤ n) (h2 : n ≤ 69761) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69761, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk900 (n : ℕ) (h1 : 34915 ≤ n) (h2 : n ≤ 69827) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69827, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk901 (n : ℕ) (h1 : 34930 ≤ n) (h2 : n ≤ 69857) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69857, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk902 (n : ℕ) (h1 : 34966 ≤ n) (h2 : n ≤ 69929) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨69929, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk903 (n : ℕ) (h1 : 35002 ≤ n) (h2 : n ≤ 70001) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70001, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk904 (n : ℕ) (h1 : 35062 ≤ n) (h2 : n ≤ 70121) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70121, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk905 (n : ℕ) (h1 : 35071 ≤ n) (h2 : n ≤ 70139) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70139, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk906 (n : ℕ) (h1 : 35092 ≤ n) (h2 : n ≤ 70181) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70181, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk907 (n : ℕ) (h1 : 35101 ≤ n) (h2 : n ≤ 70199) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70199, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk908 (n : ℕ) (h1 : 35191 ≤ n) (h2 : n ≤ 70379) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70379, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk909 (n : ℕ) (h1 : 35230 ≤ n) (h2 : n ≤ 70457) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70457, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk910 (n : ℕ) (h1 : 35245 ≤ n) (h2 : n ≤ 70487) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70487, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk911 (n : ℕ) (h1 : 35287 ≤ n) (h2 : n ≤ 70571) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70571, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk912 (n : ℕ) (h1 : 35311 ≤ n) (h2 : n ≤ 70619) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70619, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk913 (n : ℕ) (h1 : 35422 ≤ n) (h2 : n ≤ 70841) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70841, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk914 (n : ℕ) (h1 : 35440 ≤ n) (h2 : n ≤ 70877) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70877, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk915 (n : ℕ) (h1 : 35461 ≤ n) (h2 : n ≤ 70919) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70919, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk916 (n : ℕ) (h1 : 35476 ≤ n) (h2 : n ≤ 70949) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70949, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk917 (n : ℕ) (h1 : 35491 ≤ n) (h2 : n ≤ 70979) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70979, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk918 (n : ℕ) (h1 : 35500 ≤ n) (h2 : n ≤ 70997) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨70997, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk919 (n : ℕ) (h1 : 35632 ≤ n) (h2 : n ≤ 71261) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71261, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk920 (n : ℕ) (h1 : 35665 ≤ n) (h2 : n ≤ 71327) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71327, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk921 (n : ℕ) (h1 : 35671 ≤ n) (h2 : n ≤ 71339) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71339, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk922 (n : ℕ) (h1 : 35695 ≤ n) (h2 : n ≤ 71387) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71387, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk923 (n : ℕ) (h1 : 35707 ≤ n) (h2 : n ≤ 71411) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71411, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk924 (n : ℕ) (h1 : 35737 ≤ n) (h2 : n ≤ 71471) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71471, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk925 (n : ℕ) (h1 : 35776 ≤ n) (h2 : n ≤ 71549) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71549, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk926 (n : ℕ) (h1 : 35857 ≤ n) (h2 : n ≤ 71711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk927 (n : ℕ) (h1 : 35905 ≤ n) (h2 : n ≤ 71807) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71807, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk928 (n : ℕ) (h1 : 35941 ≤ n) (h2 : n ≤ 71879) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨71879, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk929 (n : ℕ) (h1 : 36046 ≤ n) (h2 : n ≤ 72089) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72089, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk930 (n : ℕ) (h1 : 36052 ≤ n) (h2 : n ≤ 72101) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72101, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk931 (n : ℕ) (h1 : 36085 ≤ n) (h2 : n ≤ 72167) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72167, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk932 (n : ℕ) (h1 : 36112 ≤ n) (h2 : n ≤ 72221) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72221, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk933 (n : ℕ) (h1 : 36115 ≤ n) (h2 : n ≤ 72227) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72227, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk934 (n : ℕ) (h1 : 36127 ≤ n) (h2 : n ≤ 72251) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72251, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk935 (n : ℕ) (h1 : 36136 ≤ n) (h2 : n ≤ 72269) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72269, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk936 (n : ℕ) (h1 : 36235 ≤ n) (h2 : n ≤ 72467) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72467, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk937 (n : ℕ) (h1 : 36325 ≤ n) (h2 : n ≤ 72647) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72647, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk938 (n : ℕ) (h1 : 36337 ≤ n) (h2 : n ≤ 72671) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72671, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk939 (n : ℕ) (h1 : 36436 ≤ n) (h2 : n ≤ 72869) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨72869, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk940 (n : ℕ) (h1 : 36520 ≤ n) (h2 : n ≤ 73037) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨73037, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk941 (n : ℕ) (h1 : 36532 ≤ n) (h2 : n ≤ 73061) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨73061, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk942 (n : ℕ) (h1 : 36682 ≤ n) (h2 : n ≤ 73361) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨73361, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk943 (n : ℕ) (h1 : 36805 ≤ n) (h2 : n ≤ 73607) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨73607, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk944 (n : ℕ) (h1 : 36841 ≤ n) (h2 : n ≤ 73679) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨73679, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk945 (n : ℕ) (h1 : 36925 ≤ n) (h2 : n ≤ 73847) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨73847, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk946 (n : ℕ) (h1 : 37051 ≤ n) (h2 : n ≤ 74099) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74099, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk947 (n : ℕ) (h1 : 37081 ≤ n) (h2 : n ≤ 74159) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74159, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk948 (n : ℕ) (h1 : 37102 ≤ n) (h2 : n ≤ 74201) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74201, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk949 (n : ℕ) (h1 : 37192 ≤ n) (h2 : n ≤ 74381) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74381, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk950 (n : ℕ) (h1 : 37207 ≤ n) (h2 : n ≤ 74411) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74411, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk951 (n : ℕ) (h1 : 37255 ≤ n) (h2 : n ≤ 74507) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74507, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk952 (n : ℕ) (h1 : 37306 ≤ n) (h2 : n ≤ 74609) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74609, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk953 (n : ℕ) (h1 : 37360 ≤ n) (h2 : n ≤ 74717) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74717, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk954 (n : ℕ) (h1 : 37366 ≤ n) (h2 : n ≤ 74729) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74729, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk955 (n : ℕ) (h1 : 37381 ≤ n) (h2 : n ≤ 74759) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨74759, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk956 (n : ℕ) (h1 : 37507 ≤ n) (h2 : n ≤ 75011) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75011, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk957 (n : ℕ) (h1 : 37585 ≤ n) (h2 : n ≤ 75167) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75167, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk958 (n : ℕ) (h1 : 37606 ≤ n) (h2 : n ≤ 75209) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75209, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk959 (n : ℕ) (h1 : 37696 ≤ n) (h2 : n ≤ 75389) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75389, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk960 (n : ℕ) (h1 : 37702 ≤ n) (h2 : n ≤ 75401) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75401, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk961 (n : ℕ) (h1 : 37771 ≤ n) (h2 : n ≤ 75539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk962 (n : ℕ) (h1 : 37810 ≤ n) (h2 : n ≤ 75617) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75617, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk963 (n : ℕ) (h1 : 37855 ≤ n) (h2 : n ≤ 75707) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75707, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk964 (n : ℕ) (h1 : 37996 ≤ n) (h2 : n ≤ 75989) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨75989, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk965 (n : ℕ) (h1 : 38002 ≤ n) (h2 : n ≤ 76001) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76001, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk966 (n : ℕ) (h1 : 38041 ≤ n) (h2 : n ≤ 76079) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76079, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk967 (n : ℕ) (h1 : 38080 ≤ n) (h2 : n ≤ 76157) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76157, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk968 (n : ℕ) (h1 : 38131 ≤ n) (h2 : n ≤ 76259) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76259, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk969 (n : ℕ) (h1 : 38185 ≤ n) (h2 : n ≤ 76367) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76367, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk970 (n : ℕ) (h1 : 38212 ≤ n) (h2 : n ≤ 76421) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76421, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk971 (n : ℕ) (h1 : 38272 ≤ n) (h2 : n ≤ 76541) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76541, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk972 (n : ℕ) (h1 : 38326 ≤ n) (h2 : n ≤ 76649) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76649, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk973 (n : ℕ) (h1 : 38416 ≤ n) (h2 : n ≤ 76829) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76829, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk974 (n : ℕ) (h1 : 38437 ≤ n) (h2 : n ≤ 76871) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76871, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk975 (n : ℕ) (h1 : 38482 ≤ n) (h2 : n ≤ 76961) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨76961, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk976 (n : ℕ) (h1 : 38620 ≤ n) (h2 : n ≤ 77237) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77237, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk977 (n : ℕ) (h1 : 38632 ≤ n) (h2 : n ≤ 77261) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77261, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk978 (n : ℕ) (h1 : 38635 ≤ n) (h2 : n ≤ 77267) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77267, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk979 (n : ℕ) (h1 : 38710 ≤ n) (h2 : n ≤ 77417) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77417, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk980 (n : ℕ) (h1 : 38740 ≤ n) (h2 : n ≤ 77477) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77477, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk981 (n : ℕ) (h1 : 38746 ≤ n) (h2 : n ≤ 77489) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77489, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk982 (n : ℕ) (h1 : 38776 ≤ n) (h2 : n ≤ 77549) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77549, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk983 (n : ℕ) (h1 : 38845 ≤ n) (h2 : n ≤ 77687) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77687, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk984 (n : ℕ) (h1 : 38857 ≤ n) (h2 : n ≤ 77711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨77711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk985 (n : ℕ) (h1 : 39070 ≤ n) (h2 : n ≤ 78137) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78137, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk986 (n : ℕ) (h1 : 39097 ≤ n) (h2 : n ≤ 78191) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78191, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk987 (n : ℕ) (h1 : 39220 ≤ n) (h2 : n ≤ 78437) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78437, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk988 (n : ℕ) (h1 : 39256 ≤ n) (h2 : n ≤ 78509) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78509, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk989 (n : ℕ) (h1 : 39271 ≤ n) (h2 : n ≤ 78539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk990 (n : ℕ) (h1 : 39286 ≤ n) (h2 : n ≤ 78569) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78569, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk991 (n : ℕ) (h1 : 39391 ≤ n) (h2 : n ≤ 78779) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78779, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk992 (n : ℕ) (h1 : 39445 ≤ n) (h2 : n ≤ 78887) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78887, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk993 (n : ℕ) (h1 : 39490 ≤ n) (h2 : n ≤ 78977) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨78977, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk994 (n : ℕ) (h1 : 39577 ≤ n) (h2 : n ≤ 79151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk995 (n : ℕ) (h1 : 39616 ≤ n) (h2 : n ≤ 79229) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79229, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk996 (n : ℕ) (h1 : 39700 ≤ n) (h2 : n ≤ 79397) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79397, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk997 (n : ℕ) (h1 : 39781 ≤ n) (h2 : n ≤ 79559) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79559, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk998 (n : ℕ) (h1 : 39817 ≤ n) (h2 : n ≤ 79631) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79631, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk999 (n : ℕ) (h1 : 39847 ≤ n) (h2 : n ≤ 79691) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79691, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1000 (n : ℕ) (h1 : 39850 ≤ n) (h2 : n ≤ 79697) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79697, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1001 (n : ℕ) (h1 : 39907 ≤ n) (h2 : n ≤ 79811) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79811, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1002 (n : ℕ) (h1 : 39922 ≤ n) (h2 : n ≤ 79841) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79841, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1003 (n : ℕ) (h1 : 39952 ≤ n) (h2 : n ≤ 79901) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79901, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1004 (n : ℕ) (h1 : 40000 ≤ n) (h2 : n ≤ 79997) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨79997, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1005 (n : ℕ) (h1 : 40075 ≤ n) (h2 : n ≤ 80147) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80147, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1006 (n : ℕ) (h1 : 40105 ≤ n) (h2 : n ≤ 80207) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80207, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1007 (n : ℕ) (h1 : 40117 ≤ n) (h2 : n ≤ 80231) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80231, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1008 (n : ℕ) (h1 : 40225 ≤ n) (h2 : n ≤ 80447) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80447, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1009 (n : ℕ) (h1 : 40237 ≤ n) (h2 : n ≤ 80471) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80471, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1010 (n : ℕ) (h1 : 40246 ≤ n) (h2 : n ≤ 80489) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80489, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1011 (n : ℕ) (h1 : 40315 ≤ n) (h2 : n ≤ 80627) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80627, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1012 (n : ℕ) (h1 : 40336 ≤ n) (h2 : n ≤ 80669) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80669, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1013 (n : ℕ) (h1 : 40342 ≤ n) (h2 : n ≤ 80681) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80681, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1014 (n : ℕ) (h1 : 40375 ≤ n) (h2 : n ≤ 80747) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80747, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1015 (n : ℕ) (h1 : 40390 ≤ n) (h2 : n ≤ 80777) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80777, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1016 (n : ℕ) (h1 : 40417 ≤ n) (h2 : n ≤ 80831) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80831, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1017 (n : ℕ) (h1 : 40456 ≤ n) (h2 : n ≤ 80909) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨80909, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1018 (n : ℕ) (h1 : 40510 ≤ n) (h2 : n ≤ 81017) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81017, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1019 (n : ℕ) (h1 : 40522 ≤ n) (h2 : n ≤ 81041) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81041, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1020 (n : ℕ) (h1 : 40525 ≤ n) (h2 : n ≤ 81047) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81047, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1021 (n : ℕ) (h1 : 40600 ≤ n) (h2 : n ≤ 81197) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81197, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1022 (n : ℕ) (h1 : 40642 ≤ n) (h2 : n ≤ 81281) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81281, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1023 (n : ℕ) (h1 : 40687 ≤ n) (h2 : n ≤ 81371) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81371, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1024 (n : ℕ) (h1 : 40777 ≤ n) (h2 : n ≤ 81551) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81551, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1025 (n : ℕ) (h1 : 40825 ≤ n) (h2 : n ≤ 81647) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81647, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1026 (n : ℕ) (h1 : 40852 ≤ n) (h2 : n ≤ 81701) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81701, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1027 (n : ℕ) (h1 : 40951 ≤ n) (h2 : n ≤ 81899) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81899, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1028 (n : ℕ) (h1 : 40966 ≤ n) (h2 : n ≤ 81929) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81929, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1029 (n : ℕ) (h1 : 40987 ≤ n) (h2 : n ≤ 81971) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨81971, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1030 (n : ℕ) (h1 : 41005 ≤ n) (h2 : n ≤ 82007) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82007, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1031 (n : ℕ) (h1 : 41020 ≤ n) (h2 : n ≤ 82037) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82037, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1032 (n : ℕ) (h1 : 41071 ≤ n) (h2 : n ≤ 82139) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82139, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1033 (n : ℕ) (h1 : 41110 ≤ n) (h2 : n ≤ 82217) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82217, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1034 (n : ℕ) (h1 : 41176 ≤ n) (h2 : n ≤ 82349) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82349, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1035 (n : ℕ) (h1 : 41236 ≤ n) (h2 : n ≤ 82469) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82469, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1036 (n : ℕ) (h1 : 41266 ≤ n) (h2 : n ≤ 82529) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82529, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1037 (n : ℕ) (h1 : 41281 ≤ n) (h2 : n ≤ 82559) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82559, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1038 (n : ℕ) (h1 : 41362 ≤ n) (h2 : n ≤ 82721) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82721, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1039 (n : ℕ) (h1 : 41365 ≤ n) (h2 : n ≤ 82727) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82727, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1040 (n : ℕ) (h1 : 41380 ≤ n) (h2 : n ≤ 82757) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82757, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1041 (n : ℕ) (h1 : 41407 ≤ n) (h2 : n ≤ 82811) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82811, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1042 (n : ℕ) (h1 : 41446 ≤ n) (h2 : n ≤ 82889) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨82889, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1043 (n : ℕ) (h1 : 41611 ≤ n) (h2 : n ≤ 83219) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨83219, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1044 (n : ℕ) (h1 : 41617 ≤ n) (h2 : n ≤ 83231) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨83231, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1045 (n : ℕ) (h1 : 41635 ≤ n) (h2 : n ≤ 83267) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨83267, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1046 (n : ℕ) (h1 : 41671 ≤ n) (h2 : n ≤ 83339) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨83339, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1047 (n : ℕ) (h1 : 41701 ≤ n) (h2 : n ≤ 83399) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨83399, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1048 (n : ℕ) (h1 : 41782 ≤ n) (h2 : n ≤ 83561) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨83561, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1049 (n : ℕ) (h1 : 41821 ≤ n) (h2 : n ≤ 83639) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨83639, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1050 (n : ℕ) (h1 : 41860 ≤ n) (h2 : n ≤ 83717) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨83717, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1051 (n : ℕ) (h1 : 42031 ≤ n) (h2 : n ≤ 84059) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84059, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1052 (n : ℕ) (h1 : 42091 ≤ n) (h2 : n ≤ 84179) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84179, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1053 (n : ℕ) (h1 : 42112 ≤ n) (h2 : n ≤ 84221) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84221, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1054 (n : ℕ) (h1 : 42160 ≤ n) (h2 : n ≤ 84317) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84317, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1055 (n : ℕ) (h1 : 42175 ≤ n) (h2 : n ≤ 84347) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84347, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1056 (n : ℕ) (h1 : 42196 ≤ n) (h2 : n ≤ 84389) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84389, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1057 (n : ℕ) (h1 : 42262 ≤ n) (h2 : n ≤ 84521) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84521, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1058 (n : ℕ) (h1 : 42316 ≤ n) (h2 : n ≤ 84629) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84629, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1059 (n : ℕ) (h1 : 42406 ≤ n) (h2 : n ≤ 84809) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84809, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1060 (n : ℕ) (h1 : 42430 ≤ n) (h2 : n ≤ 84857) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84857, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1061 (n : ℕ) (h1 : 42436 ≤ n) (h2 : n ≤ 84869) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84869, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1062 (n : ℕ) (h1 : 42490 ≤ n) (h2 : n ≤ 84977) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨84977, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1063 (n : ℕ) (h1 : 42547 ≤ n) (h2 : n ≤ 85091) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85091, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1064 (n : ℕ) (h1 : 42601 ≤ n) (h2 : n ≤ 85199) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85199, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1065 (n : ℕ) (h1 : 42667 ≤ n) (h2 : n ≤ 85331) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85331, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1066 (n : ℕ) (h1 : 42682 ≤ n) (h2 : n ≤ 85361) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85361, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1067 (n : ℕ) (h1 : 42715 ≤ n) (h2 : n ≤ 85427) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85427, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1068 (n : ℕ) (h1 : 42727 ≤ n) (h2 : n ≤ 85451) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85451, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1069 (n : ℕ) (h1 : 42811 ≤ n) (h2 : n ≤ 85619) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85619, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1070 (n : ℕ) (h1 : 42835 ≤ n) (h2 : n ≤ 85667) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85667, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1071 (n : ℕ) (h1 : 42910 ≤ n) (h2 : n ≤ 85817) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85817, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1072 (n : ℕ) (h1 : 42916 ≤ n) (h2 : n ≤ 85829) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85829, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1073 (n : ℕ) (h1 : 42967 ≤ n) (h2 : n ≤ 85931) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨85931, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1074 (n : ℕ) (h1 : 43015 ≤ n) (h2 : n ≤ 86027) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨86027, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1075 (n : ℕ) (h1 : 43057 ≤ n) (h2 : n ≤ 86111) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨86111, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1076 (n : ℕ) (h1 : 43147 ≤ n) (h2 : n ≤ 86291) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨86291, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1077 (n : ℕ) (h1 : 43177 ≤ n) (h2 : n ≤ 86351) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨86351, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1078 (n : ℕ) (h1 : 43186 ≤ n) (h2 : n ≤ 86369) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨86369, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1079 (n : ℕ) (h1 : 43267 ≤ n) (h2 : n ≤ 86531) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨86531, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1080 (n : ℕ) (h1 : 43315 ≤ n) (h2 : n ≤ 86627) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨86627, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1081 (n : ℕ) (h1 : 43465 ≤ n) (h2 : n ≤ 86927) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨86927, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1082 (n : ℕ) (h1 : 43507 ≤ n) (h2 : n ≤ 87011) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87011, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1083 (n : ℕ) (h1 : 43561 ≤ n) (h2 : n ≤ 87119) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87119, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1084 (n : ℕ) (h1 : 43576 ≤ n) (h2 : n ≤ 87149) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87149, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1085 (n : ℕ) (h1 : 43591 ≤ n) (h2 : n ≤ 87179) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87179, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1086 (n : ℕ) (h1 : 43612 ≤ n) (h2 : n ≤ 87221) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87221, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1087 (n : ℕ) (h1 : 43627 ≤ n) (h2 : n ≤ 87251) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87251, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1088 (n : ℕ) (h1 : 43756 ≤ n) (h2 : n ≤ 87509) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87509, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1089 (n : ℕ) (h1 : 43771 ≤ n) (h2 : n ≤ 87539) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87539, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1090 (n : ℕ) (h1 : 43780 ≤ n) (h2 : n ≤ 87557) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87557, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1091 (n : ℕ) (h1 : 43795 ≤ n) (h2 : n ≤ 87587) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87587, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1092 (n : ℕ) (h1 : 43816 ≤ n) (h2 : n ≤ 87629) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87629, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1093 (n : ℕ) (h1 : 43822 ≤ n) (h2 : n ≤ 87641) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87641, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1094 (n : ℕ) (h1 : 43861 ≤ n) (h2 : n ≤ 87719) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87719, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1095 (n : ℕ) (h1 : 43981 ≤ n) (h2 : n ≤ 87959) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨87959, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1096 (n : ℕ) (h1 : 44002 ≤ n) (h2 : n ≤ 88001) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88001, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1097 (n : ℕ) (h1 : 44131 ≤ n) (h2 : n ≤ 88259) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88259, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1098 (n : ℕ) (h1 : 44170 ≤ n) (h2 : n ≤ 88337) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88337, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1099 (n : ℕ) (h1 : 44236 ≤ n) (h2 : n ≤ 88469) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88469, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1100 (n : ℕ) (h1 : 44296 ≤ n) (h2 : n ≤ 88589) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88589, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1101 (n : ℕ) (h1 : 44305 ≤ n) (h2 : n ≤ 88607) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88607, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1102 (n : ℕ) (h1 : 44332 ≤ n) (h2 : n ≤ 88661) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88661, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1103 (n : ℕ) (h1 : 44401 ≤ n) (h2 : n ≤ 88799) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88799, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1104 (n : ℕ) (h1 : 44407 ≤ n) (h2 : n ≤ 88811) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88811, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1105 (n : ℕ) (h1 : 44410 ≤ n) (h2 : n ≤ 88817) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨88817, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1106 (n : ℕ) (h1 : 44536 ≤ n) (h2 : n ≤ 89069) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨89069, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1107 (n : ℕ) (h1 : 44761 ≤ n) (h2 : n ≤ 89519) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨89519, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1108 (n : ℕ) (h1 : 44782 ≤ n) (h2 : n ≤ 89561) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨89561, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1109 (n : ℕ) (h1 : 44800 ≤ n) (h2 : n ≤ 89597) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨89597, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1110 (n : ℕ) (h1 : 44830 ≤ n) (h2 : n ≤ 89657) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨89657, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1111 (n : ℕ) (h1 : 44836 ≤ n) (h2 : n ≤ 89669) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨89669, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1112 (n : ℕ) (h1 : 44911 ≤ n) (h2 : n ≤ 89819) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨89819, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1113 (n : ℕ) (h1 : 44950 ≤ n) (h2 : n ≤ 89897) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨89897, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1114 (n : ℕ) (h1 : 45010 ≤ n) (h2 : n ≤ 90017) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90017, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1115 (n : ℕ) (h1 : 45037 ≤ n) (h2 : n ≤ 90071) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90071, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1116 (n : ℕ) (h1 : 45100 ≤ n) (h2 : n ≤ 90197) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90197, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1117 (n : ℕ) (h1 : 45187 ≤ n) (h2 : n ≤ 90371) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90371, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1118 (n : ℕ) (h1 : 45202 ≤ n) (h2 : n ≤ 90401) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90401, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1119 (n : ℕ) (h1 : 45220 ≤ n) (h2 : n ≤ 90437) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90437, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1120 (n : ℕ) (h1 : 45265 ≤ n) (h2 : n ≤ 90527) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90527, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1121 (n : ℕ) (h1 : 45310 ≤ n) (h2 : n ≤ 90617) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90617, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1122 (n : ℕ) (h1 : 45340 ≤ n) (h2 : n ≤ 90677) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90677, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1123 (n : ℕ) (h1 : 45412 ≤ n) (h2 : n ≤ 90821) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨90821, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1124 (n : ℕ) (h1 : 45541 ≤ n) (h2 : n ≤ 91079) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91079, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1125 (n : ℕ) (h1 : 45550 ≤ n) (h2 : n ≤ 91097) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91097, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1126 (n : ℕ) (h1 : 45565 ≤ n) (h2 : n ≤ 91127) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91127, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1127 (n : ℕ) (h1 : 45571 ≤ n) (h2 : n ≤ 91139) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91139, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1128 (n : ℕ) (h1 : 45577 ≤ n) (h2 : n ≤ 91151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1129 (n : ℕ) (h1 : 45685 ≤ n) (h2 : n ≤ 91367) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91367, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1130 (n : ℕ) (h1 : 45730 ≤ n) (h2 : n ≤ 91457) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91457, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1131 (n : ℕ) (h1 : 45787 ≤ n) (h2 : n ≤ 91571) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91571, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1132 (n : ℕ) (h1 : 45907 ≤ n) (h2 : n ≤ 91811) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91811, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1133 (n : ℕ) (h1 : 45985 ≤ n) (h2 : n ≤ 91967) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨91967, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1134 (n : ℕ) (h1 : 46090 ≤ n) (h2 : n ≤ 92177) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92177, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1135 (n : ℕ) (h1 : 46111 ≤ n) (h2 : n ≤ 92219) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92219, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1136 (n : ℕ) (h1 : 46192 ≤ n) (h2 : n ≤ 92381) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92381, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1137 (n : ℕ) (h1 : 46201 ≤ n) (h2 : n ≤ 92399) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92399, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1138 (n : ℕ) (h1 : 46231 ≤ n) (h2 : n ≤ 92459) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92459, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1139 (n : ℕ) (h1 : 46285 ≤ n) (h2 : n ≤ 92567) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92567, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1140 (n : ℕ) (h1 : 46321 ≤ n) (h2 : n ≤ 92639) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92639, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1141 (n : ℕ) (h1 : 46336 ≤ n) (h2 : n ≤ 92669) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92669, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1142 (n : ℕ) (h1 : 46342 ≤ n) (h2 : n ≤ 92681) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92681, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1143 (n : ℕ) (h1 : 46396 ≤ n) (h2 : n ≤ 92789) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92789, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1144 (n : ℕ) (h1 : 46432 ≤ n) (h2 : n ≤ 92861) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92861, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1145 (n : ℕ) (h1 : 46480 ≤ n) (h2 : n ≤ 92957) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨92957, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1146 (n : ℕ) (h1 : 46567 ≤ n) (h2 : n ≤ 93131) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93131, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1147 (n : ℕ) (h1 : 46621 ≤ n) (h2 : n ≤ 93239) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93239, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1148 (n : ℕ) (h1 : 46627 ≤ n) (h2 : n ≤ 93251) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93251, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1149 (n : ℕ) (h1 : 46642 ≤ n) (h2 : n ≤ 93281) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93281, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1150 (n : ℕ) (h1 : 46741 ≤ n) (h2 : n ≤ 93479) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93479, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1151 (n : ℕ) (h1 : 46747 ≤ n) (h2 : n ≤ 93491) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93491, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1152 (n : ℕ) (h1 : 46780 ≤ n) (h2 : n ≤ 93557) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93557, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1153 (n : ℕ) (h1 : 46852 ≤ n) (h2 : n ≤ 93701) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93701, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1154 (n : ℕ) (h1 : 46882 ≤ n) (h2 : n ≤ 93761) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93761, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1155 (n : ℕ) (h1 : 46906 ≤ n) (h2 : n ≤ 93809) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93809, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1156 (n : ℕ) (h1 : 46945 ≤ n) (h2 : n ≤ 93887) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93887, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1157 (n : ℕ) (h1 : 46957 ≤ n) (h2 : n ≤ 93911) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨93911, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1158 (n : ℕ) (h1 : 47005 ≤ n) (h2 : n ≤ 94007) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94007, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1159 (n : ℕ) (h1 : 47056 ≤ n) (h2 : n ≤ 94109) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94109, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1160 (n : ℕ) (h1 : 47077 ≤ n) (h2 : n ≤ 94151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94151, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1161 (n : ℕ) (h1 : 47155 ≤ n) (h2 : n ≤ 94307) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94307, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1162 (n : ℕ) (h1 : 47176 ≤ n) (h2 : n ≤ 94349) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94349, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1163 (n : ℕ) (h1 : 47200 ≤ n) (h2 : n ≤ 94397) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94397, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1164 (n : ℕ) (h1 : 47221 ≤ n) (h2 : n ≤ 94439) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94439, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1165 (n : ℕ) (h1 : 47266 ≤ n) (h2 : n ≤ 94529) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94529, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1166 (n : ℕ) (h1 : 47272 ≤ n) (h2 : n ≤ 94541) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94541, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1167 (n : ℕ) (h1 : 47281 ≤ n) (h2 : n ≤ 94559) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94559, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1168 (n : ℕ) (h1 : 47326 ≤ n) (h2 : n ≤ 94649) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94649, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1169 (n : ℕ) (h1 : 47425 ≤ n) (h2 : n ≤ 94847) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94847, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1170 (n : ℕ) (h1 : 47476 ≤ n) (h2 : n ≤ 94949) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨94949, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1171 (n : ℕ) (h1 : 47545 ≤ n) (h2 : n ≤ 95087) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨95087, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1172 (n : ℕ) (h1 : 47596 ≤ n) (h2 : n ≤ 95189) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨95189, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1173 (n : ℕ) (h1 : 47617 ≤ n) (h2 : n ≤ 95231) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨95231, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1174 (n : ℕ) (h1 : 47722 ≤ n) (h2 : n ≤ 95441) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨95441, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1175 (n : ℕ) (h1 : 47896 ≤ n) (h2 : n ≤ 95789) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨95789, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1176 (n : ℕ) (h1 : 47902 ≤ n) (h2 : n ≤ 95801) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨95801, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1177 (n : ℕ) (h1 : 47980 ≤ n) (h2 : n ≤ 95957) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨95957, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1178 (n : ℕ) (h1 : 47995 ≤ n) (h2 : n ≤ 95987) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨95987, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1179 (n : ℕ) (h1 : 48091 ≤ n) (h2 : n ≤ 96179) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨96179, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1180 (n : ℕ) (h1 : 48112 ≤ n) (h2 : n ≤ 96221) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨96221, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1181 (n : ℕ) (h1 : 48166 ≤ n) (h2 : n ≤ 96329) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨96329, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1182 (n : ℕ) (h1 : 48295 ≤ n) (h2 : n ≤ 96587) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨96587, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1183 (n : ℕ) (h1 : 48370 ≤ n) (h2 : n ≤ 96737) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨96737, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1184 (n : ℕ) (h1 : 48400 ≤ n) (h2 : n ≤ 96797) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨96797, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1185 (n : ℕ) (h1 : 48412 ≤ n) (h2 : n ≤ 96821) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨96821, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1186 (n : ℕ) (h1 : 48502 ≤ n) (h2 : n ≤ 97001) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97001, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1187 (n : ℕ) (h1 : 48580 ≤ n) (h2 : n ≤ 97157) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97157, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1188 (n : ℕ) (h1 : 48586 ≤ n) (h2 : n ≤ 97169) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97169, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1189 (n : ℕ) (h1 : 48652 ≤ n) (h2 : n ≤ 97301) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97301, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1190 (n : ℕ) (h1 : 48685 ≤ n) (h2 : n ≤ 97367) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97367, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1191 (n : ℕ) (h1 : 48691 ≤ n) (h2 : n ≤ 97379) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97379, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1192 (n : ℕ) (h1 : 48751 ≤ n) (h2 : n ≤ 97499) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97499, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1193 (n : ℕ) (h1 : 48775 ≤ n) (h2 : n ≤ 97547) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97547, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1194 (n : ℕ) (h1 : 48790 ≤ n) (h2 : n ≤ 97577) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97577, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1195 (n : ℕ) (h1 : 48805 ≤ n) (h2 : n ≤ 97607) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97607, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1196 (n : ℕ) (h1 : 48826 ≤ n) (h2 : n ≤ 97649) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97649, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1197 (n : ℕ) (h1 : 48895 ≤ n) (h2 : n ≤ 97787) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97787, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1198 (n : ℕ) (h1 : 48922 ≤ n) (h2 : n ≤ 97841) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97841, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1199 (n : ℕ) (h1 : 48925 ≤ n) (h2 : n ≤ 97847) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97847, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1200 (n : ℕ) (h1 : 48931 ≤ n) (h2 : n ≤ 97859) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨97859, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1201 (n : ℕ) (h1 : 49006 ≤ n) (h2 : n ≤ 98009) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98009, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1202 (n : ℕ) (h1 : 49150 ≤ n) (h2 : n ≤ 98297) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98297, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1203 (n : ℕ) (h1 : 49162 ≤ n) (h2 : n ≤ 98321) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98321, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1204 (n : ℕ) (h1 : 49195 ≤ n) (h2 : n ≤ 98387) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98387, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1205 (n : ℕ) (h1 : 49282 ≤ n) (h2 : n ≤ 98561) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98561, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1206 (n : ℕ) (h1 : 49321 ≤ n) (h2 : n ≤ 98639) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98639, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1207 (n : ℕ) (h1 : 49357 ≤ n) (h2 : n ≤ 98711) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98711, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1208 (n : ℕ) (h1 : 49366 ≤ n) (h2 : n ≤ 98729) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98729, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1209 (n : ℕ) (h1 : 49405 ≤ n) (h2 : n ≤ 98807) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98807, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1210 (n : ℕ) (h1 : 49435 ≤ n) (h2 : n ≤ 98867) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98867, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1211 (n : ℕ) (h1 : 49450 ≤ n) (h2 : n ≤ 98897) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98897, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1212 (n : ℕ) (h1 : 49456 ≤ n) (h2 : n ≤ 98909) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98909, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1213 (n : ℕ) (h1 : 49465 ≤ n) (h2 : n ≤ 98927) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨98927, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1214 (n : ℕ) (h1 : 49567 ≤ n) (h2 : n ≤ 99131) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨99131, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1215 (n : ℕ) (h1 : 49570 ≤ n) (h2 : n ≤ 99137) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨99137, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1216 (n : ℕ) (h1 : 49630 ≤ n) (h2 : n ≤ 99257) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨99257, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1217 (n : ℕ) (h1 : 49675 ≤ n) (h2 : n ≤ 99347) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨99347, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1218 (n : ℕ) (h1 : 49765 ≤ n) (h2 : n ≤ 99527) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨99527, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1219 (n : ℕ) (h1 : 49855 ≤ n) (h2 : n ≤ 99707) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨99707, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1220 (n : ℕ) (h1 : 49861 ≤ n) (h2 : n ≤ 99719) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨99719, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1221 (n : ℕ) (h1 : 49996 ≤ n) (h2 : n ≤ 99989) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨99989, by omega, by omega, by norm_num, by norm_num⟩

private lemma blk1222 (n : ℕ) (h1 : 50077 ≤ n) (h2 : n ≤ 100151) :
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime :=
  ⟨100151, by omega, by omega, by norm_num, by norm_num⟩

private lemma seg0 : ∀ n : ℕ, 7 ≤ n → n ≤ 1229 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h0 : n ≤ 11
  · exact blk0 n (by omega) h0
  by_cases h1 : n ≤ 17
  · exact blk1 n (by omega) h1
  by_cases h2 : n ≤ 29
  · exact blk2 n (by omega) h2
  by_cases h3 : n ≤ 41
  · exact blk3 n (by omega) h3
  by_cases h4 : n ≤ 59
  · exact blk4 n (by omega) h4
  by_cases h5 : n ≤ 71
  · exact blk5 n (by omega) h5
  by_cases h6 : n ≤ 101
  · exact blk6 n (by omega) h6
  by_cases h7 : n ≤ 107
  · exact blk7 n (by omega) h7
  by_cases h8 : n ≤ 137
  · exact blk8 n (by omega) h8
  by_cases h9 : n ≤ 149
  · exact blk9 n (by omega) h9
  by_cases h10 : n ≤ 179
  · exact blk10 n (by omega) h10
  by_cases h11 : n ≤ 191
  · exact blk11 n (by omega) h11
  by_cases h12 : n ≤ 197
  · exact blk12 n (by omega) h12
  by_cases h13 : n ≤ 227
  · exact blk13 n (by omega) h13
  by_cases h14 : n ≤ 239
  · exact blk14 n (by omega) h14
  by_cases h15 : n ≤ 269
  · exact blk15 n (by omega) h15
  by_cases h16 : n ≤ 281
  · exact blk16 n (by omega) h16
  by_cases h17 : n ≤ 311
  · exact blk17 n (by omega) h17
  by_cases h18 : n ≤ 347
  · exact blk18 n (by omega) h18
  by_cases h19 : n ≤ 419
  · exact blk19 n (by omega) h19
  by_cases h20 : n ≤ 431
  · exact blk20 n (by omega) h20
  by_cases h21 : n ≤ 461
  · exact blk21 n (by omega) h21
  by_cases h22 : n ≤ 521
  · exact blk22 n (by omega) h22
  by_cases h23 : n ≤ 569
  · exact blk23 n (by omega) h23
  by_cases h24 : n ≤ 599
  · exact blk24 n (by omega) h24
  by_cases h25 : n ≤ 617
  · exact blk25 n (by omega) h25
  by_cases h26 : n ≤ 641
  · exact blk26 n (by omega) h26
  by_cases h27 : n ≤ 659
  · exact blk27 n (by omega) h27
  by_cases h28 : n ≤ 809
  · exact blk28 n (by omega) h28
  by_cases h29 : n ≤ 821
  · exact blk29 n (by omega) h29
  by_cases h30 : n ≤ 827
  · exact blk30 n (by omega) h30
  by_cases h31 : n ≤ 857
  · exact blk31 n (by omega) h31
  by_cases h32 : n ≤ 881
  · exact blk32 n (by omega) h32
  by_cases h33 : n ≤ 1019
  · exact blk33 n (by omega) h33
  by_cases h34 : n ≤ 1031
  · exact blk34 n (by omega) h34
  by_cases h35 : n ≤ 1049
  · exact blk35 n (by omega) h35
  by_cases h36 : n ≤ 1061
  · exact blk36 n (by omega) h36
  by_cases h37 : n ≤ 1091
  · exact blk37 n (by omega) h37
  by_cases h38 : n ≤ 1151
  · exact blk38 n (by omega) h38
  exact blk39 n (by omega) (by omega)

private lemma seg1 : ∀ n : ℕ, 640 ≤ n → n ≤ 2999 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h40 : n ≤ 1277
  · exact blk40 n (by omega) h40
  by_cases h41 : n ≤ 1289
  · exact blk41 n (by omega) h41
  by_cases h42 : n ≤ 1301
  · exact blk42 n (by omega) h42
  by_cases h43 : n ≤ 1319
  · exact blk43 n (by omega) h43
  by_cases h44 : n ≤ 1427
  · exact blk44 n (by omega) h44
  by_cases h45 : n ≤ 1451
  · exact blk45 n (by omega) h45
  by_cases h46 : n ≤ 1481
  · exact blk46 n (by omega) h46
  by_cases h47 : n ≤ 1487
  · exact blk47 n (by omega) h47
  by_cases h48 : n ≤ 1607
  · exact blk48 n (by omega) h48
  by_cases h49 : n ≤ 1619
  · exact blk49 n (by omega) h49
  by_cases h50 : n ≤ 1667
  · exact blk50 n (by omega) h50
  by_cases h51 : n ≤ 1697
  · exact blk51 n (by omega) h51
  by_cases h52 : n ≤ 1721
  · exact blk52 n (by omega) h52
  by_cases h53 : n ≤ 1787
  · exact blk53 n (by omega) h53
  by_cases h54 : n ≤ 1871
  · exact blk54 n (by omega) h54
  by_cases h55 : n ≤ 1877
  · exact blk55 n (by omega) h55
  by_cases h56 : n ≤ 1931
  · exact blk56 n (by omega) h56
  by_cases h57 : n ≤ 1949
  · exact blk57 n (by omega) h57
  by_cases h58 : n ≤ 1997
  · exact blk58 n (by omega) h58
  by_cases h59 : n ≤ 2027
  · exact blk59 n (by omega) h59
  by_cases h60 : n ≤ 2081
  · exact blk60 n (by omega) h60
  by_cases h61 : n ≤ 2087
  · exact blk61 n (by omega) h61
  by_cases h62 : n ≤ 2111
  · exact blk62 n (by omega) h62
  by_cases h63 : n ≤ 2129
  · exact blk63 n (by omega) h63
  by_cases h64 : n ≤ 2141
  · exact blk64 n (by omega) h64
  by_cases h65 : n ≤ 2237
  · exact blk65 n (by omega) h65
  by_cases h66 : n ≤ 2267
  · exact blk66 n (by omega) h66
  by_cases h67 : n ≤ 2309
  · exact blk67 n (by omega) h67
  by_cases h68 : n ≤ 2339
  · exact blk68 n (by omega) h68
  by_cases h69 : n ≤ 2381
  · exact blk69 n (by omega) h69
  by_cases h70 : n ≤ 2549
  · exact blk70 n (by omega) h70
  by_cases h71 : n ≤ 2591
  · exact blk71 n (by omega) h71
  by_cases h72 : n ≤ 2657
  · exact blk72 n (by omega) h72
  by_cases h73 : n ≤ 2687
  · exact blk73 n (by omega) h73
  by_cases h74 : n ≤ 2711
  · exact blk74 n (by omega) h74
  by_cases h75 : n ≤ 2729
  · exact blk75 n (by omega) h75
  by_cases h76 : n ≤ 2789
  · exact blk76 n (by omega) h76
  by_cases h77 : n ≤ 2801
  · exact blk77 n (by omega) h77
  by_cases h78 : n ≤ 2969
  · exact blk78 n (by omega) h78
  exact blk79 n (by omega) (by omega)

private lemma seg2 : ∀ n : ℕ, 1561 ≤ n → n ≤ 4721 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h80 : n ≤ 3119
  · exact blk80 n (by omega) h80
  by_cases h81 : n ≤ 3167
  · exact blk81 n (by omega) h81
  by_cases h82 : n ≤ 3251
  · exact blk82 n (by omega) h82
  by_cases h83 : n ≤ 3257
  · exact blk83 n (by omega) h83
  by_cases h84 : n ≤ 3299
  · exact blk84 n (by omega) h84
  by_cases h85 : n ≤ 3329
  · exact blk85 n (by omega) h85
  by_cases h86 : n ≤ 3359
  · exact blk86 n (by omega) h86
  by_cases h87 : n ≤ 3371
  · exact blk87 n (by omega) h87
  by_cases h88 : n ≤ 3389
  · exact blk88 n (by omega) h88
  by_cases h89 : n ≤ 3461
  · exact blk89 n (by omega) h89
  by_cases h90 : n ≤ 3467
  · exact blk90 n (by omega) h90
  by_cases h91 : n ≤ 3527
  · exact blk91 n (by omega) h91
  by_cases h92 : n ≤ 3539
  · exact blk92 n (by omega) h92
  by_cases h93 : n ≤ 3557
  · exact blk93 n (by omega) h93
  by_cases h94 : n ≤ 3581
  · exact blk94 n (by omega) h94
  by_cases h95 : n ≤ 3671
  · exact blk95 n (by omega) h95
  by_cases h96 : n ≤ 3767
  · exact blk96 n (by omega) h96
  by_cases h97 : n ≤ 3821
  · exact blk97 n (by omega) h97
  by_cases h98 : n ≤ 3851
  · exact blk98 n (by omega) h98
  by_cases h99 : n ≤ 3917
  · exact blk99 n (by omega) h99
  by_cases h100 : n ≤ 3929
  · exact blk100 n (by omega) h100
  by_cases h101 : n ≤ 4001
  · exact blk101 n (by omega) h101
  by_cases h102 : n ≤ 4019
  · exact blk102 n (by omega) h102
  by_cases h103 : n ≤ 4049
  · exact blk103 n (by omega) h103
  by_cases h104 : n ≤ 4091
  · exact blk104 n (by omega) h104
  by_cases h105 : n ≤ 4127
  · exact blk105 n (by omega) h105
  by_cases h106 : n ≤ 4157
  · exact blk106 n (by omega) h106
  by_cases h107 : n ≤ 4217
  · exact blk107 n (by omega) h107
  by_cases h108 : n ≤ 4229
  · exact blk108 n (by omega) h108
  by_cases h109 : n ≤ 4241
  · exact blk109 n (by omega) h109
  by_cases h110 : n ≤ 4259
  · exact blk110 n (by omega) h110
  by_cases h111 : n ≤ 4271
  · exact blk111 n (by omega) h111
  by_cases h112 : n ≤ 4337
  · exact blk112 n (by omega) h112
  by_cases h113 : n ≤ 4421
  · exact blk113 n (by omega) h113
  by_cases h114 : n ≤ 4481
  · exact blk114 n (by omega) h114
  by_cases h115 : n ≤ 4517
  · exact blk115 n (by omega) h115
  by_cases h116 : n ≤ 4547
  · exact blk116 n (by omega) h116
  by_cases h117 : n ≤ 4637
  · exact blk117 n (by omega) h117
  by_cases h118 : n ≤ 4649
  · exact blk118 n (by omega) h118
  exact blk119 n (by omega) (by omega)

private lemma seg3 : ∀ n : ℕ, 2395 ≤ n → n ≤ 6959 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h120 : n ≤ 4787
  · exact blk120 n (by omega) h120
  by_cases h121 : n ≤ 4799
  · exact blk121 n (by omega) h121
  by_cases h122 : n ≤ 4931
  · exact blk122 n (by omega) h122
  by_cases h123 : n ≤ 4967
  · exact blk123 n (by omega) h123
  by_cases h124 : n ≤ 5009
  · exact blk124 n (by omega) h124
  by_cases h125 : n ≤ 5021
  · exact blk125 n (by omega) h125
  by_cases h126 : n ≤ 5099
  · exact blk126 n (by omega) h126
  by_cases h127 : n ≤ 5231
  · exact blk127 n (by omega) h127
  by_cases h128 : n ≤ 5279
  · exact blk128 n (by omega) h128
  by_cases h129 : n ≤ 5417
  · exact blk129 n (by omega) h129
  by_cases h130 : n ≤ 5441
  · exact blk130 n (by omega) h130
  by_cases h131 : n ≤ 5477
  · exact blk131 n (by omega) h131
  by_cases h132 : n ≤ 5501
  · exact blk132 n (by omega) h132
  by_cases h133 : n ≤ 5519
  · exact blk133 n (by omega) h133
  by_cases h134 : n ≤ 5639
  · exact blk134 n (by omega) h134
  by_cases h135 : n ≤ 5651
  · exact blk135 n (by omega) h135
  by_cases h136 : n ≤ 5657
  · exact blk136 n (by omega) h136
  by_cases h137 : n ≤ 5741
  · exact blk137 n (by omega) h137
  by_cases h138 : n ≤ 5849
  · exact blk138 n (by omega) h138
  by_cases h139 : n ≤ 5867
  · exact blk139 n (by omega) h139
  by_cases h140 : n ≤ 5879
  · exact blk140 n (by omega) h140
  by_cases h141 : n ≤ 6089
  · exact blk141 n (by omega) h141
  by_cases h142 : n ≤ 6131
  · exact blk142 n (by omega) h142
  by_cases h143 : n ≤ 6197
  · exact blk143 n (by omega) h143
  by_cases h144 : n ≤ 6269
  · exact blk144 n (by omega) h144
  by_cases h145 : n ≤ 6299
  · exact blk145 n (by omega) h145
  by_cases h146 : n ≤ 6359
  · exact blk146 n (by omega) h146
  by_cases h147 : n ≤ 6449
  · exact blk147 n (by omega) h147
  by_cases h148 : n ≤ 6551
  · exact blk148 n (by omega) h148
  by_cases h149 : n ≤ 6569
  · exact blk149 n (by omega) h149
  by_cases h150 : n ≤ 6659
  · exact blk150 n (by omega) h150
  by_cases h151 : n ≤ 6689
  · exact blk151 n (by omega) h151
  by_cases h152 : n ≤ 6701
  · exact blk152 n (by omega) h152
  by_cases h153 : n ≤ 6761
  · exact blk153 n (by omega) h153
  by_cases h154 : n ≤ 6779
  · exact blk154 n (by omega) h154
  by_cases h155 : n ≤ 6791
  · exact blk155 n (by omega) h155
  by_cases h156 : n ≤ 6827
  · exact blk156 n (by omega) h156
  by_cases h157 : n ≤ 6869
  · exact blk157 n (by omega) h157
  by_cases h158 : n ≤ 6947
  · exact blk158 n (by omega) h158
  exact blk159 n (by omega) (by omega)

private lemma seg4 : ∀ n : ℕ, 3565 ≤ n → n ≤ 9719 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h160 : n ≤ 7127
  · exact blk160 n (by omega) h160
  by_cases h161 : n ≤ 7211
  · exact blk161 n (by omega) h161
  by_cases h162 : n ≤ 7307
  · exact blk162 n (by omega) h162
  by_cases h163 : n ≤ 7331
  · exact blk163 n (by omega) h163
  by_cases h164 : n ≤ 7349
  · exact blk164 n (by omega) h164
  by_cases h165 : n ≤ 7457
  · exact blk165 n (by omega) h165
  by_cases h166 : n ≤ 7487
  · exact blk166 n (by omega) h166
  by_cases h167 : n ≤ 7547
  · exact blk167 n (by omega) h167
  by_cases h168 : n ≤ 7559
  · exact blk168 n (by omega) h168
  by_cases h169 : n ≤ 7589
  · exact blk169 n (by omega) h169
  by_cases h170 : n ≤ 7757
  · exact blk170 n (by omega) h170
  by_cases h171 : n ≤ 7877
  · exact blk171 n (by omega) h171
  by_cases h172 : n ≤ 7949
  · exact blk172 n (by omega) h172
  by_cases h173 : n ≤ 8009
  · exact blk173 n (by omega) h173
  by_cases h174 : n ≤ 8087
  · exact blk174 n (by omega) h174
  by_cases h175 : n ≤ 8219
  · exact blk175 n (by omega) h175
  by_cases h176 : n ≤ 8231
  · exact blk176 n (by omega) h176
  by_cases h177 : n ≤ 8291
  · exact blk177 n (by omega) h177
  by_cases h178 : n ≤ 8387
  · exact blk178 n (by omega) h178
  by_cases h179 : n ≤ 8429
  · exact blk179 n (by omega) h179
  by_cases h180 : n ≤ 8537
  · exact blk180 n (by omega) h180
  by_cases h181 : n ≤ 8597
  · exact blk181 n (by omega) h181
  by_cases h182 : n ≤ 8627
  · exact blk182 n (by omega) h182
  by_cases h183 : n ≤ 8819
  · exact blk183 n (by omega) h183
  by_cases h184 : n ≤ 8837
  · exact blk184 n (by omega) h184
  by_cases h185 : n ≤ 8861
  · exact blk185 n (by omega) h185
  by_cases h186 : n ≤ 8969
  · exact blk186 n (by omega) h186
  by_cases h187 : n ≤ 8999
  · exact blk187 n (by omega) h187
  by_cases h188 : n ≤ 9011
  · exact blk188 n (by omega) h188
  by_cases h189 : n ≤ 9041
  · exact blk189 n (by omega) h189
  by_cases h190 : n ≤ 9239
  · exact blk190 n (by omega) h190
  by_cases h191 : n ≤ 9281
  · exact blk191 n (by omega) h191
  by_cases h192 : n ≤ 9341
  · exact blk192 n (by omega) h192
  by_cases h193 : n ≤ 9419
  · exact blk193 n (by omega) h193
  by_cases h194 : n ≤ 9431
  · exact blk194 n (by omega) h194
  by_cases h195 : n ≤ 9437
  · exact blk195 n (by omega) h195
  by_cases h196 : n ≤ 9461
  · exact blk196 n (by omega) h196
  by_cases h197 : n ≤ 9629
  · exact blk197 n (by omega) h197
  by_cases h198 : n ≤ 9677
  · exact blk198 n (by omega) h198
  exact blk199 n (by omega) (by omega)

private lemma seg5 : ∀ n : ℕ, 4885 ≤ n → n ≤ 12377 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h200 : n ≤ 9767
  · exact blk200 n (by omega) h200
  by_cases h201 : n ≤ 9857
  · exact blk201 n (by omega) h201
  by_cases h202 : n ≤ 9929
  · exact blk202 n (by omega) h202
  by_cases h203 : n ≤ 10007
  · exact blk203 n (by omega) h203
  by_cases h204 : n ≤ 10037
  · exact blk204 n (by omega) h204
  by_cases h205 : n ≤ 10067
  · exact blk205 n (by omega) h205
  by_cases h206 : n ≤ 10091
  · exact blk206 n (by omega) h206
  by_cases h207 : n ≤ 10139
  · exact blk207 n (by omega) h207
  by_cases h208 : n ≤ 10271
  · exact blk208 n (by omega) h208
  by_cases h209 : n ≤ 10301
  · exact blk209 n (by omega) h209
  by_cases h210 : n ≤ 10331
  · exact blk210 n (by omega) h210
  by_cases h211 : n ≤ 10427
  · exact blk211 n (by omega) h211
  by_cases h212 : n ≤ 10457
  · exact blk212 n (by omega) h212
  by_cases h213 : n ≤ 10499
  · exact blk213 n (by omega) h213
  by_cases h214 : n ≤ 10529
  · exact blk214 n (by omega) h214
  by_cases h215 : n ≤ 10709
  · exact blk215 n (by omega) h215
  by_cases h216 : n ≤ 10859
  · exact blk216 n (by omega) h216
  by_cases h217 : n ≤ 10889
  · exact blk217 n (by omega) h217
  by_cases h218 : n ≤ 10937
  · exact blk218 n (by omega) h218
  by_cases h219 : n ≤ 11057
  · exact blk219 n (by omega) h219
  by_cases h220 : n ≤ 11069
  · exact blk220 n (by omega) h220
  by_cases h221 : n ≤ 11117
  · exact blk221 n (by omega) h221
  by_cases h222 : n ≤ 11159
  · exact blk222 n (by omega) h222
  by_cases h223 : n ≤ 11171
  · exact blk223 n (by omega) h223
  by_cases h224 : n ≤ 11351
  · exact blk224 n (by omega) h224
  by_cases h225 : n ≤ 11489
  · exact blk225 n (by omega) h225
  by_cases h226 : n ≤ 11549
  · exact blk226 n (by omega) h226
  by_cases h227 : n ≤ 11699
  · exact blk227 n (by omega) h227
  by_cases h228 : n ≤ 11717
  · exact blk228 n (by omega) h228
  by_cases h229 : n ≤ 11777
  · exact blk229 n (by omega) h229
  by_cases h230 : n ≤ 11831
  · exact blk230 n (by omega) h230
  by_cases h231 : n ≤ 11939
  · exact blk231 n (by omega) h231
  by_cases h232 : n ≤ 11969
  · exact blk232 n (by omega) h232
  by_cases h233 : n ≤ 12041
  · exact blk233 n (by omega) h233
  by_cases h234 : n ≤ 12071
  · exact blk234 n (by omega) h234
  by_cases h235 : n ≤ 12107
  · exact blk235 n (by omega) h235
  by_cases h236 : n ≤ 12161
  · exact blk236 n (by omega) h236
  by_cases h237 : n ≤ 12239
  · exact blk237 n (by omega) h237
  by_cases h238 : n ≤ 12251
  · exact blk238 n (by omega) h238
  exact blk239 n (by omega) (by omega)

private lemma seg6 : ∀ n : ℕ, 6271 ≤ n → n ≤ 15737 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h240 : n ≤ 12539
  · exact blk240 n (by omega) h240
  by_cases h241 : n ≤ 12611
  · exact blk241 n (by omega) h241
  by_cases h242 : n ≤ 12821
  · exact blk242 n (by omega) h242
  by_cases h243 : n ≤ 12917
  · exact blk243 n (by omega) h243
  by_cases h244 : n ≤ 13001
  · exact blk244 n (by omega) h244
  by_cases h245 : n ≤ 13007
  · exact blk245 n (by omega) h245
  by_cases h246 : n ≤ 13217
  · exact blk246 n (by omega) h246
  by_cases h247 : n ≤ 13337
  · exact blk247 n (by omega) h247
  by_cases h248 : n ≤ 13397
  · exact blk248 n (by omega) h248
  by_cases h249 : n ≤ 13679
  · exact blk249 n (by omega) h249
  by_cases h250 : n ≤ 13691
  · exact blk250 n (by omega) h250
  by_cases h251 : n ≤ 13709
  · exact blk251 n (by omega) h251
  by_cases h252 : n ≤ 13721
  · exact blk252 n (by omega) h252
  by_cases h253 : n ≤ 13757
  · exact blk253 n (by omega) h253
  by_cases h254 : n ≤ 13829
  · exact blk254 n (by omega) h254
  by_cases h255 : n ≤ 13877
  · exact blk255 n (by omega) h255
  by_cases h256 : n ≤ 13901
  · exact blk256 n (by omega) h256
  by_cases h257 : n ≤ 13931
  · exact blk257 n (by omega) h257
  by_cases h258 : n ≤ 13997
  · exact blk258 n (by omega) h258
  by_cases h259 : n ≤ 14009
  · exact blk259 n (by omega) h259
  by_cases h260 : n ≤ 14081
  · exact blk260 n (by omega) h260
  by_cases h261 : n ≤ 14249
  · exact blk261 n (by omega) h261
  by_cases h262 : n ≤ 14321
  · exact blk262 n (by omega) h262
  by_cases h263 : n ≤ 14387
  · exact blk263 n (by omega) h263
  by_cases h264 : n ≤ 14447
  · exact blk264 n (by omega) h264
  by_cases h265 : n ≤ 14549
  · exact blk265 n (by omega) h265
  by_cases h266 : n ≤ 14561
  · exact blk266 n (by omega) h266
  by_cases h267 : n ≤ 14591
  · exact blk267 n (by omega) h267
  by_cases h268 : n ≤ 14627
  · exact blk268 n (by omega) h268
  by_cases h269 : n ≤ 14867
  · exact blk269 n (by omega) h269
  by_cases h270 : n ≤ 15137
  · exact blk270 n (by omega) h270
  by_cases h271 : n ≤ 15269
  · exact blk271 n (by omega) h271
  by_cases h272 : n ≤ 15287
  · exact blk272 n (by omega) h272
  by_cases h273 : n ≤ 15329
  · exact blk273 n (by omega) h273
  by_cases h274 : n ≤ 15359
  · exact blk274 n (by omega) h274
  by_cases h275 : n ≤ 15581
  · exact blk275 n (by omega) h275
  by_cases h276 : n ≤ 15641
  · exact blk276 n (by omega) h276
  by_cases h277 : n ≤ 15647
  · exact blk277 n (by omega) h277
  by_cases h278 : n ≤ 15731
  · exact blk278 n (by omega) h278
  exact blk279 n (by omega) (by omega)

private lemma seg7 : ∀ n : ℕ, 7945 ≤ n → n ≤ 18287 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h280 : n ≤ 15887
  · exact blk280 n (by omega) h280
  by_cases h281 : n ≤ 15971
  · exact blk281 n (by omega) h281
  by_cases h282 : n ≤ 16061
  · exact blk282 n (by omega) h282
  by_cases h283 : n ≤ 16067
  · exact blk283 n (by omega) h283
  by_cases h284 : n ≤ 16139
  · exact blk284 n (by omega) h284
  by_cases h285 : n ≤ 16187
  · exact blk285 n (by omega) h285
  by_cases h286 : n ≤ 16229
  · exact blk286 n (by omega) h286
  by_cases h287 : n ≤ 16361
  · exact blk287 n (by omega) h287
  by_cases h288 : n ≤ 16451
  · exact blk288 n (by omega) h288
  by_cases h289 : n ≤ 16631
  · exact blk289 n (by omega) h289
  by_cases h290 : n ≤ 16649
  · exact blk290 n (by omega) h290
  by_cases h291 : n ≤ 16691
  · exact blk291 n (by omega) h291
  by_cases h292 : n ≤ 16829
  · exact blk292 n (by omega) h292
  by_cases h293 : n ≤ 16901
  · exact blk293 n (by omega) h293
  by_cases h294 : n ≤ 16979
  · exact blk294 n (by omega) h294
  by_cases h295 : n ≤ 17027
  · exact blk295 n (by omega) h295
  by_cases h296 : n ≤ 17189
  · exact blk296 n (by omega) h296
  by_cases h297 : n ≤ 17207
  · exact blk297 n (by omega) h297
  by_cases h298 : n ≤ 17291
  · exact blk298 n (by omega) h298
  by_cases h299 : n ≤ 17387
  · exact blk299 n (by omega) h299
  by_cases h300 : n ≤ 17417
  · exact blk300 n (by omega) h300
  by_cases h301 : n ≤ 17489
  · exact blk301 n (by omega) h301
  by_cases h302 : n ≤ 17579
  · exact blk302 n (by omega) h302
  by_cases h303 : n ≤ 17597
  · exact blk303 n (by omega) h303
  by_cases h304 : n ≤ 17657
  · exact blk304 n (by omega) h304
  by_cases h305 : n ≤ 17681
  · exact blk305 n (by omega) h305
  by_cases h306 : n ≤ 17747
  · exact blk306 n (by omega) h306
  by_cases h307 : n ≤ 17789
  · exact blk307 n (by omega) h307
  by_cases h308 : n ≤ 17837
  · exact blk308 n (by omega) h308
  by_cases h309 : n ≤ 17909
  · exact blk309 n (by omega) h309
  by_cases h310 : n ≤ 17921
  · exact blk310 n (by omega) h310
  by_cases h311 : n ≤ 17957
  · exact blk311 n (by omega) h311
  by_cases h312 : n ≤ 17987
  · exact blk312 n (by omega) h312
  by_cases h313 : n ≤ 18041
  · exact blk313 n (by omega) h313
  by_cases h314 : n ≤ 18047
  · exact blk314 n (by omega) h314
  by_cases h315 : n ≤ 18059
  · exact blk315 n (by omega) h315
  by_cases h316 : n ≤ 18119
  · exact blk316 n (by omega) h316
  by_cases h317 : n ≤ 18131
  · exact blk317 n (by omega) h317
  by_cases h318 : n ≤ 18251
  · exact blk318 n (by omega) h318
  exact blk319 n (by omega) (by omega)

private lemma seg8 : ∀ n : ℕ, 9157 ≤ n → n ≤ 21317 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h320 : n ≤ 18311
  · exact blk320 n (by omega) h320
  by_cases h321 : n ≤ 18521
  · exact blk321 n (by omega) h321
  by_cases h322 : n ≤ 18539
  · exact blk322 n (by omega) h322
  by_cases h323 : n ≤ 18911
  · exact blk323 n (by omega) h323
  by_cases h324 : n ≤ 18917
  · exact blk324 n (by omega) h324
  by_cases h325 : n ≤ 19079
  · exact blk325 n (by omega) h325
  by_cases h326 : n ≤ 19139
  · exact blk326 n (by omega) h326
  by_cases h327 : n ≤ 19181
  · exact blk327 n (by omega) h327
  by_cases h328 : n ≤ 19211
  · exact blk328 n (by omega) h328
  by_cases h329 : n ≤ 19379
  · exact blk329 n (by omega) h329
  by_cases h330 : n ≤ 19421
  · exact blk330 n (by omega) h330
  by_cases h331 : n ≤ 19427
  · exact blk331 n (by omega) h331
  by_cases h332 : n ≤ 19469
  · exact blk332 n (by omega) h332
  by_cases h333 : n ≤ 19541
  · exact blk333 n (by omega) h333
  by_cases h334 : n ≤ 19697
  · exact blk334 n (by omega) h334
  by_cases h335 : n ≤ 19751
  · exact blk335 n (by omega) h335
  by_cases h336 : n ≤ 19841
  · exact blk336 n (by omega) h336
  by_cases h337 : n ≤ 19889
  · exact blk337 n (by omega) h337
  by_cases h338 : n ≤ 19961
  · exact blk338 n (by omega) h338
  by_cases h339 : n ≤ 19991
  · exact blk339 n (by omega) h339
  by_cases h340 : n ≤ 20021
  · exact blk340 n (by omega) h340
  by_cases h341 : n ≤ 20147
  · exact blk341 n (by omega) h341
  by_cases h342 : n ≤ 20231
  · exact blk342 n (by omega) h342
  by_cases h343 : n ≤ 20357
  · exact blk343 n (by omega) h343
  by_cases h344 : n ≤ 20441
  · exact blk344 n (by omega) h344
  by_cases h345 : n ≤ 20477
  · exact blk345 n (by omega) h345
  by_cases h346 : n ≤ 20507
  · exact blk346 n (by omega) h346
  by_cases h347 : n ≤ 20549
  · exact blk347 n (by omega) h347
  by_cases h348 : n ≤ 20639
  · exact blk348 n (by omega) h348
  by_cases h349 : n ≤ 20717
  · exact blk349 n (by omega) h349
  by_cases h350 : n ≤ 20747
  · exact blk350 n (by omega) h350
  by_cases h351 : n ≤ 20771
  · exact blk351 n (by omega) h351
  by_cases h352 : n ≤ 20807
  · exact blk352 n (by omega) h352
  by_cases h353 : n ≤ 20897
  · exact blk353 n (by omega) h353
  by_cases h354 : n ≤ 20981
  · exact blk354 n (by omega) h354
  by_cases h355 : n ≤ 21011
  · exact blk355 n (by omega) h355
  by_cases h356 : n ≤ 21017
  · exact blk356 n (by omega) h356
  by_cases h357 : n ≤ 21059
  · exact blk357 n (by omega) h357
  by_cases h358 : n ≤ 21191
  · exact blk358 n (by omega) h358
  exact blk359 n (by omega) (by omega)

private lemma seg9 : ∀ n : ℕ, 10690 ≤ n → n ≤ 23909 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h360 : n ≤ 21377
  · exact blk360 n (by omega) h360
  by_cases h361 : n ≤ 21491
  · exact blk361 n (by omega) h361
  by_cases h362 : n ≤ 21521
  · exact blk362 n (by omega) h362
  by_cases h363 : n ≤ 21557
  · exact blk363 n (by omega) h363
  by_cases h364 : n ≤ 21587
  · exact blk364 n (by omega) h364
  by_cases h365 : n ≤ 21599
  · exact blk365 n (by omega) h365
  by_cases h366 : n ≤ 21611
  · exact blk366 n (by omega) h366
  by_cases h367 : n ≤ 21647
  · exact blk367 n (by omega) h367
  by_cases h368 : n ≤ 21737
  · exact blk368 n (by omega) h368
  by_cases h369 : n ≤ 21839
  · exact blk369 n (by omega) h369
  by_cases h370 : n ≤ 22037
  · exact blk370 n (by omega) h370
  by_cases h371 : n ≤ 22091
  · exact blk371 n (by omega) h371
  by_cases h372 : n ≤ 22109
  · exact blk372 n (by omega) h372
  by_cases h373 : n ≤ 22157
  · exact blk373 n (by omega) h373
  by_cases h374 : n ≤ 22271
  · exact blk374 n (by omega) h374
  by_cases h375 : n ≤ 22277
  · exact blk375 n (by omega) h375
  by_cases h376 : n ≤ 22367
  · exact blk376 n (by omega) h376
  by_cases h377 : n ≤ 22481
  · exact blk377 n (by omega) h377
  by_cases h378 : n ≤ 22541
  · exact blk378 n (by omega) h378
  by_cases h379 : n ≤ 22571
  · exact blk379 n (by omega) h379
  by_cases h380 : n ≤ 22619
  · exact blk380 n (by omega) h380
  by_cases h381 : n ≤ 22637
  · exact blk381 n (by omega) h381
  by_cases h382 : n ≤ 22697
  · exact blk382 n (by omega) h382
  by_cases h383 : n ≤ 22739
  · exact blk383 n (by omega) h383
  by_cases h384 : n ≤ 22859
  · exact blk384 n (by omega) h384
  by_cases h385 : n ≤ 22961
  · exact blk385 n (by omega) h385
  by_cases h386 : n ≤ 23027
  · exact blk386 n (by omega) h386
  by_cases h387 : n ≤ 23039
  · exact blk387 n (by omega) h387
  by_cases h388 : n ≤ 23057
  · exact blk388 n (by omega) h388
  by_cases h389 : n ≤ 23201
  · exact blk389 n (by omega) h389
  by_cases h390 : n ≤ 23291
  · exact blk390 n (by omega) h390
  by_cases h391 : n ≤ 23369
  · exact blk391 n (by omega) h391
  by_cases h392 : n ≤ 23537
  · exact blk392 n (by omega) h392
  by_cases h393 : n ≤ 23561
  · exact blk393 n (by omega) h393
  by_cases h394 : n ≤ 23627
  · exact blk394 n (by omega) h394
  by_cases h395 : n ≤ 23669
  · exact blk395 n (by omega) h395
  by_cases h396 : n ≤ 23687
  · exact blk396 n (by omega) h396
  by_cases h397 : n ≤ 23741
  · exact blk397 n (by omega) h397
  by_cases h398 : n ≤ 23831
  · exact blk398 n (by omega) h398
  exact blk399 n (by omega) (by omega)

private lemma seg10 : ∀ n : ℕ, 12055 ≤ n → n ≤ 27737 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h400 : n ≤ 24107
  · exact blk400 n (by omega) h400
  by_cases h401 : n ≤ 24179
  · exact blk401 n (by omega) h401
  by_cases h402 : n ≤ 24371
  · exact blk402 n (by omega) h402
  by_cases h403 : n ≤ 24419
  · exact blk403 n (by omega) h403
  by_cases h404 : n ≤ 24917
  · exact blk404 n (by omega) h404
  by_cases h405 : n ≤ 24977
  · exact blk405 n (by omega) h405
  by_cases h406 : n ≤ 25031
  · exact blk406 n (by omega) h406
  by_cases h407 : n ≤ 25169
  · exact blk407 n (by omega) h407
  by_cases h408 : n ≤ 25301
  · exact blk408 n (by omega) h408
  by_cases h409 : n ≤ 25307
  · exact blk409 n (by omega) h409
  by_cases h410 : n ≤ 25409
  · exact blk410 n (by omega) h410
  by_cases h411 : n ≤ 25469
  · exact blk411 n (by omega) h411
  by_cases h412 : n ≤ 25577
  · exact blk412 n (by omega) h412
  by_cases h413 : n ≤ 25601
  · exact blk413 n (by omega) h413
  by_cases h414 : n ≤ 25799
  · exact blk414 n (by omega) h414
  by_cases h415 : n ≤ 25847
  · exact blk415 n (by omega) h415
  by_cases h416 : n ≤ 25931
  · exact blk416 n (by omega) h416
  by_cases h417 : n ≤ 25997
  · exact blk417 n (by omega) h417
  by_cases h418 : n ≤ 26111
  · exact blk418 n (by omega) h418
  by_cases h419 : n ≤ 26249
  · exact blk419 n (by omega) h419
  by_cases h420 : n ≤ 26261
  · exact blk420 n (by omega) h420
  by_cases h421 : n ≤ 26681
  · exact blk421 n (by omega) h421
  by_cases h422 : n ≤ 26699
  · exact blk422 n (by omega) h422
  by_cases h423 : n ≤ 26711
  · exact blk423 n (by omega) h423
  by_cases h424 : n ≤ 26729
  · exact blk424 n (by omega) h424
  by_cases h425 : n ≤ 26861
  · exact blk425 n (by omega) h425
  by_cases h426 : n ≤ 26879
  · exact blk426 n (by omega) h426
  by_cases h427 : n ≤ 26891
  · exact blk427 n (by omega) h427
  by_cases h428 : n ≤ 26951
  · exact blk428 n (by omega) h428
  by_cases h429 : n ≤ 27059
  · exact blk429 n (by omega) h429
  by_cases h430 : n ≤ 27107
  · exact blk430 n (by omega) h430
  by_cases h431 : n ≤ 27239
  · exact blk431 n (by omega) h431
  by_cases h432 : n ≤ 27281
  · exact blk432 n (by omega) h432
  by_cases h433 : n ≤ 27407
  · exact blk433 n (by omega) h433
  by_cases h434 : n ≤ 27479
  · exact blk434 n (by omega) h434
  by_cases h435 : n ≤ 27527
  · exact blk435 n (by omega) h435
  by_cases h436 : n ≤ 27539
  · exact blk436 n (by omega) h436
  by_cases h437 : n ≤ 27581
  · exact blk437 n (by omega) h437
  by_cases h438 : n ≤ 27689
  · exact blk438 n (by omega) h438
  exact blk439 n (by omega) (by omega)

private lemma seg11 : ∀ n : ℕ, 13876 ≤ n → n ≤ 31181 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h440 : n ≤ 27749
  · exact blk440 n (by omega) h440
  by_cases h441 : n ≤ 27791
  · exact blk441 n (by omega) h441
  by_cases h442 : n ≤ 27917
  · exact blk442 n (by omega) h442
  by_cases h443 : n ≤ 27941
  · exact blk443 n (by omega) h443
  by_cases h444 : n ≤ 28097
  · exact blk444 n (by omega) h444
  by_cases h445 : n ≤ 28109
  · exact blk445 n (by omega) h445
  by_cases h446 : n ≤ 28181
  · exact blk446 n (by omega) h446
  by_cases h447 : n ≤ 28277
  · exact blk447 n (by omega) h447
  by_cases h448 : n ≤ 28307
  · exact blk448 n (by omega) h448
  by_cases h449 : n ≤ 28349
  · exact blk449 n (by omega) h449
  by_cases h450 : n ≤ 28409
  · exact blk450 n (by omega) h450
  by_cases h451 : n ≤ 28547
  · exact blk451 n (by omega) h451
  by_cases h452 : n ≤ 28571
  · exact blk452 n (by omega) h452
  by_cases h453 : n ≤ 28619
  · exact blk453 n (by omega) h453
  by_cases h454 : n ≤ 28661
  · exact blk454 n (by omega) h454
  by_cases h455 : n ≤ 28751
  · exact blk455 n (by omega) h455
  by_cases h456 : n ≤ 29021
  · exact blk456 n (by omega) h456
  by_cases h457 : n ≤ 29129
  · exact blk457 n (by omega) h457
  by_cases h458 : n ≤ 29207
  · exact blk458 n (by omega) h458
  by_cases h459 : n ≤ 29387
  · exact blk459 n (by omega) h459
  by_cases h460 : n ≤ 29399
  · exact blk460 n (by omega) h460
  by_cases h461 : n ≤ 29567
  · exact blk461 n (by omega) h461
  by_cases h462 : n ≤ 29669
  · exact blk462 n (by omega) h462
  by_cases h463 : n ≤ 29759
  · exact blk463 n (by omega) h463
  by_cases h464 : n ≤ 29879
  · exact blk464 n (by omega) h464
  by_cases h465 : n ≤ 30011
  · exact blk465 n (by omega) h465
  by_cases h466 : n ≤ 30089
  · exact blk466 n (by omega) h466
  by_cases h467 : n ≤ 30137
  · exact blk467 n (by omega) h467
  by_cases h468 : n ≤ 30269
  · exact blk468 n (by omega) h468
  by_cases h469 : n ≤ 30389
  · exact blk469 n (by omega) h469
  by_cases h470 : n ≤ 30467
  · exact blk470 n (by omega) h470
  by_cases h471 : n ≤ 30491
  · exact blk471 n (by omega) h471
  by_cases h472 : n ≤ 30557
  · exact blk472 n (by omega) h472
  by_cases h473 : n ≤ 30839
  · exact blk473 n (by omega) h473
  by_cases h474 : n ≤ 30851
  · exact blk474 n (by omega) h474
  by_cases h475 : n ≤ 30869
  · exact blk475 n (by omega) h475
  by_cases h476 : n ≤ 31079
  · exact blk476 n (by omega) h476
  by_cases h477 : n ≤ 31121
  · exact blk477 n (by omega) h477
  by_cases h478 : n ≤ 31151
  · exact blk478 n (by omega) h478
  exact blk479 n (by omega) (by omega)

private lemma seg12 : ∀ n : ℕ, 15625 ≤ n → n ≤ 33809 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h480 : n ≤ 31247
  · exact blk480 n (by omega) h480
  by_cases h481 : n ≤ 31319
  · exact blk481 n (by omega) h481
  by_cases h482 : n ≤ 31391
  · exact blk482 n (by omega) h482
  by_cases h483 : n ≤ 31511
  · exact blk483 n (by omega) h483
  by_cases h484 : n ≤ 31541
  · exact blk484 n (by omega) h484
  by_cases h485 : n ≤ 31721
  · exact blk485 n (by omega) h485
  by_cases h486 : n ≤ 31727
  · exact blk486 n (by omega) h486
  by_cases h487 : n ≤ 31769
  · exact blk487 n (by omega) h487
  by_cases h488 : n ≤ 31847
  · exact blk488 n (by omega) h488
  by_cases h489 : n ≤ 32027
  · exact blk489 n (by omega) h489
  by_cases h490 : n ≤ 32057
  · exact blk490 n (by omega) h490
  by_cases h491 : n ≤ 32117
  · exact blk491 n (by omega) h491
  by_cases h492 : n ≤ 32141
  · exact blk492 n (by omega) h492
  by_cases h493 : n ≤ 32189
  · exact blk493 n (by omega) h493
  by_cases h494 : n ≤ 32297
  · exact blk494 n (by omega) h494
  by_cases h495 : n ≤ 32321
  · exact blk495 n (by omega) h495
  by_cases h496 : n ≤ 32369
  · exact blk496 n (by omega) h496
  by_cases h497 : n ≤ 32411
  · exact blk497 n (by omega) h497
  by_cases h498 : n ≤ 32441
  · exact blk498 n (by omega) h498
  by_cases h499 : n ≤ 32531
  · exact blk499 n (by omega) h499
  by_cases h500 : n ≤ 32561
  · exact blk500 n (by omega) h500
  by_cases h501 : n ≤ 32609
  · exact blk501 n (by omega) h501
  by_cases h502 : n ≤ 32717
  · exact blk502 n (by omega) h502
  by_cases h503 : n ≤ 32801
  · exact blk503 n (by omega) h503
  by_cases h504 : n ≤ 32831
  · exact blk504 n (by omega) h504
  by_cases h505 : n ≤ 32909
  · exact blk505 n (by omega) h505
  by_cases h506 : n ≤ 32939
  · exact blk506 n (by omega) h506
  by_cases h507 : n ≤ 32969
  · exact blk507 n (by omega) h507
  by_cases h508 : n ≤ 33071
  · exact blk508 n (by omega) h508
  by_cases h509 : n ≤ 33149
  · exact blk509 n (by omega) h509
  by_cases h510 : n ≤ 33179
  · exact blk510 n (by omega) h510
  by_cases h511 : n ≤ 33287
  · exact blk511 n (by omega) h511
  by_cases h512 : n ≤ 33329
  · exact blk512 n (by omega) h512
  by_cases h513 : n ≤ 33347
  · exact blk513 n (by omega) h513
  by_cases h514 : n ≤ 33587
  · exact blk514 n (by omega) h514
  by_cases h515 : n ≤ 33599
  · exact blk515 n (by omega) h515
  by_cases h516 : n ≤ 33617
  · exact blk516 n (by omega) h516
  by_cases h517 : n ≤ 33749
  · exact blk517 n (by omega) h517
  by_cases h518 : n ≤ 33767
  · exact blk518 n (by omega) h518
  exact blk519 n (by omega) (by omega)

private lemma seg13 : ∀ n : ℕ, 16915 ≤ n → n ≤ 37307 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h520 : n ≤ 33827
  · exact blk520 n (by omega) h520
  by_cases h521 : n ≤ 34031
  · exact blk521 n (by omega) h521
  by_cases h522 : n ≤ 34127
  · exact blk522 n (by omega) h522
  by_cases h523 : n ≤ 34157
  · exact blk523 n (by omega) h523
  by_cases h524 : n ≤ 34211
  · exact blk524 n (by omega) h524
  by_cases h525 : n ≤ 34259
  · exact blk525 n (by omega) h525
  by_cases h526 : n ≤ 34301
  · exact blk526 n (by omega) h526
  by_cases h527 : n ≤ 34367
  · exact blk527 n (by omega) h527
  by_cases h528 : n ≤ 34469
  · exact blk528 n (by omega) h528
  by_cases h529 : n ≤ 34499
  · exact blk529 n (by omega) h529
  by_cases h530 : n ≤ 34511
  · exact blk530 n (by omega) h530
  by_cases h531 : n ≤ 34589
  · exact blk531 n (by omega) h531
  by_cases h532 : n ≤ 34649
  · exact blk532 n (by omega) h532
  by_cases h533 : n ≤ 34757
  · exact blk533 n (by omega) h533
  by_cases h534 : n ≤ 34841
  · exact blk534 n (by omega) h534
  by_cases h535 : n ≤ 34847
  · exact blk535 n (by omega) h535
  by_cases h536 : n ≤ 34961
  · exact blk536 n (by omega) h536
  by_cases h537 : n ≤ 35051
  · exact blk537 n (by omega) h537
  by_cases h538 : n ≤ 35081
  · exact blk538 n (by omega) h538
  by_cases h539 : n ≤ 35279
  · exact blk539 n (by omega) h539
  by_cases h540 : n ≤ 35447
  · exact blk540 n (by omega) h540
  by_cases h541 : n ≤ 35507
  · exact blk541 n (by omega) h541
  by_cases h542 : n ≤ 35531
  · exact blk542 n (by omega) h542
  by_cases h543 : n ≤ 35591
  · exact blk543 n (by omega) h543
  by_cases h544 : n ≤ 35729
  · exact blk544 n (by omega) h544
  by_cases h545 : n ≤ 35801
  · exact blk545 n (by omega) h545
  by_cases h546 : n ≤ 35837
  · exact blk546 n (by omega) h546
  by_cases h547 : n ≤ 35897
  · exact blk547 n (by omega) h547
  by_cases h548 : n ≤ 36011
  · exact blk548 n (by omega) h548
  by_cases h549 : n ≤ 36107
  · exact blk549 n (by omega) h549
  by_cases h550 : n ≤ 36341
  · exact blk550 n (by omega) h550
  by_cases h551 : n ≤ 36467
  · exact blk551 n (by omega) h551
  by_cases h552 : n ≤ 36527
  · exact blk552 n (by omega) h552
  by_cases h553 : n ≤ 36779
  · exact blk553 n (by omega) h553
  by_cases h554 : n ≤ 36791
  · exact blk554 n (by omega) h554
  by_cases h555 : n ≤ 36899
  · exact blk555 n (by omega) h555
  by_cases h556 : n ≤ 36929
  · exact blk556 n (by omega) h556
  by_cases h557 : n ≤ 37019
  · exact blk557 n (by omega) h557
  by_cases h558 : n ≤ 37199
  · exact blk558 n (by omega) h558
  exact blk559 n (by omega) (by omega)

private lemma seg14 : ∀ n : ℕ, 18670 ≤ n → n ≤ 41201 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h560 : n ≤ 37337
  · exact blk560 n (by omega) h560
  by_cases h561 : n ≤ 37361
  · exact blk561 n (by omega) h561
  by_cases h562 : n ≤ 37547
  · exact blk562 n (by omega) h562
  by_cases h563 : n ≤ 37571
  · exact blk563 n (by omega) h563
  by_cases h564 : n ≤ 37589
  · exact blk564 n (by omega) h564
  by_cases h565 : n ≤ 37691
  · exact blk565 n (by omega) h565
  by_cases h566 : n ≤ 37781
  · exact blk566 n (by omega) h566
  by_cases h567 : n ≤ 37811
  · exact blk567 n (by omega) h567
  by_cases h568 : n ≤ 37991
  · exact blk568 n (by omega) h568
  by_cases h569 : n ≤ 38237
  · exact blk569 n (by omega) h569
  by_cases h570 : n ≤ 38327
  · exact blk570 n (by omega) h570
  by_cases h571 : n ≤ 38447
  · exact blk571 n (by omega) h571
  by_cases h572 : n ≤ 38459
  · exact blk572 n (by omega) h572
  by_cases h573 : n ≤ 38567
  · exact blk573 n (by omega) h573
  by_cases h574 : n ≤ 38609
  · exact blk574 n (by omega) h574
  by_cases h575 : n ≤ 38651
  · exact blk575 n (by omega) h575
  by_cases h576 : n ≤ 38669
  · exact blk576 n (by omega) h576
  by_cases h577 : n ≤ 38711
  · exact blk577 n (by omega) h577
  by_cases h578 : n ≤ 38747
  · exact blk578 n (by omega) h578
  by_cases h579 : n ≤ 38921
  · exact blk579 n (by omega) h579
  by_cases h580 : n ≤ 39041
  · exact blk580 n (by omega) h580
  by_cases h581 : n ≤ 39161
  · exact blk581 n (by omega) h581
  by_cases h582 : n ≤ 39227
  · exact blk582 n (by omega) h582
  by_cases h583 : n ≤ 39239
  · exact blk583 n (by omega) h583
  by_cases h584 : n ≤ 39341
  · exact blk584 n (by omega) h584
  by_cases h585 : n ≤ 39371
  · exact blk585 n (by omega) h585
  by_cases h586 : n ≤ 39509
  · exact blk586 n (by omega) h586
  by_cases h587 : n ≤ 39827
  · exact blk587 n (by omega) h587
  by_cases h588 : n ≤ 39839
  · exact blk588 n (by omega) h588
  by_cases h589 : n ≤ 40037
  · exact blk589 n (by omega) h589
  by_cases h590 : n ≤ 40127
  · exact blk590 n (by omega) h590
  by_cases h591 : n ≤ 40151
  · exact blk591 n (by omega) h591
  by_cases h592 : n ≤ 40427
  · exact blk592 n (by omega) h592
  by_cases h593 : n ≤ 40529
  · exact blk593 n (by omega) h593
  by_cases h594 : n ≤ 40637
  · exact blk594 n (by omega) h594
  by_cases h595 : n ≤ 40697
  · exact blk595 n (by omega) h595
  by_cases h596 : n ≤ 40847
  · exact blk596 n (by omega) h596
  by_cases h597 : n ≤ 41141
  · exact blk597 n (by omega) h597
  by_cases h598 : n ≤ 41177
  · exact blk598 n (by omega) h598
  exact blk599 n (by omega) (by omega)

private lemma seg15 : ∀ n : ℕ, 20617 ≤ n → n ≤ 44531 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h600 : n ≤ 41231
  · exact blk600 n (by omega) h600
  by_cases h601 : n ≤ 41387
  · exact blk601 n (by omega) h601
  by_cases h602 : n ≤ 41411
  · exact blk602 n (by omega) h602
  by_cases h603 : n ≤ 41519
  · exact blk603 n (by omega) h603
  by_cases h604 : n ≤ 41609
  · exact blk604 n (by omega) h604
  by_cases h605 : n ≤ 41759
  · exact blk605 n (by omega) h605
  by_cases h606 : n ≤ 41849
  · exact blk606 n (by omega) h606
  by_cases h607 : n ≤ 41957
  · exact blk607 n (by omega) h607
  by_cases h608 : n ≤ 41981
  · exact blk608 n (by omega) h608
  by_cases h609 : n ≤ 42017
  · exact blk609 n (by omega) h609
  by_cases h610 : n ≤ 42071
  · exact blk610 n (by omega) h610
  by_cases h611 : n ≤ 42179
  · exact blk611 n (by omega) h611
  by_cases h612 : n ≤ 42221
  · exact blk612 n (by omega) h612
  by_cases h613 : n ≤ 42281
  · exact blk613 n (by omega) h613
  by_cases h614 : n ≤ 42407
  · exact blk614 n (by omega) h614
  by_cases h615 : n ≤ 42461
  · exact blk615 n (by omega) h615
  by_cases h616 : n ≤ 42569
  · exact blk616 n (by omega) h616
  by_cases h617 : n ≤ 42641
  · exact blk617 n (by omega) h617
  by_cases h618 : n ≤ 42701
  · exact blk618 n (by omega) h618
  by_cases h619 : n ≤ 42839
  · exact blk619 n (by omega) h619
  by_cases h620 : n ≤ 42899
  · exact blk620 n (by omega) h620
  by_cases h621 : n ≤ 43049
  · exact blk621 n (by omega) h621
  by_cases h622 : n ≤ 43319
  · exact blk622 n (by omega) h622
  by_cases h623 : n ≤ 43397
  · exact blk623 n (by omega) h623
  by_cases h624 : n ≤ 43541
  · exact blk624 n (by omega) h624
  by_cases h625 : n ≤ 43577
  · exact blk625 n (by omega) h625
  by_cases h626 : n ≤ 43607
  · exact blk626 n (by omega) h626
  by_cases h627 : n ≤ 43649
  · exact blk627 n (by omega) h627
  by_cases h628 : n ≤ 43781
  · exact blk628 n (by omega) h628
  by_cases h629 : n ≤ 43787
  · exact blk629 n (by omega) h629
  by_cases h630 : n ≤ 43889
  · exact blk630 n (by omega) h630
  by_cases h631 : n ≤ 43961
  · exact blk631 n (by omega) h631
  by_cases h632 : n ≤ 44027
  · exact blk632 n (by omega) h632
  by_cases h633 : n ≤ 44087
  · exact blk633 n (by omega) h633
  by_cases h634 : n ≤ 44129
  · exact blk634 n (by omega) h634
  by_cases h635 : n ≤ 44201
  · exact blk635 n (by omega) h635
  by_cases h636 : n ≤ 44267
  · exact blk636 n (by omega) h636
  by_cases h637 : n ≤ 44279
  · exact blk637 n (by omega) h637
  by_cases h638 : n ≤ 44381
  · exact blk638 n (by omega) h638
  exact blk639 n (by omega) (by omega)

private lemma seg16 : ∀ n : ℕ, 22312 ≤ n → n ≤ 48677 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h640 : n ≤ 44621
  · exact blk640 n (by omega) h640
  by_cases h641 : n ≤ 44699
  · exact blk641 n (by omega) h641
  by_cases h642 : n ≤ 44771
  · exact blk642 n (by omega) h642
  by_cases h643 : n ≤ 45119
  · exact blk643 n (by omega) h643
  by_cases h644 : n ≤ 45137
  · exact blk644 n (by omega) h644
  by_cases h645 : n ≤ 45179
  · exact blk645 n (by omega) h645
  by_cases h646 : n ≤ 45317
  · exact blk646 n (by omega) h646
  by_cases h647 : n ≤ 45341
  · exact blk647 n (by omega) h647
  by_cases h648 : n ≤ 45587
  · exact blk648 n (by omega) h648
  by_cases h649 : n ≤ 45821
  · exact blk649 n (by omega) h649
  by_cases h650 : n ≤ 46049
  · exact blk650 n (by omega) h650
  by_cases h651 : n ≤ 46091
  · exact blk651 n (by omega) h651
  by_cases h652 : n ≤ 46181
  · exact blk652 n (by omega) h652
  by_cases h653 : n ≤ 46271
  · exact blk653 n (by omega) h653
  by_cases h654 : n ≤ 46307
  · exact blk654 n (by omega) h654
  by_cases h655 : n ≤ 46349
  · exact blk655 n (by omega) h655
  by_cases h656 : n ≤ 46439
  · exact blk656 n (by omega) h656
  by_cases h657 : n ≤ 46589
  · exact blk657 n (by omega) h657
  by_cases h658 : n ≤ 46679
  · exact blk658 n (by omega) h658
  by_cases h659 : n ≤ 46769
  · exact blk659 n (by omega) h659
  by_cases h660 : n ≤ 46817
  · exact blk660 n (by omega) h660
  by_cases h661 : n ≤ 46829
  · exact blk661 n (by omega) h661
  by_cases h662 : n ≤ 47057
  · exact blk662 n (by omega) h662
  by_cases h663 : n ≤ 47147
  · exact blk663 n (by omega) h663
  by_cases h664 : n ≤ 47351
  · exact blk664 n (by omega) h664
  by_cases h665 : n ≤ 47387
  · exact blk665 n (by omega) h665
  by_cases h666 : n ≤ 47417
  · exact blk666 n (by omega) h666
  by_cases h667 : n ≤ 47657
  · exact blk667 n (by omega) h667
  by_cases h668 : n ≤ 47699
  · exact blk668 n (by omega) h668
  by_cases h669 : n ≤ 47711
  · exact blk669 n (by omega) h669
  by_cases h670 : n ≤ 47741
  · exact blk670 n (by omega) h670
  by_cases h671 : n ≤ 47777
  · exact blk671 n (by omega) h671
  by_cases h672 : n ≤ 47807
  · exact blk672 n (by omega) h672
  by_cases h673 : n ≤ 48119
  · exact blk673 n (by omega) h673
  by_cases h674 : n ≤ 48311
  · exact blk674 n (by omega) h674
  by_cases h675 : n ≤ 48407
  · exact blk675 n (by omega) h675
  by_cases h676 : n ≤ 48479
  · exact blk676 n (by omega) h676
  by_cases h677 : n ≤ 48539
  · exact blk677 n (by omega) h677
  by_cases h678 : n ≤ 48647
  · exact blk678 n (by omega) h678
  exact blk679 n (by omega) (by omega)

private lemma seg17 : ∀ n : ℕ, 24367 ≤ n → n ≤ 51437 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h680 : n ≤ 48731
  · exact blk680 n (by omega) h680
  by_cases h681 : n ≤ 48779
  · exact blk681 n (by omega) h681
  by_cases h682 : n ≤ 48821
  · exact blk682 n (by omega) h682
  by_cases h683 : n ≤ 48857
  · exact blk683 n (by omega) h683
  by_cases h684 : n ≤ 48869
  · exact blk684 n (by omega) h684
  by_cases h685 : n ≤ 48989
  · exact blk685 n (by omega) h685
  by_cases h686 : n ≤ 49031
  · exact blk686 n (by omega) h686
  by_cases h687 : n ≤ 49121
  · exact blk687 n (by omega) h687
  by_cases h688 : n ≤ 49169
  · exact blk688 n (by omega) h688
  by_cases h689 : n ≤ 49199
  · exact blk689 n (by omega) h689
  by_cases h690 : n ≤ 49277
  · exact blk690 n (by omega) h690
  by_cases h691 : n ≤ 49331
  · exact blk691 n (by omega) h691
  by_cases h692 : n ≤ 49367
  · exact blk692 n (by omega) h692
  by_cases h693 : n ≤ 49391
  · exact blk693 n (by omega) h693
  by_cases h694 : n ≤ 49409
  · exact blk694 n (by omega) h694
  by_cases h695 : n ≤ 49529
  · exact blk695 n (by omega) h695
  by_cases h696 : n ≤ 49547
  · exact blk696 n (by omega) h696
  by_cases h697 : n ≤ 49667
  · exact blk697 n (by omega) h697
  by_cases h698 : n ≤ 49739
  · exact blk698 n (by omega) h698
  by_cases h699 : n ≤ 49787
  · exact blk699 n (by omega) h699
  by_cases h700 : n ≤ 49919
  · exact blk700 n (by omega) h700
  by_cases h701 : n ≤ 49937
  · exact blk701 n (by omega) h701
  by_cases h702 : n ≤ 49991
  · exact blk702 n (by omega) h702
  by_cases h703 : n ≤ 50021
  · exact blk703 n (by omega) h703
  by_cases h704 : n ≤ 50051
  · exact blk704 n (by omega) h704
  by_cases h705 : n ≤ 50129
  · exact blk705 n (by omega) h705
  by_cases h706 : n ≤ 50261
  · exact blk706 n (by omega) h706
  by_cases h707 : n ≤ 50459
  · exact blk707 n (by omega) h707
  by_cases h708 : n ≤ 50549
  · exact blk708 n (by omega) h708
  by_cases h709 : n ≤ 50591
  · exact blk709 n (by omega) h709
  by_cases h710 : n ≤ 50891
  · exact blk710 n (by omega) h710
  by_cases h711 : n ≤ 50969
  · exact blk711 n (by omega) h711
  by_cases h712 : n ≤ 51059
  · exact blk712 n (by omega) h712
  by_cases h713 : n ≤ 51131
  · exact blk713 n (by omega) h713
  by_cases h714 : n ≤ 51197
  · exact blk714 n (by omega) h714
  by_cases h715 : n ≤ 51239
  · exact blk715 n (by omega) h715
  by_cases h716 : n ≤ 51341
  · exact blk716 n (by omega) h716
  by_cases h717 : n ≤ 51347
  · exact blk717 n (by omega) h717
  by_cases h718 : n ≤ 51419
  · exact blk718 n (by omega) h718
  exact blk719 n (by omega) (by omega)

private lemma seg18 : ∀ n : ℕ, 25741 ≤ n → n ≤ 55631 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h720 : n ≤ 51479
  · exact blk720 n (by omega) h720
  by_cases h721 : n ≤ 51719
  · exact blk721 n (by omega) h721
  by_cases h722 : n ≤ 51767
  · exact blk722 n (by omega) h722
  by_cases h723 : n ≤ 51827
  · exact blk723 n (by omega) h723
  by_cases h724 : n ≤ 51869
  · exact blk724 n (by omega) h724
  by_cases h725 : n ≤ 51971
  · exact blk725 n (by omega) h725
  by_cases h726 : n ≤ 52067
  · exact blk726 n (by omega) h726
  by_cases h727 : n ≤ 52181
  · exact blk727 n (by omega) h727
  by_cases h728 : n ≤ 52289
  · exact blk728 n (by omega) h728
  by_cases h729 : n ≤ 52361
  · exact blk729 n (by omega) h729
  by_cases h730 : n ≤ 52541
  · exact blk730 n (by omega) h730
  by_cases h731 : n ≤ 52709
  · exact blk731 n (by omega) h731
  by_cases h732 : n ≤ 52859
  · exact blk732 n (by omega) h732
  by_cases h733 : n ≤ 52901
  · exact blk733 n (by omega) h733
  by_cases h734 : n ≤ 53087
  · exact blk734 n (by omega) h734
  by_cases h735 : n ≤ 53147
  · exact blk735 n (by omega) h735
  by_cases h736 : n ≤ 53171
  · exact blk736 n (by omega) h736
  by_cases h737 : n ≤ 53231
  · exact blk737 n (by omega) h737
  by_cases h738 : n ≤ 53267
  · exact blk738 n (by omega) h738
  by_cases h739 : n ≤ 53279
  · exact blk739 n (by omega) h739
  by_cases h740 : n ≤ 53549
  · exact blk740 n (by omega) h740
  by_cases h741 : n ≤ 53591
  · exact blk741 n (by omega) h741
  by_cases h742 : n ≤ 53609
  · exact blk742 n (by omega) h742
  by_cases h743 : n ≤ 53717
  · exact blk743 n (by omega) h743
  by_cases h744 : n ≤ 53897
  · exact blk744 n (by omega) h744
  by_cases h745 : n ≤ 54011
  · exact blk745 n (by omega) h745
  by_cases h746 : n ≤ 54401
  · exact blk746 n (by omega) h746
  by_cases h747 : n ≤ 54419
  · exact blk747 n (by omega) h747
  by_cases h748 : n ≤ 54497
  · exact blk748 n (by omega) h748
  by_cases h749 : n ≤ 54539
  · exact blk749 n (by omega) h749
  by_cases h750 : n ≤ 54581
  · exact blk750 n (by omega) h750
  by_cases h751 : n ≤ 54629
  · exact blk751 n (by omega) h751
  by_cases h752 : n ≤ 54917
  · exact blk752 n (by omega) h752
  by_cases h753 : n ≤ 55049
  · exact blk753 n (by omega) h753
  by_cases h754 : n ≤ 55217
  · exact blk754 n (by omega) h754
  by_cases h755 : n ≤ 55331
  · exact blk755 n (by omega) h755
  by_cases h756 : n ≤ 55337
  · exact blk756 n (by omega) h756
  by_cases h757 : n ≤ 55439
  · exact blk757 n (by omega) h757
  by_cases h758 : n ≤ 55619
  · exact blk758 n (by omega) h758
  exact blk759 n (by omega) (by omega)

private lemma seg19 : ∀ n : ℕ, 27832 ≤ n → n ≤ 59021 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h760 : n ≤ 55661
  · exact blk760 n (by omega) h760
  by_cases h761 : n ≤ 55817
  · exact blk761 n (by omega) h761
  by_cases h762 : n ≤ 55901
  · exact blk762 n (by omega) h762
  by_cases h763 : n ≤ 55931
  · exact blk763 n (by omega) h763
  by_cases h764 : n ≤ 56039
  · exact blk764 n (by omega) h764
  by_cases h765 : n ≤ 56099
  · exact blk765 n (by omega) h765
  by_cases h766 : n ≤ 56207
  · exact blk766 n (by omega) h766
  by_cases h767 : n ≤ 56237
  · exact blk767 n (by omega) h767
  by_cases h768 : n ≤ 56267
  · exact blk768 n (by omega) h768
  by_cases h769 : n ≤ 56477
  · exact blk769 n (by omega) h769
  by_cases h770 : n ≤ 56501
  · exact blk770 n (by omega) h770
  by_cases h771 : n ≤ 56531
  · exact blk771 n (by omega) h771
  by_cases h772 : n ≤ 56597
  · exact blk772 n (by omega) h772
  by_cases h773 : n ≤ 56711
  · exact blk773 n (by omega) h773
  by_cases h774 : n ≤ 56807
  · exact blk774 n (by omega) h774
  by_cases h775 : n ≤ 56891
  · exact blk775 n (by omega) h775
  by_cases h776 : n ≤ 56909
  · exact blk776 n (by omega) h776
  by_cases h777 : n ≤ 56921
  · exact blk777 n (by omega) h777
  by_cases h778 : n ≤ 57191
  · exact blk778 n (by omega) h778
  by_cases h779 : n ≤ 57221
  · exact blk779 n (by omega) h779
  by_cases h780 : n ≤ 57269
  · exact blk780 n (by omega) h780
  by_cases h781 : n ≤ 57329
  · exact blk781 n (by omega) h781
  by_cases h782 : n ≤ 57347
  · exact blk782 n (by omega) h782
  by_cases h783 : n ≤ 57527
  · exact blk783 n (by omega) h783
  by_cases h784 : n ≤ 57557
  · exact blk784 n (by omega) h784
  by_cases h785 : n ≤ 57791
  · exact blk785 n (by omega) h785
  by_cases h786 : n ≤ 57899
  · exact blk786 n (by omega) h786
  by_cases h787 : n ≤ 58109
  · exact blk787 n (by omega) h787
  by_cases h788 : n ≤ 58151
  · exact blk788 n (by omega) h788
  by_cases h789 : n ≤ 58169
  · exact blk789 n (by omega) h789
  by_cases h790 : n ≤ 58229
  · exact blk790 n (by omega) h790
  by_cases h791 : n ≤ 58367
  · exact blk791 n (by omega) h791
  by_cases h792 : n ≤ 58391
  · exact blk792 n (by omega) h792
  by_cases h793 : n ≤ 58439
  · exact blk793 n (by omega) h793
  by_cases h794 : n ≤ 58451
  · exact blk794 n (by omega) h794
  by_cases h795 : n ≤ 58601
  · exact blk795 n (by omega) h795
  by_cases h796 : n ≤ 58787
  · exact blk796 n (by omega) h796
  by_cases h797 : n ≤ 58907
  · exact blk797 n (by omega) h797
  by_cases h798 : n ≤ 59009
  · exact blk798 n (by omega) h798
  exact blk799 n (by omega) (by omega)

private lemma seg20 : ∀ n : ℕ, 29527 ≤ n → n ≤ 63599 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h800 : n ≤ 59051
  · exact blk800 n (by omega) h800
  by_cases h801 : n ≤ 59207
  · exact blk801 n (by omega) h801
  by_cases h802 : n ≤ 59219
  · exact blk802 n (by omega) h802
  by_cases h803 : n ≤ 59357
  · exact blk803 n (by omega) h803
  by_cases h804 : n ≤ 59417
  · exact blk804 n (by omega) h804
  by_cases h805 : n ≤ 59441
  · exact blk805 n (by omega) h805
  by_cases h806 : n ≤ 59471
  · exact blk806 n (by omega) h806
  by_cases h807 : n ≤ 59627
  · exact blk807 n (by omega) h807
  by_cases h808 : n ≤ 59669
  · exact blk808 n (by omega) h808
  by_cases h809 : n ≤ 60089
  · exact blk809 n (by omega) h809
  by_cases h810 : n ≤ 60101
  · exact blk810 n (by omega) h810
  by_cases h811 : n ≤ 60167
  · exact blk811 n (by omega) h811
  by_cases h812 : n ≤ 60257
  · exact blk812 n (by omega) h812
  by_cases h813 : n ≤ 60647
  · exact blk813 n (by omega) h813
  by_cases h814 : n ≤ 60659
  · exact blk814 n (by omega) h814
  by_cases h815 : n ≤ 60761
  · exact blk815 n (by omega) h815
  by_cases h816 : n ≤ 60887
  · exact blk816 n (by omega) h816
  by_cases h817 : n ≤ 60899
  · exact blk817 n (by omega) h817
  by_cases h818 : n ≤ 60917
  · exact blk818 n (by omega) h818
  by_cases h819 : n ≤ 61151
  · exact blk819 n (by omega) h819
  by_cases h820 : n ≤ 61331
  · exact blk820 n (by omega) h820
  by_cases h821 : n ≤ 61379
  · exact blk821 n (by omega) h821
  by_cases h822 : n ≤ 61469
  · exact blk822 n (by omega) h822
  by_cases h823 : n ≤ 61559
  · exact blk823 n (by omega) h823
  by_cases h824 : n ≤ 61979
  · exact blk824 n (by omega) h824
  by_cases h825 : n ≤ 62129
  · exact blk825 n (by omega) h825
  by_cases h826 : n ≤ 62141
  · exact blk826 n (by omega) h826
  by_cases h827 : n ≤ 62189
  · exact blk827 n (by omega) h827
  by_cases h828 : n ≤ 62297
  · exact blk828 n (by omega) h828
  by_cases h829 : n ≤ 62927
  · exact blk829 n (by omega) h829
  by_cases h830 : n ≤ 62969
  · exact blk830 n (by omega) h830
  by_cases h831 : n ≤ 62981
  · exact blk831 n (by omega) h831
  by_cases h832 : n ≤ 62987
  · exact blk832 n (by omega) h832
  by_cases h833 : n ≤ 63029
  · exact blk833 n (by omega) h833
  by_cases h834 : n ≤ 63197
  · exact blk834 n (by omega) h834
  by_cases h835 : n ≤ 63311
  · exact blk835 n (by omega) h835
  by_cases h836 : n ≤ 63389
  · exact blk836 n (by omega) h836
  by_cases h837 : n ≤ 63419
  · exact blk837 n (by omega) h837
  by_cases h838 : n ≤ 63587
  · exact blk838 n (by omega) h838
  exact blk839 n (by omega) (by omega)

private lemma seg21 : ∀ n : ℕ, 31825 ≤ n → n ≤ 67577 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h840 : n ≤ 63647
  · exact blk840 n (by omega) h840
  by_cases h841 : n ≤ 63689
  · exact blk841 n (by omega) h841
  by_cases h842 : n ≤ 63839
  · exact blk842 n (by omega) h842
  by_cases h843 : n ≤ 64151
  · exact blk843 n (by omega) h843
  by_cases h844 : n ≤ 64187
  · exact blk844 n (by omega) h844
  by_cases h845 : n ≤ 64301
  · exact blk845 n (by omega) h845
  by_cases h846 : n ≤ 64451
  · exact blk846 n (by omega) h846
  by_cases h847 : n ≤ 64577
  · exact blk847 n (by omega) h847
  by_cases h848 : n ≤ 64661
  · exact blk848 n (by omega) h848
  by_cases h849 : n ≤ 64781
  · exact blk849 n (by omega) h849
  by_cases h850 : n ≤ 64877
  · exact blk850 n (by omega) h850
  by_cases h851 : n ≤ 64919
  · exact blk851 n (by omega) h851
  by_cases h852 : n ≤ 65027
  · exact blk852 n (by omega) h852
  by_cases h853 : n ≤ 65099
  · exact blk853 n (by omega) h853
  by_cases h854 : n ≤ 65171
  · exact blk854 n (by omega) h854
  by_cases h855 : n ≤ 65267
  · exact blk855 n (by omega) h855
  by_cases h856 : n ≤ 65447
  · exact blk856 n (by omega) h856
  by_cases h857 : n ≤ 65519
  · exact blk857 n (by omega) h857
  by_cases h858 : n ≤ 65537
  · exact blk858 n (by omega) h858
  by_cases h859 : n ≤ 65579
  · exact blk859 n (by omega) h859
  by_cases h860 : n ≤ 65699
  · exact blk860 n (by omega) h860
  by_cases h861 : n ≤ 65717
  · exact blk861 n (by omega) h861
  by_cases h862 : n ≤ 65729
  · exact blk862 n (by omega) h862
  by_cases h863 : n ≤ 65837
  · exact blk863 n (by omega) h863
  by_cases h864 : n ≤ 65927
  · exact blk864 n (by omega) h864
  by_cases h865 : n ≤ 65981
  · exact blk865 n (by omega) h865
  by_cases h866 : n ≤ 66107
  · exact blk866 n (by omega) h866
  by_cases h867 : n ≤ 66359
  · exact blk867 n (by omega) h867
  by_cases h868 : n ≤ 66569
  · exact blk868 n (by omega) h868
  by_cases h869 : n ≤ 66749
  · exact blk869 n (by omega) h869
  by_cases h870 : n ≤ 66851
  · exact blk870 n (by omega) h870
  by_cases h871 : n ≤ 66947
  · exact blk871 n (by omega) h871
  by_cases h872 : n ≤ 67139
  · exact blk872 n (by omega) h872
  by_cases h873 : n ≤ 67187
  · exact blk873 n (by omega) h873
  by_cases h874 : n ≤ 67211
  · exact blk874 n (by omega) h874
  by_cases h875 : n ≤ 67217
  · exact blk875 n (by omega) h875
  by_cases h876 : n ≤ 67271
  · exact blk876 n (by omega) h876
  by_cases h877 : n ≤ 67409
  · exact blk877 n (by omega) h877
  by_cases h878 : n ≤ 67427
  · exact blk878 n (by omega) h878
  exact blk879 n (by omega) (by omega)

private lemma seg22 : ∀ n : ℕ, 33880 ≤ n → n ≤ 71261 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h880 : n ≤ 67757
  · exact blk880 n (by omega) h880
  by_cases h881 : n ≤ 67931
  · exact blk881 n (by omega) h881
  by_cases h882 : n ≤ 68111
  · exact blk882 n (by omega) h882
  by_cases h883 : n ≤ 68207
  · exact blk883 n (by omega) h883
  by_cases h884 : n ≤ 68279
  · exact blk884 n (by omega) h884
  by_cases h885 : n ≤ 68447
  · exact blk885 n (by omega) h885
  by_cases h886 : n ≤ 68489
  · exact blk886 n (by omega) h886
  by_cases h887 : n ≤ 68711
  · exact blk887 n (by omega) h887
  by_cases h888 : n ≤ 68819
  · exact blk888 n (by omega) h888
  by_cases h889 : n ≤ 68879
  · exact blk889 n (by omega) h889
  by_cases h890 : n ≤ 68897
  · exact blk890 n (by omega) h890
  by_cases h891 : n ≤ 69029
  · exact blk891 n (by omega) h891
  by_cases h892 : n ≤ 69149
  · exact blk892 n (by omega) h892
  by_cases h893 : n ≤ 69191
  · exact blk893 n (by omega) h893
  by_cases h894 : n ≤ 69257
  · exact blk894 n (by omega) h894
  by_cases h895 : n ≤ 69401
  · exact blk895 n (by omega) h895
  by_cases h896 : n ≤ 69491
  · exact blk896 n (by omega) h896
  by_cases h897 : n ≤ 69497
  · exact blk897 n (by omega) h897
  by_cases h898 : n ≤ 69737
  · exact blk898 n (by omega) h898
  by_cases h899 : n ≤ 69761
  · exact blk899 n (by omega) h899
  by_cases h900 : n ≤ 69827
  · exact blk900 n (by omega) h900
  by_cases h901 : n ≤ 69857
  · exact blk901 n (by omega) h901
  by_cases h902 : n ≤ 69929
  · exact blk902 n (by omega) h902
  by_cases h903 : n ≤ 70001
  · exact blk903 n (by omega) h903
  by_cases h904 : n ≤ 70121
  · exact blk904 n (by omega) h904
  by_cases h905 : n ≤ 70139
  · exact blk905 n (by omega) h905
  by_cases h906 : n ≤ 70181
  · exact blk906 n (by omega) h906
  by_cases h907 : n ≤ 70199
  · exact blk907 n (by omega) h907
  by_cases h908 : n ≤ 70379
  · exact blk908 n (by omega) h908
  by_cases h909 : n ≤ 70457
  · exact blk909 n (by omega) h909
  by_cases h910 : n ≤ 70487
  · exact blk910 n (by omega) h910
  by_cases h911 : n ≤ 70571
  · exact blk911 n (by omega) h911
  by_cases h912 : n ≤ 70619
  · exact blk912 n (by omega) h912
  by_cases h913 : n ≤ 70841
  · exact blk913 n (by omega) h913
  by_cases h914 : n ≤ 70877
  · exact blk914 n (by omega) h914
  by_cases h915 : n ≤ 70919
  · exact blk915 n (by omega) h915
  by_cases h916 : n ≤ 70949
  · exact blk916 n (by omega) h916
  by_cases h917 : n ≤ 70979
  · exact blk917 n (by omega) h917
  by_cases h918 : n ≤ 70997
  · exact blk918 n (by omega) h918
  exact blk919 n (by omega) (by omega)

private lemma seg23 : ∀ n : ℕ, 35665 ≤ n → n ≤ 75389 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h920 : n ≤ 71327
  · exact blk920 n (by omega) h920
  by_cases h921 : n ≤ 71339
  · exact blk921 n (by omega) h921
  by_cases h922 : n ≤ 71387
  · exact blk922 n (by omega) h922
  by_cases h923 : n ≤ 71411
  · exact blk923 n (by omega) h923
  by_cases h924 : n ≤ 71471
  · exact blk924 n (by omega) h924
  by_cases h925 : n ≤ 71549
  · exact blk925 n (by omega) h925
  by_cases h926 : n ≤ 71711
  · exact blk926 n (by omega) h926
  by_cases h927 : n ≤ 71807
  · exact blk927 n (by omega) h927
  by_cases h928 : n ≤ 71879
  · exact blk928 n (by omega) h928
  by_cases h929 : n ≤ 72089
  · exact blk929 n (by omega) h929
  by_cases h930 : n ≤ 72101
  · exact blk930 n (by omega) h930
  by_cases h931 : n ≤ 72167
  · exact blk931 n (by omega) h931
  by_cases h932 : n ≤ 72221
  · exact blk932 n (by omega) h932
  by_cases h933 : n ≤ 72227
  · exact blk933 n (by omega) h933
  by_cases h934 : n ≤ 72251
  · exact blk934 n (by omega) h934
  by_cases h935 : n ≤ 72269
  · exact blk935 n (by omega) h935
  by_cases h936 : n ≤ 72467
  · exact blk936 n (by omega) h936
  by_cases h937 : n ≤ 72647
  · exact blk937 n (by omega) h937
  by_cases h938 : n ≤ 72671
  · exact blk938 n (by omega) h938
  by_cases h939 : n ≤ 72869
  · exact blk939 n (by omega) h939
  by_cases h940 : n ≤ 73037
  · exact blk940 n (by omega) h940
  by_cases h941 : n ≤ 73061
  · exact blk941 n (by omega) h941
  by_cases h942 : n ≤ 73361
  · exact blk942 n (by omega) h942
  by_cases h943 : n ≤ 73607
  · exact blk943 n (by omega) h943
  by_cases h944 : n ≤ 73679
  · exact blk944 n (by omega) h944
  by_cases h945 : n ≤ 73847
  · exact blk945 n (by omega) h945
  by_cases h946 : n ≤ 74099
  · exact blk946 n (by omega) h946
  by_cases h947 : n ≤ 74159
  · exact blk947 n (by omega) h947
  by_cases h948 : n ≤ 74201
  · exact blk948 n (by omega) h948
  by_cases h949 : n ≤ 74381
  · exact blk949 n (by omega) h949
  by_cases h950 : n ≤ 74411
  · exact blk950 n (by omega) h950
  by_cases h951 : n ≤ 74507
  · exact blk951 n (by omega) h951
  by_cases h952 : n ≤ 74609
  · exact blk952 n (by omega) h952
  by_cases h953 : n ≤ 74717
  · exact blk953 n (by omega) h953
  by_cases h954 : n ≤ 74729
  · exact blk954 n (by omega) h954
  by_cases h955 : n ≤ 74759
  · exact blk955 n (by omega) h955
  by_cases h956 : n ≤ 75011
  · exact blk956 n (by omega) h956
  by_cases h957 : n ≤ 75167
  · exact blk957 n (by omega) h957
  by_cases h958 : n ≤ 75209
  · exact blk958 n (by omega) h958
  exact blk959 n (by omega) (by omega)

private lemma seg24 : ∀ n : ℕ, 37702 ≤ n → n ≤ 79691 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h960 : n ≤ 75401
  · exact blk960 n (by omega) h960
  by_cases h961 : n ≤ 75539
  · exact blk961 n (by omega) h961
  by_cases h962 : n ≤ 75617
  · exact blk962 n (by omega) h962
  by_cases h963 : n ≤ 75707
  · exact blk963 n (by omega) h963
  by_cases h964 : n ≤ 75989
  · exact blk964 n (by omega) h964
  by_cases h965 : n ≤ 76001
  · exact blk965 n (by omega) h965
  by_cases h966 : n ≤ 76079
  · exact blk966 n (by omega) h966
  by_cases h967 : n ≤ 76157
  · exact blk967 n (by omega) h967
  by_cases h968 : n ≤ 76259
  · exact blk968 n (by omega) h968
  by_cases h969 : n ≤ 76367
  · exact blk969 n (by omega) h969
  by_cases h970 : n ≤ 76421
  · exact blk970 n (by omega) h970
  by_cases h971 : n ≤ 76541
  · exact blk971 n (by omega) h971
  by_cases h972 : n ≤ 76649
  · exact blk972 n (by omega) h972
  by_cases h973 : n ≤ 76829
  · exact blk973 n (by omega) h973
  by_cases h974 : n ≤ 76871
  · exact blk974 n (by omega) h974
  by_cases h975 : n ≤ 76961
  · exact blk975 n (by omega) h975
  by_cases h976 : n ≤ 77237
  · exact blk976 n (by omega) h976
  by_cases h977 : n ≤ 77261
  · exact blk977 n (by omega) h977
  by_cases h978 : n ≤ 77267
  · exact blk978 n (by omega) h978
  by_cases h979 : n ≤ 77417
  · exact blk979 n (by omega) h979
  by_cases h980 : n ≤ 77477
  · exact blk980 n (by omega) h980
  by_cases h981 : n ≤ 77489
  · exact blk981 n (by omega) h981
  by_cases h982 : n ≤ 77549
  · exact blk982 n (by omega) h982
  by_cases h983 : n ≤ 77687
  · exact blk983 n (by omega) h983
  by_cases h984 : n ≤ 77711
  · exact blk984 n (by omega) h984
  by_cases h985 : n ≤ 78137
  · exact blk985 n (by omega) h985
  by_cases h986 : n ≤ 78191
  · exact blk986 n (by omega) h986
  by_cases h987 : n ≤ 78437
  · exact blk987 n (by omega) h987
  by_cases h988 : n ≤ 78509
  · exact blk988 n (by omega) h988
  by_cases h989 : n ≤ 78539
  · exact blk989 n (by omega) h989
  by_cases h990 : n ≤ 78569
  · exact blk990 n (by omega) h990
  by_cases h991 : n ≤ 78779
  · exact blk991 n (by omega) h991
  by_cases h992 : n ≤ 78887
  · exact blk992 n (by omega) h992
  by_cases h993 : n ≤ 78977
  · exact blk993 n (by omega) h993
  by_cases h994 : n ≤ 79151
  · exact blk994 n (by omega) h994
  by_cases h995 : n ≤ 79229
  · exact blk995 n (by omega) h995
  by_cases h996 : n ≤ 79397
  · exact blk996 n (by omega) h996
  by_cases h997 : n ≤ 79559
  · exact blk997 n (by omega) h997
  by_cases h998 : n ≤ 79631
  · exact blk998 n (by omega) h998
  exact blk999 n (by omega) (by omega)

private lemma seg25 : ∀ n : ℕ, 39850 ≤ n → n ≤ 82727 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h1000 : n ≤ 79697
  · exact blk1000 n (by omega) h1000
  by_cases h1001 : n ≤ 79811
  · exact blk1001 n (by omega) h1001
  by_cases h1002 : n ≤ 79841
  · exact blk1002 n (by omega) h1002
  by_cases h1003 : n ≤ 79901
  · exact blk1003 n (by omega) h1003
  by_cases h1004 : n ≤ 79997
  · exact blk1004 n (by omega) h1004
  by_cases h1005 : n ≤ 80147
  · exact blk1005 n (by omega) h1005
  by_cases h1006 : n ≤ 80207
  · exact blk1006 n (by omega) h1006
  by_cases h1007 : n ≤ 80231
  · exact blk1007 n (by omega) h1007
  by_cases h1008 : n ≤ 80447
  · exact blk1008 n (by omega) h1008
  by_cases h1009 : n ≤ 80471
  · exact blk1009 n (by omega) h1009
  by_cases h1010 : n ≤ 80489
  · exact blk1010 n (by omega) h1010
  by_cases h1011 : n ≤ 80627
  · exact blk1011 n (by omega) h1011
  by_cases h1012 : n ≤ 80669
  · exact blk1012 n (by omega) h1012
  by_cases h1013 : n ≤ 80681
  · exact blk1013 n (by omega) h1013
  by_cases h1014 : n ≤ 80747
  · exact blk1014 n (by omega) h1014
  by_cases h1015 : n ≤ 80777
  · exact blk1015 n (by omega) h1015
  by_cases h1016 : n ≤ 80831
  · exact blk1016 n (by omega) h1016
  by_cases h1017 : n ≤ 80909
  · exact blk1017 n (by omega) h1017
  by_cases h1018 : n ≤ 81017
  · exact blk1018 n (by omega) h1018
  by_cases h1019 : n ≤ 81041
  · exact blk1019 n (by omega) h1019
  by_cases h1020 : n ≤ 81047
  · exact blk1020 n (by omega) h1020
  by_cases h1021 : n ≤ 81197
  · exact blk1021 n (by omega) h1021
  by_cases h1022 : n ≤ 81281
  · exact blk1022 n (by omega) h1022
  by_cases h1023 : n ≤ 81371
  · exact blk1023 n (by omega) h1023
  by_cases h1024 : n ≤ 81551
  · exact blk1024 n (by omega) h1024
  by_cases h1025 : n ≤ 81647
  · exact blk1025 n (by omega) h1025
  by_cases h1026 : n ≤ 81701
  · exact blk1026 n (by omega) h1026
  by_cases h1027 : n ≤ 81899
  · exact blk1027 n (by omega) h1027
  by_cases h1028 : n ≤ 81929
  · exact blk1028 n (by omega) h1028
  by_cases h1029 : n ≤ 81971
  · exact blk1029 n (by omega) h1029
  by_cases h1030 : n ≤ 82007
  · exact blk1030 n (by omega) h1030
  by_cases h1031 : n ≤ 82037
  · exact blk1031 n (by omega) h1031
  by_cases h1032 : n ≤ 82139
  · exact blk1032 n (by omega) h1032
  by_cases h1033 : n ≤ 82217
  · exact blk1033 n (by omega) h1033
  by_cases h1034 : n ≤ 82349
  · exact blk1034 n (by omega) h1034
  by_cases h1035 : n ≤ 82469
  · exact blk1035 n (by omega) h1035
  by_cases h1036 : n ≤ 82529
  · exact blk1036 n (by omega) h1036
  by_cases h1037 : n ≤ 82559
  · exact blk1037 n (by omega) h1037
  by_cases h1038 : n ≤ 82721
  · exact blk1038 n (by omega) h1038
  exact blk1039 n (by omega) (by omega)

private lemma seg26 : ∀ n : ℕ, 41380 ≤ n → n ≤ 86531 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h1040 : n ≤ 82757
  · exact blk1040 n (by omega) h1040
  by_cases h1041 : n ≤ 82811
  · exact blk1041 n (by omega) h1041
  by_cases h1042 : n ≤ 82889
  · exact blk1042 n (by omega) h1042
  by_cases h1043 : n ≤ 83219
  · exact blk1043 n (by omega) h1043
  by_cases h1044 : n ≤ 83231
  · exact blk1044 n (by omega) h1044
  by_cases h1045 : n ≤ 83267
  · exact blk1045 n (by omega) h1045
  by_cases h1046 : n ≤ 83339
  · exact blk1046 n (by omega) h1046
  by_cases h1047 : n ≤ 83399
  · exact blk1047 n (by omega) h1047
  by_cases h1048 : n ≤ 83561
  · exact blk1048 n (by omega) h1048
  by_cases h1049 : n ≤ 83639
  · exact blk1049 n (by omega) h1049
  by_cases h1050 : n ≤ 83717
  · exact blk1050 n (by omega) h1050
  by_cases h1051 : n ≤ 84059
  · exact blk1051 n (by omega) h1051
  by_cases h1052 : n ≤ 84179
  · exact blk1052 n (by omega) h1052
  by_cases h1053 : n ≤ 84221
  · exact blk1053 n (by omega) h1053
  by_cases h1054 : n ≤ 84317
  · exact blk1054 n (by omega) h1054
  by_cases h1055 : n ≤ 84347
  · exact blk1055 n (by omega) h1055
  by_cases h1056 : n ≤ 84389
  · exact blk1056 n (by omega) h1056
  by_cases h1057 : n ≤ 84521
  · exact blk1057 n (by omega) h1057
  by_cases h1058 : n ≤ 84629
  · exact blk1058 n (by omega) h1058
  by_cases h1059 : n ≤ 84809
  · exact blk1059 n (by omega) h1059
  by_cases h1060 : n ≤ 84857
  · exact blk1060 n (by omega) h1060
  by_cases h1061 : n ≤ 84869
  · exact blk1061 n (by omega) h1061
  by_cases h1062 : n ≤ 84977
  · exact blk1062 n (by omega) h1062
  by_cases h1063 : n ≤ 85091
  · exact blk1063 n (by omega) h1063
  by_cases h1064 : n ≤ 85199
  · exact blk1064 n (by omega) h1064
  by_cases h1065 : n ≤ 85331
  · exact blk1065 n (by omega) h1065
  by_cases h1066 : n ≤ 85361
  · exact blk1066 n (by omega) h1066
  by_cases h1067 : n ≤ 85427
  · exact blk1067 n (by omega) h1067
  by_cases h1068 : n ≤ 85451
  · exact blk1068 n (by omega) h1068
  by_cases h1069 : n ≤ 85619
  · exact blk1069 n (by omega) h1069
  by_cases h1070 : n ≤ 85667
  · exact blk1070 n (by omega) h1070
  by_cases h1071 : n ≤ 85817
  · exact blk1071 n (by omega) h1071
  by_cases h1072 : n ≤ 85829
  · exact blk1072 n (by omega) h1072
  by_cases h1073 : n ≤ 85931
  · exact blk1073 n (by omega) h1073
  by_cases h1074 : n ≤ 86027
  · exact blk1074 n (by omega) h1074
  by_cases h1075 : n ≤ 86111
  · exact blk1075 n (by omega) h1075
  by_cases h1076 : n ≤ 86291
  · exact blk1076 n (by omega) h1076
  by_cases h1077 : n ≤ 86351
  · exact blk1077 n (by omega) h1077
  by_cases h1078 : n ≤ 86369
  · exact blk1078 n (by omega) h1078
  exact blk1079 n (by omega) (by omega)

private lemma seg27 : ∀ n : ℕ, 43315 ≤ n → n ≤ 90437 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h1080 : n ≤ 86627
  · exact blk1080 n (by omega) h1080
  by_cases h1081 : n ≤ 86927
  · exact blk1081 n (by omega) h1081
  by_cases h1082 : n ≤ 87011
  · exact blk1082 n (by omega) h1082
  by_cases h1083 : n ≤ 87119
  · exact blk1083 n (by omega) h1083
  by_cases h1084 : n ≤ 87149
  · exact blk1084 n (by omega) h1084
  by_cases h1085 : n ≤ 87179
  · exact blk1085 n (by omega) h1085
  by_cases h1086 : n ≤ 87221
  · exact blk1086 n (by omega) h1086
  by_cases h1087 : n ≤ 87251
  · exact blk1087 n (by omega) h1087
  by_cases h1088 : n ≤ 87509
  · exact blk1088 n (by omega) h1088
  by_cases h1089 : n ≤ 87539
  · exact blk1089 n (by omega) h1089
  by_cases h1090 : n ≤ 87557
  · exact blk1090 n (by omega) h1090
  by_cases h1091 : n ≤ 87587
  · exact blk1091 n (by omega) h1091
  by_cases h1092 : n ≤ 87629
  · exact blk1092 n (by omega) h1092
  by_cases h1093 : n ≤ 87641
  · exact blk1093 n (by omega) h1093
  by_cases h1094 : n ≤ 87719
  · exact blk1094 n (by omega) h1094
  by_cases h1095 : n ≤ 87959
  · exact blk1095 n (by omega) h1095
  by_cases h1096 : n ≤ 88001
  · exact blk1096 n (by omega) h1096
  by_cases h1097 : n ≤ 88259
  · exact blk1097 n (by omega) h1097
  by_cases h1098 : n ≤ 88337
  · exact blk1098 n (by omega) h1098
  by_cases h1099 : n ≤ 88469
  · exact blk1099 n (by omega) h1099
  by_cases h1100 : n ≤ 88589
  · exact blk1100 n (by omega) h1100
  by_cases h1101 : n ≤ 88607
  · exact blk1101 n (by omega) h1101
  by_cases h1102 : n ≤ 88661
  · exact blk1102 n (by omega) h1102
  by_cases h1103 : n ≤ 88799
  · exact blk1103 n (by omega) h1103
  by_cases h1104 : n ≤ 88811
  · exact blk1104 n (by omega) h1104
  by_cases h1105 : n ≤ 88817
  · exact blk1105 n (by omega) h1105
  by_cases h1106 : n ≤ 89069
  · exact blk1106 n (by omega) h1106
  by_cases h1107 : n ≤ 89519
  · exact blk1107 n (by omega) h1107
  by_cases h1108 : n ≤ 89561
  · exact blk1108 n (by omega) h1108
  by_cases h1109 : n ≤ 89597
  · exact blk1109 n (by omega) h1109
  by_cases h1110 : n ≤ 89657
  · exact blk1110 n (by omega) h1110
  by_cases h1111 : n ≤ 89669
  · exact blk1111 n (by omega) h1111
  by_cases h1112 : n ≤ 89819
  · exact blk1112 n (by omega) h1112
  by_cases h1113 : n ≤ 89897
  · exact blk1113 n (by omega) h1113
  by_cases h1114 : n ≤ 90017
  · exact blk1114 n (by omega) h1114
  by_cases h1115 : n ≤ 90071
  · exact blk1115 n (by omega) h1115
  by_cases h1116 : n ≤ 90197
  · exact blk1116 n (by omega) h1116
  by_cases h1117 : n ≤ 90371
  · exact blk1117 n (by omega) h1117
  by_cases h1118 : n ≤ 90401
  · exact blk1118 n (by omega) h1118
  exact blk1119 n (by omega) (by omega)

private lemma seg28 : ∀ n : ℕ, 45265 ≤ n → n ≤ 94109 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h1120 : n ≤ 90527
  · exact blk1120 n (by omega) h1120
  by_cases h1121 : n ≤ 90617
  · exact blk1121 n (by omega) h1121
  by_cases h1122 : n ≤ 90677
  · exact blk1122 n (by omega) h1122
  by_cases h1123 : n ≤ 90821
  · exact blk1123 n (by omega) h1123
  by_cases h1124 : n ≤ 91079
  · exact blk1124 n (by omega) h1124
  by_cases h1125 : n ≤ 91097
  · exact blk1125 n (by omega) h1125
  by_cases h1126 : n ≤ 91127
  · exact blk1126 n (by omega) h1126
  by_cases h1127 : n ≤ 91139
  · exact blk1127 n (by omega) h1127
  by_cases h1128 : n ≤ 91151
  · exact blk1128 n (by omega) h1128
  by_cases h1129 : n ≤ 91367
  · exact blk1129 n (by omega) h1129
  by_cases h1130 : n ≤ 91457
  · exact blk1130 n (by omega) h1130
  by_cases h1131 : n ≤ 91571
  · exact blk1131 n (by omega) h1131
  by_cases h1132 : n ≤ 91811
  · exact blk1132 n (by omega) h1132
  by_cases h1133 : n ≤ 91967
  · exact blk1133 n (by omega) h1133
  by_cases h1134 : n ≤ 92177
  · exact blk1134 n (by omega) h1134
  by_cases h1135 : n ≤ 92219
  · exact blk1135 n (by omega) h1135
  by_cases h1136 : n ≤ 92381
  · exact blk1136 n (by omega) h1136
  by_cases h1137 : n ≤ 92399
  · exact blk1137 n (by omega) h1137
  by_cases h1138 : n ≤ 92459
  · exact blk1138 n (by omega) h1138
  by_cases h1139 : n ≤ 92567
  · exact blk1139 n (by omega) h1139
  by_cases h1140 : n ≤ 92639
  · exact blk1140 n (by omega) h1140
  by_cases h1141 : n ≤ 92669
  · exact blk1141 n (by omega) h1141
  by_cases h1142 : n ≤ 92681
  · exact blk1142 n (by omega) h1142
  by_cases h1143 : n ≤ 92789
  · exact blk1143 n (by omega) h1143
  by_cases h1144 : n ≤ 92861
  · exact blk1144 n (by omega) h1144
  by_cases h1145 : n ≤ 92957
  · exact blk1145 n (by omega) h1145
  by_cases h1146 : n ≤ 93131
  · exact blk1146 n (by omega) h1146
  by_cases h1147 : n ≤ 93239
  · exact blk1147 n (by omega) h1147
  by_cases h1148 : n ≤ 93251
  · exact blk1148 n (by omega) h1148
  by_cases h1149 : n ≤ 93281
  · exact blk1149 n (by omega) h1149
  by_cases h1150 : n ≤ 93479
  · exact blk1150 n (by omega) h1150
  by_cases h1151 : n ≤ 93491
  · exact blk1151 n (by omega) h1151
  by_cases h1152 : n ≤ 93557
  · exact blk1152 n (by omega) h1152
  by_cases h1153 : n ≤ 93701
  · exact blk1153 n (by omega) h1153
  by_cases h1154 : n ≤ 93761
  · exact blk1154 n (by omega) h1154
  by_cases h1155 : n ≤ 93809
  · exact blk1155 n (by omega) h1155
  by_cases h1156 : n ≤ 93887
  · exact blk1156 n (by omega) h1156
  by_cases h1157 : n ≤ 93911
  · exact blk1157 n (by omega) h1157
  by_cases h1158 : n ≤ 94007
  · exact blk1158 n (by omega) h1158
  exact blk1159 n (by omega) (by omega)

private lemma seg29 : ∀ n : ℕ, 47077 ≤ n → n ≤ 97847 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h1160 : n ≤ 94151
  · exact blk1160 n (by omega) h1160
  by_cases h1161 : n ≤ 94307
  · exact blk1161 n (by omega) h1161
  by_cases h1162 : n ≤ 94349
  · exact blk1162 n (by omega) h1162
  by_cases h1163 : n ≤ 94397
  · exact blk1163 n (by omega) h1163
  by_cases h1164 : n ≤ 94439
  · exact blk1164 n (by omega) h1164
  by_cases h1165 : n ≤ 94529
  · exact blk1165 n (by omega) h1165
  by_cases h1166 : n ≤ 94541
  · exact blk1166 n (by omega) h1166
  by_cases h1167 : n ≤ 94559
  · exact blk1167 n (by omega) h1167
  by_cases h1168 : n ≤ 94649
  · exact blk1168 n (by omega) h1168
  by_cases h1169 : n ≤ 94847
  · exact blk1169 n (by omega) h1169
  by_cases h1170 : n ≤ 94949
  · exact blk1170 n (by omega) h1170
  by_cases h1171 : n ≤ 95087
  · exact blk1171 n (by omega) h1171
  by_cases h1172 : n ≤ 95189
  · exact blk1172 n (by omega) h1172
  by_cases h1173 : n ≤ 95231
  · exact blk1173 n (by omega) h1173
  by_cases h1174 : n ≤ 95441
  · exact blk1174 n (by omega) h1174
  by_cases h1175 : n ≤ 95789
  · exact blk1175 n (by omega) h1175
  by_cases h1176 : n ≤ 95801
  · exact blk1176 n (by omega) h1176
  by_cases h1177 : n ≤ 95957
  · exact blk1177 n (by omega) h1177
  by_cases h1178 : n ≤ 95987
  · exact blk1178 n (by omega) h1178
  by_cases h1179 : n ≤ 96179
  · exact blk1179 n (by omega) h1179
  by_cases h1180 : n ≤ 96221
  · exact blk1180 n (by omega) h1180
  by_cases h1181 : n ≤ 96329
  · exact blk1181 n (by omega) h1181
  by_cases h1182 : n ≤ 96587
  · exact blk1182 n (by omega) h1182
  by_cases h1183 : n ≤ 96737
  · exact blk1183 n (by omega) h1183
  by_cases h1184 : n ≤ 96797
  · exact blk1184 n (by omega) h1184
  by_cases h1185 : n ≤ 96821
  · exact blk1185 n (by omega) h1185
  by_cases h1186 : n ≤ 97001
  · exact blk1186 n (by omega) h1186
  by_cases h1187 : n ≤ 97157
  · exact blk1187 n (by omega) h1187
  by_cases h1188 : n ≤ 97169
  · exact blk1188 n (by omega) h1188
  by_cases h1189 : n ≤ 97301
  · exact blk1189 n (by omega) h1189
  by_cases h1190 : n ≤ 97367
  · exact blk1190 n (by omega) h1190
  by_cases h1191 : n ≤ 97379
  · exact blk1191 n (by omega) h1191
  by_cases h1192 : n ≤ 97499
  · exact blk1192 n (by omega) h1192
  by_cases h1193 : n ≤ 97547
  · exact blk1193 n (by omega) h1193
  by_cases h1194 : n ≤ 97577
  · exact blk1194 n (by omega) h1194
  by_cases h1195 : n ≤ 97607
  · exact blk1195 n (by omega) h1195
  by_cases h1196 : n ≤ 97649
  · exact blk1196 n (by omega) h1196
  by_cases h1197 : n ≤ 97787
  · exact blk1197 n (by omega) h1197
  by_cases h1198 : n ≤ 97841
  · exact blk1198 n (by omega) h1198
  exact blk1199 n (by omega) (by omega)

private lemma seg30 : ∀ n : ℕ, 48931 ≤ n → n ≤ 100151 →
    ∃ q : ℕ, n ≤ q ∧ q + 2 ≤ 2 * n ∧ q.Prime ∧ (q + 2).Prime := by
  intro n h7 hN
  by_cases h1200 : n ≤ 97859
  · exact blk1200 n (by omega) h1200
  by_cases h1201 : n ≤ 98009
  · exact blk1201 n (by omega) h1201
  by_cases h1202 : n ≤ 98297
  · exact blk1202 n (by omega) h1202
  by_cases h1203 : n ≤ 98321
  · exact blk1203 n (by omega) h1203
  by_cases h1204 : n ≤ 98387
  · exact blk1204 n (by omega) h1204
  by_cases h1205 : n ≤ 98561
  · exact blk1205 n (by omega) h1205
  by_cases h1206 : n ≤ 98639
  · exact blk1206 n (by omega) h1206
  by_cases h1207 : n ≤ 98711
  · exact blk1207 n (by omega) h1207
  by_cases h1208 : n ≤ 98729
  · exact blk1208 n (by omega) h1208
  by_cases h1209 : n ≤ 98807
  · exact blk1209 n (by omega) h1209
  by_cases h1210 : n ≤ 98867
  · exact blk1210 n (by omega) h1210
  by_cases h1211 : n ≤ 98897
  · exact blk1211 n (by omega) h1211
  by_cases h1212 : n ≤ 98909
  · exact blk1212 n (by omega) h1212
  by_cases h1213 : n ≤ 98927
  · exact blk1213 n (by omega) h1213
  by_cases h1214 : n ≤ 99131
  · exact blk1214 n (by omega) h1214
  by_cases h1215 : n ≤ 99137
  · exact blk1215 n (by omega) h1215
  by_cases h1216 : n ≤ 99257
  · exact blk1216 n (by omega) h1216
  by_cases h1217 : n ≤ 99347
  · exact blk1217 n (by omega) h1217
  by_cases h1218 : n ≤ 99527
  · exact blk1218 n (by omega) h1218
  by_cases h1219 : n ≤ 99707
  · exact blk1219 n (by omega) h1219
  by_cases h1220 : n ≤ 99719
  · exact blk1220 n (by omega) h1220
  by_cases h1221 : n ≤ 99989
  · exact blk1221 n (by omega) h1221
  exact blk1222 n (by omega) (by omega)

/-- The even half of the remaining tail. -/
def H1 : Prop := ∀ n : ℕ, 100000 < n → n % 2 = 0 →
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

/-- The odd half of the remaining tail. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → n % 2 = 1 →
    ∃ p : ℕ, n ≤ p ∧ p + 2 ≤ 2 * n ∧ p.Prime ∧ (p + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088018.main := by
  intro heven hodd n hn
  by_cases h : n ≤ 100000
  · by_cases s0 : n ≤ 1229
    · exact seg0 n (by omega) s0
    by_cases s1 : n ≤ 2999
    · exact seg1 n (by omega) s1
    by_cases s2 : n ≤ 4721
    · exact seg2 n (by omega) s2
    by_cases s3 : n ≤ 6959
    · exact seg3 n (by omega) s3
    by_cases s4 : n ≤ 9719
    · exact seg4 n (by omega) s4
    by_cases s5 : n ≤ 12377
    · exact seg5 n (by omega) s5
    by_cases s6 : n ≤ 15737
    · exact seg6 n (by omega) s6
    by_cases s7 : n ≤ 18287
    · exact seg7 n (by omega) s7
    by_cases s8 : n ≤ 21317
    · exact seg8 n (by omega) s8
    by_cases s9 : n ≤ 23909
    · exact seg9 n (by omega) s9
    by_cases s10 : n ≤ 27737
    · exact seg10 n (by omega) s10
    by_cases s11 : n ≤ 31181
    · exact seg11 n (by omega) s11
    by_cases s12 : n ≤ 33809
    · exact seg12 n (by omega) s12
    by_cases s13 : n ≤ 37307
    · exact seg13 n (by omega) s13
    by_cases s14 : n ≤ 41201
    · exact seg14 n (by omega) s14
    by_cases s15 : n ≤ 44531
    · exact seg15 n (by omega) s15
    by_cases s16 : n ≤ 48677
    · exact seg16 n (by omega) s16
    by_cases s17 : n ≤ 51437
    · exact seg17 n (by omega) s17
    by_cases s18 : n ≤ 55631
    · exact seg18 n (by omega) s18
    by_cases s19 : n ≤ 59021
    · exact seg19 n (by omega) s19
    by_cases s20 : n ≤ 63599
    · exact seg20 n (by omega) s20
    by_cases s21 : n ≤ 67577
    · exact seg21 n (by omega) s21
    by_cases s22 : n ≤ 71261
    · exact seg22 n (by omega) s22
    by_cases s23 : n ≤ 75389
    · exact seg23 n (by omega) s23
    by_cases s24 : n ≤ 79691
    · exact seg24 n (by omega) s24
    by_cases s25 : n ≤ 82727
    · exact seg25 n (by omega) s25
    by_cases s26 : n ≤ 86531
    · exact seg26 n (by omega) s26
    by_cases s27 : n ≤ 90437
    · exact seg27 n (by omega) s27
    by_cases s28 : n ≤ 94109
    · exact seg28 n (by omega) s28
    by_cases s29 : n ≤ 97847
    · exact seg29 n (by omega) s29
    by_cases s30 : n ≤ 100151
    · exact seg30 n (by omega) s30
    · omega
  · by_cases hp : n % 2 = 0
    · exact heven n (by omega) hp
    · exact hodd n (by omega) (by omega)

end OMA.R_oeis_a088018_R2
