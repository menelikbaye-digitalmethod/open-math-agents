import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2
import Mathlib

/-!
Reduction `Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R5` of `Erdos396.erdos_396.R1.H2.R3.H2.R2.H2`:
1. Certifies all twelve known open OEIS A375077 witnesses `5 ≤ k ≤ 16` (`n` from `3,648,841` up to
   `20,021,368,432,952,099`, extending `R1.H1`'s `k ≤ 4` bound by 12 values of `k`; witness values
   credit Ralf Stephan, Chai Wah Wu, Max Alekseyev, Sharvil Kesarwani, and Justin Dehorty,
   OEIS A375077 / `jdehorty/erdos396`, MIT).
2. Proves the exact Kummer–Legendre carry identities, the Small Prime Barrier cofactor equivalence
   (Justin Dehorty, `jdehorty/erdos396`, MIT), the exact odd-prime half-digit characterization of
   carry-free cofactors, automatic carry on `n - i < p^2 ≤ 2 * (n - i)`, `√(2(n - i))`-smoothness
   necessity, the no-fixed-progression obstruction (`@dongbei-vb` #377017), and automatic small-
   and medium-prime satisfaction along `n(t) = M_k * t - 1`.
3. Proves unconditionally via Mertens' First Theorem (`∑_{y < p ≤ y^2} 1/p ≤ C_M`) and independent
   base-`p` high-digit Chernoff bounds over dyadic logarithmic shells (building on `@olefirenque`
   #428028 and `@davidNbreslauer` #396589–#396639) that for every `k ≥ 17` and `ε > 0`, choosing
   `D ≥ 1` sufficiently large forces `< ε * T` exceptions in `t ∈ Icc 1 T` across ALL primes
   `2k < p` with `p^D ≤ T` as well as all squarefull large prime hits `T < p^D` with `p^2 ∣ n - i`.
4. Reduces the remaining `k ≥ 17` problem cleanly into two genuinely orthogonal analytic hypotheses:
   - `H1`: positive asymptotic lower density for simultaneous `√(2(n - i))`-smoothness along
     `n(t) = M_k * t - 1`.
   - `H2`: conditional positive survival proportion (uniform in `D ≥ 1`) on that smooth set across
     single-multiplicity polynomial-band prime divisors `T < p^D` with `p^2 ≤ n(t) - i`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R5

open Finset Filter
open scoped BigOperators Classical


private lemma carries_ge_of_sorted_list {p M V : ℕ} (L : List ℕ)
    (hV : V ≤ L.length) (hpair : L.Pairwise (· < ·))
    (hall : ∀ j ∈ L, 1 ≤ j ∧ j < 2 * M + 1 ∧ p ^ j ≤ 2 * (M % p ^ j)) :
    V ≤ ((Finset.Ico 1 (2 * M + 1)).filter (fun j => p ^ j ≤ 2 * (M % p ^ j))).card := by
  classical
  have hnodup : L.Nodup := hpair.imp ne_of_lt
  have hsub : L.toFinset ⊆ (Finset.Ico 1 (2 * M + 1)).filter (fun j => p ^ j ≤ 2 * (M % p ^ j)) := by
    intro j hj
    rcases hall j (List.mem_toFinset.mp hj) with ⟨h1, h2, h3⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩
  calc V ≤ L.length := hV
    _ = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ _ := Finset.card_le_card hsub

private lemma padicValNat_le_of_mod_ne_zero {p m e : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hmod : m % p ^ (e + 1) ≠ 0) : padicValNat p m ≤ e := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! hgt
  have hdvd : p ^ (e + 1) ∣ m :=
    (padicValNat_dvd_iff_le hm).mpr (Nat.succ_le_of_lt hgt)
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private lemma list_prod_prime_pow_pos (L : List (ℕ × ℕ))
    (hprime : ∀ pv ∈ L, pv.1.Prime ∧ 0 < pv.2) :
    0 < (L.map (fun pv => pv.1 ^ pv.2)).prod := by
  induction L with
  | nil => simp
  | cons b bs ihb =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime b List.mem_cons_self).1.pos _)
      (ihb fun pv hpv => hprime pv (List.mem_cons_of_mem _ hpv))

private lemma mem_factors_of_prod_eq {m : ℕ} (L : List (ℕ × ℕ))
    (hpair : (L.map Prod.fst).Pairwise (· < ·))
    (hprime : ∀ pv ∈ L, pv.1.Prime ∧ 0 < pv.2)
    (hprod : (L.map (fun pv => pv.1 ^ pv.2)).prod = m)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ m) :
    ∃ pv ∈ L, p = pv.1 ∧ padicValNat p m = pv.2 := by
  induction L generalizing m with
  | nil =>
    simp only [List.map_nil, List.prod_nil] at hprod
    subst hprod
    exact False.elim (hp.not_dvd_one hdvd)
  | cons hd tl ih =>
    rcases hd with ⟨q, v⟩
    simp only [List.map_cons, List.pairwise_cons] at hpair
    rcases hpair with ⟨hq_lt, htl_pair⟩
    have hq_pr : q.Prime := (hprime (q, v) List.mem_cons_self).1
    have hv_pos : 0 < v := (hprime (q, v) List.mem_cons_self).2
    have htl_pr : ∀ pv ∈ tl, pv.1.Prime ∧ 0 < pv.2 :=
      fun pv hpv => hprime pv (List.mem_cons_of_mem _ hpv)
    let R : ℕ := (tl.map (fun pv => pv.1 ^ pv.2)).prod
    have hR_pos : 0 < R := list_prod_prime_pow_pos tl htl_pr
    have hm_eq : q ^ v * R = m := by simpa [R] using hprod
    have hq_ndvd_R : ¬ q ∣ R := by
      intro hdiv
      dsimp [R] at hdiv
      have hex : ∀ L' : List (ℕ × ℕ),
          (∀ pv ∈ L', pv.1.Prime ∧ q < pv.1) →
          ¬ q ∣ (L'.map (fun pv => pv.1 ^ pv.2)).prod := by
        intro L'
        induction L' with
        | nil => simp [hq_pr.not_dvd_one]
        | cons a as ihas =>
          intro hall_lt hdiv_cons
          simp only [List.map_cons, List.prod_cons] at hdiv_cons
          rcases hq_pr.dvd_mul.mp hdiv_cons with hd1 | hd2
          · have hqa : q ∣ a.1 := hq_pr.dvd_of_dvd_pow hd1
            have heq := (Nat.prime_dvd_prime_iff_eq hq_pr (hall_lt a List.mem_cons_self).1).mp hqa
            have hlt := (hall_lt a List.mem_cons_self).2
            omega
          · exact ihas (fun pv hpv => hall_lt pv (List.mem_cons_of_mem _ hpv)) hd2
      exact hex tl (fun pv hpv => ⟨(htl_pr pv hpv).1, hq_lt pv.1 (List.mem_map_of_mem hpv)⟩) hdiv
    by_cases hpq : p = q
    · subst hpq
      refine ⟨(p, v), List.mem_cons_self, rfl, ?_⟩
      have : Fact p.Prime := ⟨hp⟩
      rw [← hm_eq, padicValNat.mul (pow_ne_zero v hp.ne_zero) hR_pos.ne',
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hq_ndvd_R, add_zero]
    · have hcop : Nat.Coprime p (q ^ v) :=
        (hp.coprime_iff_not_dvd.mpr fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp h)).pow_right v
      rw [← hm_eq] at hdvd
      have hdvd_R : p ∣ R := hcop.dvd_of_dvd_mul_left hdvd
      obtain ⟨pv, hpv_tl, rfl, hval_R⟩ := ih htl_pair htl_pr rfl hdvd_R
      refine ⟨pv, List.mem_cons_of_mem _ hpv_tl, rfl, ?_⟩
      have : Fact pv.1.Prime := ⟨hp⟩
      have hpv_ndvd_qv : ¬ pv.1 ∣ q ^ v :=
        fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow h))
      rw [← hm_eq, padicValNat.mul (pow_ne_zero v hq_pr.ne_zero) hR_pos.ne',
        padicValNat.eq_zero_of_not_dvd hpv_ndvd_qv, zero_add, hval_R]

private lemma prime_le_16_cases {p : ℕ} (hp : p.Prime) (hle : p ≤ 16) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have hp2 := hp.two_le
  interval_cases p <;> · (try norm_num at hp); (try omega)

-- Cached primality proofs for all 328 distinct prime factors across 5 ≤ k ≤ 16
private lemma pr_2 : Nat.Prime 2 := by norm_num
private lemma pr_3 : Nat.Prime 3 := by norm_num
private lemma pr_5 : Nat.Prime 5 := by norm_num
private lemma pr_7 : Nat.Prime 7 := by norm_num
private lemma pr_11 : Nat.Prime 11 := by norm_num
private lemma pr_13 : Nat.Prime 13 := by norm_num
private lemma pr_17 : Nat.Prime 17 := by norm_num
private lemma pr_19 : Nat.Prime 19 := by norm_num
private lemma pr_23 : Nat.Prime 23 := by norm_num
private lemma pr_29 : Nat.Prime 29 := by norm_num
private lemma pr_31 : Nat.Prime 31 := by norm_num
private lemma pr_37 : Nat.Prime 37 := by norm_num
private lemma pr_41 : Nat.Prime 41 := by norm_num
private lemma pr_43 : Nat.Prime 43 := by norm_num
private lemma pr_47 : Nat.Prime 47 := by norm_num
private lemma pr_53 : Nat.Prime 53 := by norm_num
private lemma pr_59 : Nat.Prime 59 := by norm_num
private lemma pr_61 : Nat.Prime 61 := by norm_num
private lemma pr_67 : Nat.Prime 67 := by norm_num
private lemma pr_71 : Nat.Prime 71 := by norm_num
private lemma pr_73 : Nat.Prime 73 := by norm_num
private lemma pr_79 : Nat.Prime 79 := by norm_num
private lemma pr_83 : Nat.Prime 83 := by norm_num
private lemma pr_89 : Nat.Prime 89 := by norm_num
private lemma pr_97 : Nat.Prime 97 := by norm_num
private lemma pr_101 : Nat.Prime 101 := by norm_num
private lemma pr_103 : Nat.Prime 103 := by norm_num
private lemma pr_107 : Nat.Prime 107 := by norm_num
private lemma pr_109 : Nat.Prime 109 := by norm_num
private lemma pr_113 : Nat.Prime 113 := by norm_num
private lemma pr_127 : Nat.Prime 127 := by norm_num
private lemma pr_131 : Nat.Prime 131 := by norm_num
private lemma pr_137 : Nat.Prime 137 := by norm_num
private lemma pr_149 : Nat.Prime 149 := by norm_num
private lemma pr_151 : Nat.Prime 151 := by norm_num
private lemma pr_157 : Nat.Prime 157 := by norm_num
private lemma pr_163 : Nat.Prime 163 := by norm_num
private lemma pr_167 : Nat.Prime 167 := by norm_num
private lemma pr_179 : Nat.Prime 179 := by norm_num
private lemma pr_181 : Nat.Prime 181 := by norm_num
private lemma pr_191 : Nat.Prime 191 := by norm_num
private lemma pr_197 : Nat.Prime 197 := by norm_num
private lemma pr_199 : Nat.Prime 199 := by norm_num
private lemma pr_223 : Nat.Prime 223 := by norm_num
private lemma pr_229 : Nat.Prime 229 := by norm_num
private lemma pr_233 : Nat.Prime 233 := by norm_num
private lemma pr_241 : Nat.Prime 241 := by norm_num
private lemma pr_277 : Nat.Prime 277 := by norm_num
private lemma pr_281 : Nat.Prime 281 := by norm_num
private lemma pr_283 : Nat.Prime 283 := by norm_num
private lemma pr_293 : Nat.Prime 293 := by norm_num
private lemma pr_307 : Nat.Prime 307 := by norm_num
private lemma pr_311 : Nat.Prime 311 := by norm_num
private lemma pr_313 : Nat.Prime 313 := by norm_num
private lemma pr_331 : Nat.Prime 331 := by norm_num
private lemma pr_347 : Nat.Prime 347 := by norm_num
private lemma pr_353 : Nat.Prime 353 := by norm_num
private lemma pr_367 : Nat.Prime 367 := by norm_num
private lemma pr_379 : Nat.Prime 379 := by norm_num
private lemma pr_383 : Nat.Prime 383 := by norm_num
private lemma pr_389 : Nat.Prime 389 := by norm_num
private lemma pr_409 : Nat.Prime 409 := by norm_num
private lemma pr_433 : Nat.Prime 433 := by norm_num
private lemma pr_439 : Nat.Prime 439 := by norm_num
private lemma pr_449 : Nat.Prime 449 := by norm_num
private lemma pr_467 : Nat.Prime 467 := by norm_num
private lemma pr_491 : Nat.Prime 491 := by norm_num
private lemma pr_499 : Nat.Prime 499 := by norm_num
private lemma pr_503 : Nat.Prime 503 := by norm_num
private lemma pr_509 : Nat.Prime 509 := by norm_num
private lemma pr_541 : Nat.Prime 541 := by norm_num
private lemma pr_547 : Nat.Prime 547 := by norm_num
private lemma pr_557 : Nat.Prime 557 := by norm_num
private lemma pr_563 : Nat.Prime 563 := by norm_num
private lemma pr_569 : Nat.Prime 569 := by norm_num
private lemma pr_571 : Nat.Prime 571 := by norm_num
private lemma pr_599 : Nat.Prime 599 := by norm_num
private lemma pr_601 : Nat.Prime 601 := by norm_num
private lemma pr_631 : Nat.Prime 631 := by norm_num
private lemma pr_653 : Nat.Prime 653 := by norm_num
private lemma pr_673 : Nat.Prime 673 := by norm_num
private lemma pr_677 : Nat.Prime 677 := by norm_num
private lemma pr_691 : Nat.Prime 691 := by norm_num
private lemma pr_701 : Nat.Prime 701 := by norm_num
private lemma pr_709 : Nat.Prime 709 := by norm_num
private lemma pr_727 : Nat.Prime 727 := by norm_num
private lemma pr_733 : Nat.Prime 733 := by norm_num
private lemma pr_743 : Nat.Prime 743 := by norm_num
private lemma pr_751 : Nat.Prime 751 := by norm_num
private lemma pr_761 : Nat.Prime 761 := by norm_num
private lemma pr_811 : Nat.Prime 811 := by norm_num
private lemma pr_857 : Nat.Prime 857 := by norm_num
private lemma pr_859 : Nat.Prime 859 := by norm_num
private lemma pr_929 : Nat.Prime 929 := by norm_num
private lemma pr_937 : Nat.Prime 937 := by norm_num
private lemma pr_997 : Nat.Prime 997 := by norm_num
private lemma pr_1039 : Nat.Prime 1039 := by norm_num
private lemma pr_1093 : Nat.Prime 1093 := by norm_num
private lemma pr_1117 : Nat.Prime 1117 := by norm_num
private lemma pr_1171 : Nat.Prime 1171 := by norm_num
private lemma pr_1187 : Nat.Prime 1187 := by norm_num
private lemma pr_1217 : Nat.Prime 1217 := by norm_num
private lemma pr_1223 : Nat.Prime 1223 := by norm_num
private lemma pr_1229 : Nat.Prime 1229 := by norm_num
private lemma pr_1249 : Nat.Prime 1249 := by norm_num
private lemma pr_1279 : Nat.Prime 1279 := by norm_num
private lemma pr_1319 : Nat.Prime 1319 := by norm_num
private lemma pr_1361 : Nat.Prime 1361 := by norm_num
private lemma pr_1427 : Nat.Prime 1427 := by norm_num
private lemma pr_1453 : Nat.Prime 1453 := by norm_num
private lemma pr_1487 : Nat.Prime 1487 := by norm_num
private lemma pr_1583 : Nat.Prime 1583 := by norm_num
private lemma pr_1597 : Nat.Prime 1597 := by norm_num
private lemma pr_1657 : Nat.Prime 1657 := by norm_num
private lemma pr_1669 : Nat.Prime 1669 := by norm_num
private lemma pr_1693 : Nat.Prime 1693 := by norm_num
private lemma pr_1733 : Nat.Prime 1733 := by norm_num
private lemma pr_1741 : Nat.Prime 1741 := by norm_num
private lemma pr_1747 : Nat.Prime 1747 := by norm_num
private lemma pr_1759 : Nat.Prime 1759 := by norm_num
private lemma pr_1831 : Nat.Prime 1831 := by norm_num
private lemma pr_1861 : Nat.Prime 1861 := by norm_num
private lemma pr_1873 : Nat.Prime 1873 := by norm_num
private lemma pr_1933 : Nat.Prime 1933 := by norm_num
private lemma pr_1949 : Nat.Prime 1949 := by norm_num
private lemma pr_1951 : Nat.Prime 1951 := by norm_num
private lemma pr_2339 : Nat.Prime 2339 := by norm_num
private lemma pr_2351 : Nat.Prime 2351 := by norm_num
private lemma pr_2371 : Nat.Prime 2371 := by norm_num
private lemma pr_2383 : Nat.Prime 2383 := by norm_num
private lemma pr_2399 : Nat.Prime 2399 := by norm_num
private lemma pr_2477 : Nat.Prime 2477 := by norm_num
private lemma pr_2531 : Nat.Prime 2531 := by norm_num
private lemma pr_2539 : Nat.Prime 2539 := by norm_num
private lemma pr_2543 : Nat.Prime 2543 := by norm_num
private lemma pr_2557 : Nat.Prime 2557 := by norm_num
private lemma pr_2707 : Nat.Prime 2707 := by norm_num
private lemma pr_2731 : Nat.Prime 2731 := by norm_num
private lemma pr_2741 : Nat.Prime 2741 := by norm_num
private lemma pr_2953 : Nat.Prime 2953 := by norm_num
private lemma pr_3121 : Nat.Prime 3121 := by norm_num
private lemma pr_3203 : Nat.Prime 3203 := by norm_num
private lemma pr_3209 : Nat.Prime 3209 := by norm_num
private lemma pr_3259 : Nat.Prime 3259 := by norm_num
private lemma pr_3343 : Nat.Prime 3343 := by norm_num
private lemma pr_3449 : Nat.Prime 3449 := by norm_num
private lemma pr_3557 : Nat.Prime 3557 := by norm_num
private lemma pr_3677 : Nat.Prime 3677 := by norm_num
private lemma pr_3779 : Nat.Prime 3779 := by norm_num
private lemma pr_3919 : Nat.Prime 3919 := by norm_num
private lemma pr_3967 : Nat.Prime 3967 := by norm_num
private lemma pr_4127 : Nat.Prime 4127 := by norm_num
private lemma pr_4451 : Nat.Prime 4451 := by norm_num
private lemma pr_4973 : Nat.Prime 4973 := by norm_num
private lemma pr_5081 : Nat.Prime 5081 := by norm_num
private lemma pr_5113 : Nat.Prime 5113 := by norm_num
private lemma pr_5273 : Nat.Prime 5273 := by norm_num
private lemma pr_5279 : Nat.Prime 5279 := by norm_num
private lemma pr_5417 : Nat.Prime 5417 := by norm_num
private lemma pr_6047 : Nat.Prime 6047 := by norm_num
private lemma pr_6197 : Nat.Prime 6197 := by norm_num
private lemma pr_6247 : Nat.Prime 6247 := by norm_num
private lemma pr_6703 : Nat.Prime 6703 := by norm_num
private lemma pr_6997 : Nat.Prime 6997 := by norm_num
private lemma pr_7603 : Nat.Prime 7603 := by norm_num
private lemma pr_7927 : Nat.Prime 7927 := by norm_num
private lemma pr_8209 : Nat.Prime 8209 := by norm_num
private lemma pr_8297 : Nat.Prime 8297 := by norm_num
private lemma pr_8447 : Nat.Prime 8447 := by norm_num
private lemma pr_8521 : Nat.Prime 8521 := by norm_num
private lemma pr_8663 : Nat.Prime 8663 := by norm_num
private lemma pr_8929 : Nat.Prime 8929 := by norm_num
private lemma pr_9199 : Nat.Prime 9199 := by norm_num
private lemma pr_9697 : Nat.Prime 9697 := by norm_num
private lemma pr_9749 : Nat.Prime 9749 := by norm_num
private lemma pr_10597 : Nat.Prime 10597 := by norm_num
private lemma pr_10663 : Nat.Prime 10663 := by norm_num
private lemma pr_11833 : Nat.Prime 11833 := by norm_num
private lemma pr_12433 : Nat.Prime 12433 := by norm_num
private lemma pr_13037 : Nat.Prime 13037 := by norm_num
private lemma pr_13127 : Nat.Prime 13127 := by norm_num
private lemma pr_13241 : Nat.Prime 13241 := by norm_num
private lemma pr_13613 : Nat.Prime 13613 := by norm_num
private lemma pr_13697 : Nat.Prime 13697 := by norm_num
private lemma pr_14083 : Nat.Prime 14083 := by norm_num
private lemma pr_15013 : Nat.Prime 15013 := by norm_num
private lemma pr_16253 : Nat.Prime 16253 := by norm_num
private lemma pr_17789 : Nat.Prime 17789 := by norm_num
private lemma pr_17959 : Nat.Prime 17959 := by norm_num
private lemma pr_18217 : Nat.Prime 18217 := by norm_num
private lemma pr_18839 : Nat.Prime 18839 := by norm_num
private lemma pr_19079 : Nat.Prime 19079 := by norm_num
private lemma pr_19417 : Nat.Prime 19417 := by norm_num
private lemma pr_19433 : Nat.Prime 19433 := by norm_num
private lemma pr_19457 : Nat.Prime 19457 := by norm_num
private lemma pr_19727 : Nat.Prime 19727 := by norm_num
private lemma pr_20593 : Nat.Prime 20593 := by norm_num
private lemma pr_21283 : Nat.Prime 21283 := by norm_num
private lemma pr_21589 : Nat.Prime 21589 := by norm_num
private lemma pr_22637 : Nat.Prime 22637 := by norm_num
private lemma pr_23059 : Nat.Prime 23059 := by norm_num
private lemma pr_23159 : Nat.Prime 23159 := by norm_num
private lemma pr_23669 : Nat.Prime 23669 := by norm_num
private lemma pr_23677 : Nat.Prime 23677 := by norm_num
private lemma pr_24421 : Nat.Prime 24421 := by norm_num
private lemma pr_25073 : Nat.Prime 25073 := by norm_num
private lemma pr_25247 : Nat.Prime 25247 := by norm_num
private lemma pr_25643 : Nat.Prime 25643 := by norm_num
private lemma pr_26297 : Nat.Prime 26297 := by norm_num
private lemma pr_28559 : Nat.Prime 28559 := by norm_num
private lemma pr_29017 : Nat.Prime 29017 := by norm_num
private lemma pr_30757 : Nat.Prime 30757 := by norm_num
private lemma pr_32189 : Nat.Prime 32189 := by norm_num
private lemma pr_34259 : Nat.Prime 34259 := by norm_num
private lemma pr_34421 : Nat.Prime 34421 := by norm_num
private lemma pr_35027 : Nat.Prime 35027 := by norm_num
private lemma pr_35099 : Nat.Prime 35099 := by norm_num
private lemma pr_35461 : Nat.Prime 35461 := by norm_num
private lemma pr_40423 : Nat.Prime 40423 := by norm_num
private lemma pr_42397 : Nat.Prime 42397 := by norm_num
private lemma pr_42979 : Nat.Prime 42979 := by norm_num
private lemma pr_44293 : Nat.Prime 44293 := by norm_num
private lemma pr_49463 : Nat.Prime 49463 := by norm_num
private lemma pr_50551 : Nat.Prime 50551 := by norm_num
private lemma pr_51241 : Nat.Prime 51241 := by norm_num
private lemma pr_51941 : Nat.Prime 51941 := by norm_num
private lemma pr_54001 : Nat.Prime 54001 := by norm_num
private lemma pr_61667 : Nat.Prime 61667 := by norm_num
private lemma pr_66533 : Nat.Prime 66533 := by norm_num
private lemma pr_67411 : Nat.Prime 67411 := by norm_num
private lemma pr_70439 : Nat.Prime 70439 := by norm_num
private lemma pr_73721 : Nat.Prime 73721 := by norm_num
private lemma pr_74507 : Nat.Prime 74507 := by norm_num
private lemma pr_74929 : Nat.Prime 74929 := by norm_num
private lemma pr_75641 : Nat.Prime 75641 := by norm_num
private lemma pr_76963 : Nat.Prime 76963 := by norm_num
private lemma pr_83921 : Nat.Prime 83921 := by norm_num
private lemma pr_91997 : Nat.Prime 91997 := by norm_num
private lemma pr_94351 : Nat.Prime 94351 := by norm_num
private lemma pr_95633 : Nat.Prime 95633 := by norm_num
private lemma pr_97973 : Nat.Prime 97973 := by norm_num
private lemma pr_98669 : Nat.Prime 98669 := by norm_num
private lemma pr_100927 : Nat.Prime 100927 := by norm_num
private lemma pr_101537 : Nat.Prime 101537 := by norm_num
private lemma pr_101833 : Nat.Prime 101833 := by norm_num
private lemma pr_116747 : Nat.Prime 116747 := by norm_num
private lemma pr_116819 : Nat.Prime 116819 := by norm_num
private lemma pr_120851 : Nat.Prime 120851 := by norm_num
private lemma pr_122041 : Nat.Prime 122041 := by norm_num
private lemma pr_129529 : Nat.Prime 129529 := by norm_num
private lemma pr_129539 : Nat.Prime 129539 := by norm_num
private lemma pr_138863 : Nat.Prime 138863 := by norm_num
private lemma pr_141917 : Nat.Prime 141917 := by norm_num
private lemma pr_146581 : Nat.Prime 146581 := by norm_num
private lemma pr_148429 : Nat.Prime 148429 := by norm_num
private lemma pr_152909 : Nat.Prime 152909 := by norm_num
private lemma pr_163027 : Nat.Prime 163027 := by norm_num
private lemma pr_163789 : Nat.Prime 163789 := by norm_num
private lemma pr_171559 : Nat.Prime 171559 := by norm_num
private lemma pr_182107 : Nat.Prime 182107 := by norm_num
private lemma pr_212923 : Nat.Prime 212923 := by norm_num
private lemma pr_233837 : Nat.Prime 233837 := by norm_num
private lemma pr_264071 : Nat.Prime 264071 := by norm_num
private lemma pr_264827 : Nat.Prime 264827 := by norm_num
private lemma pr_272971 : Nat.Prime 272971 := by norm_num
private lemma pr_276343 : Nat.Prime 276343 := by norm_num
private lemma pr_283211 : Nat.Prime 283211 := by norm_num
private lemma pr_286553 : Nat.Prime 286553 := by norm_num
private lemma pr_288199 : Nat.Prime 288199 := by norm_num
private lemma pr_295541 : Nat.Prime 295541 := by norm_num
private lemma pr_304301 : Nat.Prime 304301 := by norm_num
private lemma pr_324497 : Nat.Prime 324497 := by norm_num
private lemma pr_339613 : Nat.Prime 339613 := by norm_num
private lemma pr_342359 : Nat.Prime 342359 := by norm_num
private lemma pr_369191 : Nat.Prime 369191 := by norm_num
private lemma pr_393727 : Nat.Prime 393727 := by norm_num
private lemma pr_408049 : Nat.Prime 408049 := by norm_num
private lemma pr_419591 : Nat.Prime 419591 := by norm_num
private lemma pr_433229 : Nat.Prime 433229 := by norm_num
private lemma pr_481847 : Nat.Prime 481847 := by norm_num
private lemma pr_497701 : Nat.Prime 497701 := by norm_num
private lemma pr_506047 : Nat.Prime 506047 := by norm_num
private lemma pr_530711 : Nat.Prime 530711 := by norm_num
private lemma pr_735341 : Nat.Prime 735341 := by norm_num
private lemma pr_735431 : Nat.Prime 735431 := by norm_num
private lemma pr_801019 : Nat.Prime 801019 := by norm_num
private lemma pr_883483 : Nat.Prime 883483 := by norm_num
private lemma pr_965317 : Nat.Prime 965317 := by norm_num
private lemma pr_986729 : Nat.Prime 986729 := by norm_num
private lemma pr_1175767 : Nat.Prime 1175767 := by norm_num
private lemma pr_1214047 : Nat.Prime 1214047 := by norm_num
private lemma pr_1323997 : Nat.Prime 1323997 := by norm_num
private lemma pr_1335371 : Nat.Prime 1335371 := by norm_num
private lemma pr_1384619 : Nat.Prime 1384619 := by norm_num
private lemma pr_1515571 : Nat.Prime 1515571 := by norm_num
private lemma pr_1547719 : Nat.Prime 1547719 := by norm_num
private lemma pr_1748239 : Nat.Prime 1748239 := by norm_num
private lemma pr_1802797 : Nat.Prime 1802797 := by norm_num
private lemma pr_1953233 : Nat.Prime 1953233 := by norm_num
private lemma pr_2189563 : Nat.Prime 2189563 := by norm_num
private lemma pr_2268403 : Nat.Prime 2268403 := by norm_num
private lemma pr_2484379 : Nat.Prime 2484379 := by norm_num
private lemma pr_3144157 : Nat.Prime 3144157 := by norm_num
private lemma pr_3151543 : Nat.Prime 3151543 := by norm_num
private lemma pr_3427561 : Nat.Prime 3427561 := by norm_num
private lemma pr_3959303 : Nat.Prime 3959303 := by norm_num
private lemma pr_4437427 : Nat.Prime 4437427 := by norm_num
private lemma pr_5293999 : Nat.Prime 5293999 := by norm_num
private lemma pr_5478881 : Nat.Prime 5478881 := by norm_num
private lemma pr_5674507 : Nat.Prime 5674507 := by norm_num
private lemma pr_5805413 : Nat.Prime 5805413 := by norm_num
private lemma pr_7643663 : Nat.Prime 7643663 := by norm_num
private lemma pr_7978757 : Nat.Prime 7978757 := by norm_num
private lemma pr_9834217 : Nat.Prime 9834217 := by norm_num
private lemma pr_11522971 : Nat.Prime 11522971 := by norm_num
private lemma pr_16614043 : Nat.Prime 16614043 := by norm_num
private lemma pr_18334271 : Nat.Prime 18334271 := by norm_num
private lemma pr_18943153 : Nat.Prime 18943153 := by norm_num
private lemma pr_19070189 : Nat.Prime 19070189 := by norm_num
private lemma pr_20283077 : Nat.Prime 20283077 := by norm_num
private lemma pr_22699949 : Nat.Prime 22699949 := by norm_num
private lemma pr_28476247 : Nat.Prime 28476247 := by norm_num
private lemma pr_43049581 : Nat.Prime 43049581 := by norm_num
private lemma pr_53494739 : Nat.Prime 53494739 := by norm_num
private lemma pr_53967973 : Nat.Prime 53967973 := by norm_num
private lemma pr_55992527 : Nat.Prime 55992527 := by norm_num
private lemma pr_111998779 : Nat.Prime 111998779 := by norm_num
private lemma pr_171687979 : Nat.Prime 171687979 := by norm_num

private lemma witness_k5 : ∃ n : ℕ, 5 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 5 → ∑ i ∈ Finset.range (5 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 5 < p → p ≤ 2 * 5 → ∀ i : ℕ, i ≤ 5 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 5 < p → ∀ i : ℕ, i ≤ 5 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨3648841, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (5 + 1), padicValNat 2 (3648841 - i) ≤ 6 := by
        have hv0 : padicValNat 2 (3648841 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (3648841 - 1) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (3648841 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (3648841 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (3648841 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (3648841 - 5) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 4, 7, 9, 11, 12] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (5 + 1), padicValNat 3 (3648841 - i) ≤ 2 := by
        have hv0 : padicValNat 3 (3648841 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (3648841 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (3648841 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (3648841 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (3648841 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (3648841 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 5] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (5 + 1), padicValNat 5 (3648841 - i) ≤ 1 := by
        have hv0 : padicValNat 5 (3648841 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (3648841 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (3648841 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (3648841 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (3648841 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (3648841 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · omega
    · omega
    · omega
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 7 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl
    · have hi_eq : i = 0 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 7 (3648841 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(7, 1), (383, 1), (1361, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_383, by norm_num⟩; exact ⟨pr_1361, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (3648841 - 0) / 383 ^ 1 = 9527 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 0) / 1361 ^ 1 = 2681 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 3), (3, 1), (5, 1), (13, 1), (2339, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_2339, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (3648841 - 1) / 13 ^ 1 = 280680 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 1) / 2339 ^ 1 = 1560 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(1427, 1), (2557, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_1427, by norm_num⟩; exact ⟨pr_2557, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (3648841 - 2) / 1427 ^ 1 = 2557 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 2) / 2557 ^ 1 = 1427 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (29, 1), (53, 1), (1187, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_29, by norm_num⟩; exact ⟨pr_53, by norm_num⟩; exact ⟨pr_1187, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (3648841 - 3) / 29 ^ 1 = 125822 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 3) / 53 ^ 1 = 68846 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 3) / 1187 ^ 1 = 3074 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (61, 1), (127, 1), (157, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_61, by norm_num⟩; exact ⟨pr_127, by norm_num⟩; exact ⟨pr_157, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (3648841 - 4) / 61 ^ 1 = 59817 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 4) / 127 ^ 1 = 28731 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 4) / 157 ^ 1 = 23241 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (19, 1), (41, 1), (1171, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_41, by norm_num⟩; exact ⟨pr_1171, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (3648841 - 5) / 19 ^ 1 = 192044 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 5) / 41 ^ 1 = 88996 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (3648841 - 5) / 1171 ^ 1 = 3116 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k6 : ∃ n : ℕ, 6 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 6 → ∑ i ∈ Finset.range (6 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 6 < p → p ≤ 2 * 6 → ∀ i : ℕ, i ≤ 6 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 6 < p → ∀ i : ℕ, i ≤ 6 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨7979090, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (6 + 1), padicValNat 2 (7979090 - i) ≤ 8 := by
        have hv0 : padicValNat 2 (7979090 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (7979090 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (7979090 - 2) ≤ 4 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (7979090 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (7979090 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (7979090 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (7979090 - 6) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 5, 7, 15, 16, 17, 20, 21] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (6 + 1), padicValNat 3 (7979090 - i) ≤ 3 := by
        have hv0 : padicValNat 3 (7979090 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (7979090 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (7979090 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (7979090 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (7979090 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (7979090 - 5) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (7979090 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (6 + 1), padicValNat 5 (7979090 - i) ≤ 2 := by
        have hv0 : padicValNat 5 (7979090 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (7979090 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (7979090 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (7979090 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (7979090 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (7979090 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (7979090 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · omega
    · omega
    · omega
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 7 ∨ p = 11 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl
    · have hi_eq : i = 0 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 7 (7979090 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · interval_cases i <;> omega
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (5, 1), (7, 1), (31, 1), (3677, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_31, by norm_num⟩; exact ⟨pr_3677, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (7979090 - 0) / 31 ^ 1 = 257390 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 0) / 3677 ^ 1 = 2170 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(29, 1), (503, 1), (547, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_29, by norm_num⟩; exact ⟨pr_503, by norm_num⟩; exact ⟨pr_547, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (7979090 - 1) / 29 ^ 1 = 275141 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 1) / 503 ^ 1 = 15863 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 1) / 547 ^ 1 = 14587 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 4), (3, 1), (13, 1), (19, 1), (673, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_673, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (7979090 - 2) / 13 ^ 1 = 613776 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 2) / 19 ^ 1 = 419952 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 2) / 673 ^ 1 = 11856 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(37, 1), (379, 1), (569, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_37, by norm_num⟩; exact ⟨pr_379, by norm_num⟩; exact ⟨pr_569, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (7979090 - 3) / 37 ^ 1 = 215651 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 3) / 379 ^ 1 = 21053 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 3) / 569 ^ 1 = 14023 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (17, 1), (331, 1), (709, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_331, by norm_num⟩; exact ⟨pr_709, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (7979090 - 4) / 17 ^ 1 = 469358 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 4) / 331 ^ 1 = 24106 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 4) / 709 ^ 1 = 11254 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 2), (5, 1), (233, 1), (761, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_233, by norm_num⟩; exact ⟨pr_761, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (7979090 - 5) / 233 ^ 1 = 34245 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 5) / 761 ^ 1 = 10485 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (509, 1), (3919, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_509, by norm_num⟩; exact ⟨pr_3919, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (7979090 - 6) / 509 ^ 1 = 15676 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (7979090 - 6) / 3919 ^ 1 = 2036 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k7 : ∃ n : ℕ, 7 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 7 → ∑ i ∈ Finset.range (7 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 7 < p → p ≤ 2 * 7 → ∀ i : ℕ, i ≤ 7 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 7 < p → ∀ i : ℕ, i ≤ 7 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨101130029, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (7 + 1), padicValNat 2 (101130029 - i) ≤ 7 := by
        have hv0 : padicValNat 2 (101130029 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (101130029 - 1) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (101130029 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (101130029 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (101130029 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (101130029 - 5) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (101130029 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (101130029 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 3, 4, 6, 9, 10, 11] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (7 + 1), padicValNat 3 (101130029 - i) ≤ 2 := by
        have hv0 : padicValNat 3 (101130029 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (101130029 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (101130029 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (101130029 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (101130029 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (101130029 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (101130029 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (101130029 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (7 + 1), padicValNat 5 (101130029 - i) ≤ 2 := by
        have hv0 : padicValNat 5 (101130029 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (101130029 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (101130029 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (101130029 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (101130029 - 4) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (101130029 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (101130029 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (101130029 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 5] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (7 + 1), padicValNat 7 (101130029 - i) ≤ 3 := by
        have hv0 : padicValNat 7 (101130029 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (101130029 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (101130029 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (101130029 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (101130029 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (101130029 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (101130029 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (101130029 - 7) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [3, 4, 6] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> norm_num))
    · omega
    · omega
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 11 ∨ p = 13 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl
    · have hi_eq : i = 0 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 11 (101130029 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [5] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 0 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 13 (101130029 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(7, 1), (11, 1), (13, 1), (31, 1), (3259, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_31, by norm_num⟩; exact ⟨pr_3259, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (101130029 - 0) / 31 ^ 1 = 3262259 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 0) / 3259 ^ 1 = 31031 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (37, 1), (113, 1), (6047, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_37, by norm_num⟩; exact ⟨pr_113, by norm_num⟩; exact ⟨pr_6047, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (101130029 - 1) / 37 ^ 1 = 2733244 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 1) / 113 ^ 1 = 894956 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 1) / 6047 ^ 1 = 16724 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (19, 1), (347, 1), (5113, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_347, by norm_num⟩; exact ⟨pr_5113, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (101130029 - 2) / 19 ^ 1 = 5322633 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 2) / 347 ^ 1 = 291441 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 2) / 5113 ^ 1 = 19779 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (41, 1), (1039, 1), (1187, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_41, by norm_num⟩; exact ⟨pr_1039, by norm_num⟩; exact ⟨pr_1187, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (101130029 - 3) / 41 ^ 1 = 2466586 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 3) / 1039 ^ 1 = 97334 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 3) / 1187 ^ 1 = 85198 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(5, 2), (17, 1), (149, 1), (1597, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_149, by norm_num⟩; exact ⟨pr_1597, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (101130029 - 4) / 17 ^ 1 = 5948825 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 4) / 149 ^ 1 = 678725 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 4) / 1597 ^ 1 = 63325 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 3), (3, 1), (1657, 1), (2543, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_1657, by norm_num⟩; exact ⟨pr_2543, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (101130029 - 5) / 1657 ^ 1 = 61032 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 5) / 2543 ^ 1 = 39768 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(43, 1), (167, 1), (14083, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_43, by norm_num⟩; exact ⟨pr_167, by norm_num⟩; exact ⟨pr_14083, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (101130029 - 6) / 43 ^ 1 = 2351861 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 6) / 167 ^ 1 = 605569 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 6) / 14083 ^ 1 = 7181 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (7, 2), (83, 1), (12433, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_83, by norm_num⟩; exact ⟨pr_12433, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (101130029 - 7) / 83 ^ 1 = 1218434 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (101130029 - 7) / 12433 ^ 1 = 8134 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k8 : ∃ n : ℕ, 8 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 8 → ∑ i ∈ Finset.range (8 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 8 < p → p ≤ 2 * 8 → ∀ i : ℕ, i ≤ 8 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 8 < p → ∀ i : ℕ, i ≤ 8 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨339949252, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (8 + 1), padicValNat 2 (339949252 - i) ≤ 12 := by
        have hv0 : padicValNat 2 (339949252 - 0) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (339949252 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (339949252 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (339949252 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (339949252 - 4) ≤ 6 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (339949252 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (339949252 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (339949252 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (339949252 - 8) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [3, 7, 8, 10, 11, 13, 14, 17, 18, 23, 27, 29] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (8 + 1), padicValNat 3 (339949252 - i) ≤ 5 := by
        have hv0 : padicValNat 3 (339949252 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (339949252 - 1) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (339949252 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (339949252 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (339949252 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (339949252 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (339949252 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (339949252 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (339949252 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [6, 7, 8, 12, 15] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (8 + 1), padicValNat 5 (339949252 - i) ≤ 4 := by
        have hv0 : padicValNat 5 (339949252 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (339949252 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (339949252 - 2) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (339949252 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (339949252 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (339949252 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (339949252 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (339949252 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (339949252 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [4, 5, 6, 10] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (8 + 1), padicValNat 7 (339949252 - i) ≤ 1 := by
        have hv0 : padicValNat 7 (339949252 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (339949252 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (339949252 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (339949252 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (339949252 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (339949252 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (339949252 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (339949252 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (339949252 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · omega
    · omega
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 11 ∨ p = 13 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl
    · have hi_eq : i = 5 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 11 (339949252 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 6 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 13 (339949252 - 6) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [4, 5] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (29, 1), (541, 1), (5417, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_29, by norm_num⟩; exact ⟨pr_541, by norm_num⟩; exact ⟨pr_5417, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (339949252 - 0) / 29 ^ 1 = 11722388 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 0) / 541 ^ 1 = 628372 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 0) / 5417 ^ 1 = 62756 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 3), (491, 1), (25643, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_491, by norm_num⟩; exact ⟨pr_25643, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (339949252 - 1) / 491 ^ 1 = 692361 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 1) / 25643 ^ 1 = 13257 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (5, 3), (859, 1), (1583, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_859, by norm_num⟩; exact ⟨pr_1583, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (339949252 - 2) / 859 ^ 1 = 395750 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 2) / 1583 ^ 1 = 214750 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(191, 1), (701, 1), (2539, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_191, by norm_num⟩; exact ⟨pr_701, by norm_num⟩; exact ⟨pr_2539, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (339949252 - 3) / 191 ^ 1 = 1779839 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 3) / 701 ^ 1 = 484949 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 3) / 2539 ^ 1 = 133891 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 6), (3, 1), (743, 1), (2383, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_743, by norm_num⟩; exact ⟨pr_2383, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (339949252 - 4) / 743 ^ 1 = 457536 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 4) / 2383 ^ 1 = 142656 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(11, 1), (73, 1), (331, 1), (1279, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_73, by norm_num⟩; exact ⟨pr_331, by norm_num⟩; exact ⟨pr_1279, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (339949252 - 5) / 73 ^ 1 = 4656839 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 5) / 331 ^ 1 = 1027037 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 5) / 1279 ^ 1 = 265793 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (7, 1), (13, 2), (23, 1), (6247, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_23, by norm_num⟩; exact ⟨pr_6247, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (339949252 - 6) / 23 ^ 1 = 14780402 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 6) / 6247 ^ 1 = 54418 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (5, 1), (41, 1), (79, 1), (6997, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_41, by norm_num⟩; exact ⟨pr_79, by norm_num⟩; exact ⟨pr_6997, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (339949252 - 7) / 41 ^ 1 = 8291445 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 7) / 79 ^ 1 = 4303155 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 7) / 6997 ^ 1 = 48585 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (4127, 1), (20593, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_4127, by norm_num⟩; exact ⟨pr_20593, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (339949252 - 8) / 4127 ^ 1 = 82372 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (339949252 - 8) / 20593 ^ 1 = 16508 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k9 : ∃ n : ℕ, 9 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 9 → ∑ i ∈ Finset.range (9 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 9 < p → p ≤ 2 * 9 → ∀ i : ℕ, i ≤ 9 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 9 < p → ∀ i : ℕ, i ≤ 9 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨1019547844, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (9 + 1), padicValNat 2 (1019547844 - i) ≤ 12 := by
        have hv0 : padicValNat 2 (1019547844 - 0) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (1019547844 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (1019547844 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (1019547844 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (1019547844 - 4) ≤ 6 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (1019547844 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (1019547844 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (1019547844 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (1019547844 - 8) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv9 : padicValNat 2 (1019547844 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [3, 7, 8, 13, 17, 19, 23, 24, 27, 28, 29, 30] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (9 + 1), padicValNat 3 (1019547844 - i) ≤ 5 := by
        have hv0 : padicValNat 3 (1019547844 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (1019547844 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (1019547844 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (1019547844 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (1019547844 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (1019547844 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (1019547844 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (1019547844 - 7) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (1019547844 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv9 : padicValNat 3 (1019547844 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 6, 7, 16, 17] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (9 + 1), padicValNat 5 (1019547844 - i) ≤ 2 := by
        have hv0 : padicValNat 5 (1019547844 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (1019547844 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (1019547844 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (1019547844 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (1019547844 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (1019547844 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (1019547844 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (1019547844 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (1019547844 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv9 : padicValNat 5 (1019547844 - 9) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (9 + 1), padicValNat 7 (1019547844 - i) ≤ 2 := by
        have hv0 : padicValNat 7 (1019547844 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (1019547844 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (1019547844 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (1019547844 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (1019547844 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (1019547844 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (1019547844 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (1019547844 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (1019547844 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv9 : padicValNat 7 (1019547844 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · omega
    · omega
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 11 ∨ p = 13 ∨ p = 17 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl | rfl
    · have hi_eq : i = 7 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 11 (1019547844 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 3 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 13 (1019547844 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · interval_cases i <;> omega
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (7, 1), (67, 1), (199, 1), (2731, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_67, by norm_num⟩; exact ⟨pr_199, by norm_num⟩; exact ⟨pr_2731, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (1019547844 - 0) / 67 ^ 1 = 15217132 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 0) / 199 ^ 1 = 5123356 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 0) / 2731 ^ 1 = 373324 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (15013, 1), (22637, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_15013, by norm_num⟩; exact ⟨pr_22637, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1019547844 - 1) / 15013 ^ 1 = 67911 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 1) / 22637 ^ 1 = 45039 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (179, 1), (1039, 1), (2741, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_179, by norm_num⟩; exact ⟨pr_1039, by norm_num⟩; exact ⟨pr_2741, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1019547844 - 2) / 179 ^ 1 = 5695798 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 2) / 1039 ^ 1 = 981278 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 2) / 2741 ^ 1 = 371962 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(13, 1), (23, 1), (181, 1), (18839, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_23, by norm_num⟩; exact ⟨pr_181, by norm_num⟩; exact ⟨pr_18839, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1019547844 - 3) / 23 ^ 1 = 44328167 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 3) / 181 ^ 1 = 5632861 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 3) / 18839 ^ 1 = 54119 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 6), (3, 1), (5, 1), (31, 1), (34259, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_31, by norm_num⟩; exact ⟨pr_34259, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (1019547844 - 4) / 31 ^ 1 = 32888640 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 4) / 34259 ^ 1 = 29760 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(37, 1), (61, 1), (557, 1), (811, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_37, by norm_num⟩; exact ⟨pr_61, by norm_num⟩; exact ⟨pr_557, by norm_num⟩; exact ⟨pr_811, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (1019547844 - 5) / 37 ^ 1 = 27555347 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 5) / 61 ^ 1 = 16713899 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 5) / 557 ^ 1 = 1830427 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 5) / 811 ^ 1 = 1257149 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (29, 1), (409, 1), (42979, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_29, by norm_num⟩; exact ⟨pr_409, by norm_num⟩; exact ⟨pr_42979, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1019547844 - 6) / 29 ^ 1 = 35156822 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 6) / 409 ^ 1 = 2492782 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 6) / 42979 ^ 1 = 23722 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 3), (7, 1), (11, 1), (653, 1), (751, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_653, by norm_num⟩; exact ⟨pr_751, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (1019547844 - 7) / 653 ^ 1 = 1561329 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 7) / 751 ^ 1 = 1357587 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (13127, 1), (19417, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_13127, by norm_num⟩; exact ⟨pr_19417, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1019547844 - 8) / 13127 ^ 1 = 77668 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 8) / 19417 ^ 1 = 52508 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(5, 1), (137, 1), (1217, 1), (1223, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_137, by norm_num⟩; exact ⟨pr_1217, by norm_num⟩; exact ⟨pr_1223, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1019547844 - 9) / 137 ^ 1 = 7441955 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 9) / 1217 ^ 1 = 837755 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1019547844 - 9) / 1223 ^ 1 = 833645 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k10 : ∃ n : ℕ, 10 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 10 → ∑ i ∈ Finset.range (10 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 10 < p → p ≤ 2 * 10 → ∀ i : ℕ, i ≤ 10 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 10 < p → ∀ i : ℕ, i ≤ 10 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨17609764994, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (10 + 1), padicValNat 2 (17609764994 - i) ≤ 15 := by
        have hv0 : padicValNat 2 (17609764994 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (17609764994 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (17609764994 - 2) ≤ 7 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (17609764994 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (17609764994 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (17609764994 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (17609764994 - 6) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (17609764994 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (17609764994 - 8) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv9 : padicValNat 2 (17609764994 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv10 : padicValNat 2 (17609764994 - 10) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 8, 13, 14, 16, 17, 18, 19, 20, 21, 24, 25, 28, 29, 35] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (10 + 1), padicValNat 3 (17609764994 - i) ≤ 6 := by
        have hv0 : padicValNat 3 (17609764994 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (17609764994 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (17609764994 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (17609764994 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (17609764994 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (17609764994 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (17609764994 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (17609764994 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (17609764994 - 8) ≤ 4 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv9 : padicValNat 3 (17609764994 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv10 : padicValNat 3 (17609764994 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2, 5, 7, 9, 10] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (10 + 1), padicValNat 5 (17609764994 - i) ≤ 2 := by
        have hv0 : padicValNat 5 (17609764994 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (17609764994 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (17609764994 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (17609764994 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (17609764994 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (17609764994 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (17609764994 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (17609764994 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (17609764994 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv9 : padicValNat 5 (17609764994 - 9) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv10 : padicValNat 5 (17609764994 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (10 + 1), padicValNat 7 (17609764994 - i) ≤ 3 := by
        have hv0 : padicValNat 7 (17609764994 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (17609764994 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (17609764994 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (17609764994 - 3) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (17609764994 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (17609764994 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (17609764994 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (17609764994 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (17609764994 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv9 : padicValNat 7 (17609764994 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv10 : padicValNat 7 (17609764994 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [3, 5, 6] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> norm_num))
    · omega
    · omega
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl | rfl | rfl
    · have hi_eq : i = 8 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 11 (17609764994 - 8) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 3 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 13 (17609764994 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 1 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 17 (17609764994 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_17 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 10 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 19 (17609764994 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_19 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (283, 1), (599, 1), (51941, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_283, by norm_num⟩; exact ⟨pr_599, by norm_num⟩; exact ⟨pr_51941, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (17609764994 - 0) / 283 ^ 1 = 62225318 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 0) / 599 ^ 1 = 29398606 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 0) / 51941 ^ 1 = 339034 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(17, 1), (97, 1), (109, 1), (97973, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_97, by norm_num⟩; exact ⟨pr_109, by norm_num⟩; exact ⟨pr_97973, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (17609764994 - 1) / 97 ^ 1 = 181543969 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 1) / 109 ^ 1 = 161557477 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 1) / 97973 ^ 1 = 179741 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 7), (3, 1), (61, 1), (89, 1), (8447, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_61, by norm_num⟩; exact ⟨pr_89, by norm_num⟩; exact ⟨pr_8447, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (17609764994 - 2) / 61 ^ 1 = 288684672 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 2) / 89 ^ 1 = 197862528 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 2) / 8447 ^ 1 = 2084736 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(7, 2), (13, 1), (293, 1), (94351, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_293, by norm_num⟩; exact ⟨pr_94351, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (17609764994 - 3) / 293 ^ 1 = 60101587 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 3) / 94351 ^ 1 = 186641 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (5, 1), (197, 1), (313, 1), (28559, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_197, by norm_num⟩; exact ⟨pr_313, by norm_num⟩; exact ⟨pr_28559, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (17609764994 - 4) / 197 ^ 1 = 89389670 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 4) / 313 ^ 1 = 56261230 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 4) / 28559 ^ 1 = 616610 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (71, 1), (557, 1), (148429, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_71, by norm_num⟩; exact ⟨pr_557, by norm_num⟩; exact ⟨pr_148429, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (17609764994 - 5) / 71 ^ 1 = 248024859 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 5) / 557 ^ 1 = 31615377 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 5) / 148429 ^ 1 = 118641 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (23, 1), (223, 1), (733, 1), (1171, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_23, by norm_num⟩; exact ⟨pr_223, by norm_num⟩; exact ⟨pr_733, by norm_num⟩; exact ⟨pr_1171, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (17609764994 - 6) / 23 ^ 1 = 765641956 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 6) / 223 ^ 1 = 78967556 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 6) / 733 ^ 1 = 24024236 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 6) / 1171 ^ 1 = 15038228 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(59, 1), (3121, 1), (95633, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_59, by norm_num⟩; exact ⟨pr_3121, by norm_num⟩; exact ⟨pr_95633, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (17609764994 - 7) / 59 ^ 1 = 298470593 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 7) / 3121 ^ 1 = 5642347 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 7) / 95633 ^ 1 = 184139 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 4), (11, 1), (307, 1), (32189, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_307, by norm_num⟩; exact ⟨pr_32189, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (17609764994 - 8) / 307 ^ 1 = 57360798 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 8) / 32189 ^ 1 = 547074 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(5, 1), (31, 1), (743, 1), (152909, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_31, by norm_num⟩; exact ⟨pr_743, by norm_num⟩; exact ⟨pr_152909, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (17609764994 - 9) / 31 ^ 1 = 568056935 by norm_num]
        exact carries_ge_of_sorted_list [5] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 9) / 743 ^ 1 = 23700895 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 9) / 152909 ^ 1 = 115165 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 3), (7, 1), (19, 1), (163, 1), (101537, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_163, by norm_num⟩; exact ⟨pr_101537, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (17609764994 - 10) / 163 ^ 1 = 108035368 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (17609764994 - 10) / 101537 ^ 1 = 173432 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k11 : ∃ n : ℕ, 11 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 11 → ∑ i ∈ Finset.range (11 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 11 < p → p ≤ 2 * 11 → ∀ i : ℕ, i ≤ 11 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 11 < p → ∀ i : ℕ, i ≤ 11 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨1070858041585, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (11 + 1), padicValNat 2 (1070858041585 - i) ≤ 12 := by
        have hv0 : padicValNat 2 (1070858041585 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (1070858041585 - 1) ≤ 4 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (1070858041585 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (1070858041585 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (1070858041585 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (1070858041585 - 5) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (1070858041585 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (1070858041585 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (1070858041585 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv9 : padicValNat 2 (1070858041585 - 9) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv10 : padicValNat 2 (1070858041585 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv11 : padicValNat 2 (1070858041585 - 11) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 5, 6, 7, 8, 12, 13, 14, 15, 16, 19, 20] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (11 + 1), padicValNat 3 (1070858041585 - i) ≤ 5 := by
        have hv0 : padicValNat 3 (1070858041585 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (1070858041585 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (1070858041585 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (1070858041585 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (1070858041585 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (1070858041585 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (1070858041585 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (1070858041585 - 7) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (1070858041585 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv9 : padicValNat 3 (1070858041585 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv10 : padicValNat 3 (1070858041585 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv11 : padicValNat 3 (1070858041585 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3, 8, 9, 10] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (11 + 1), padicValNat 5 (1070858041585 - i) ≤ 4 := by
        have hv0 : padicValNat 5 (1070858041585 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (1070858041585 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (1070858041585 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (1070858041585 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (1070858041585 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (1070858041585 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (1070858041585 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (1070858041585 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (1070858041585 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv9 : padicValNat 5 (1070858041585 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv10 : padicValNat 5 (1070858041585 - 10) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv11 : padicValNat 5 (1070858041585 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [3, 4, 6, 7] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (11 + 1), padicValNat 7 (1070858041585 - i) ≤ 2 := by
        have hv0 : padicValNat 7 (1070858041585 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (1070858041585 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (1070858041585 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (1070858041585 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (1070858041585 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (1070858041585 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (1070858041585 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (1070858041585 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (1070858041585 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv9 : padicValNat 7 (1070858041585 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv10 : padicValNat 7 (1070858041585 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv11 : padicValNat 7 (1070858041585 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (11 + 1), padicValNat 11 (1070858041585 - i) ≤ 1 := by
        have hv0 : padicValNat 11 (1070858041585 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv1 : padicValNat 11 (1070858041585 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv2 : padicValNat 11 (1070858041585 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv3 : padicValNat 11 (1070858041585 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv4 : padicValNat 11 (1070858041585 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv5 : padicValNat 11 (1070858041585 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv6 : padicValNat 11 (1070858041585 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv7 : padicValNat 11 (1070858041585 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv8 : padicValNat 11 (1070858041585 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv9 : padicValNat 11 (1070858041585 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv10 : padicValNat 11 (1070858041585 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv11 : padicValNat 11 (1070858041585 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [5] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · omega
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 13 ∨ p = 17 ∨ p = 19 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl | rfl
    · have hi_eq : i = 7 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 13 (1070858041585 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 0 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 17 (1070858041585 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_17 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 2 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 19 (1070858041585 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_19 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(5, 1), (17, 1), (29, 1), (17789, 1), (24421, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_29, by norm_num⟩; exact ⟨pr_17789, by norm_num⟩; exact ⟨pr_24421, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (1070858041585 - 0) / 29 ^ 1 = 36926139365 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 0) / 17789 ^ 1 = 60197765 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 0) / 24421 ^ 1 = 43849885 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 4), (3, 1), (37, 1), (13613, 1), (44293, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_37, by norm_num⟩; exact ⟨pr_13613, by norm_num⟩; exact ⟨pr_44293, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (1070858041585 - 1) / 37 ^ 1 = 28942109232 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 1) / 13613 ^ 1 = 78664368 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 1) / 44293 ^ 1 = 24176688 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(11, 1), (19, 1), (31, 1), (8663, 1), (19079, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_31, by norm_num⟩; exact ⟨pr_8663, by norm_num⟩; exact ⟨pr_19079, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (1070858041585 - 2) / 31 ^ 1 = 34543807793 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 2) / 8663 ^ 1 = 123612841 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 2) / 19079 ^ 1 = 56127577 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (7, 1), (59, 1), (61, 1), (691, 1), (30757, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_59, by norm_num⟩; exact ⟨pr_61, by norm_num⟩; exact ⟨pr_691, by norm_num⟩; exact ⟨pr_30757, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (1070858041585 - 3) / 59 ^ 1 = 18150136298 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 3) / 61 ^ 1 = 17555049862 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 3) / 691 ^ 1 = 1549722202 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 3) / 30757 ^ 1 = 34816726 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (113, 1), (42397, 1), (74507, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_113, by norm_num⟩; exact ⟨pr_42397, by norm_num⟩; exact ⟨pr_74507, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1070858041585 - 4) / 113 ^ 1 = 9476619837 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 4) / 42397 ^ 1 = 25257873 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 4) / 74507 ^ 1 = 14372583 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (5, 1), (233, 1), (433, 1), (530711, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_233, by norm_num⟩; exact ⟨pr_433, by norm_num⟩; exact ⟨pr_530711, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (1070858041585 - 5) / 233 ^ 1 = 4595957260 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 5) / 433 ^ 1 = 2473113260 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 5) / 530711 ^ 1 = 2017780 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(41, 1), (19727, 1), (1323997, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_41, by norm_num⟩; exact ⟨pr_19727, by norm_num⟩; exact ⟨pr_1323997, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (1070858041585 - 6) / 41 ^ 1 = 26118488819 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 6) / 19727 ^ 1 = 54283877 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 6) / 1323997 ^ 1 = 808807 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 2), (13, 1), (23, 1), (149, 1), (1335371, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_23, by norm_num⟩; exact ⟨pr_149, by norm_num⟩; exact ⟨pr_1335371, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (1070858041585 - 7) / 23 ^ 1 = 46559045286 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 7) / 149 ^ 1 = 7186966722 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 7) / 1335371 ^ 1 = 801918 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(53, 1), (131, 1), (7927, 1), (19457, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_53, by norm_num⟩; exact ⟨pr_131, by norm_num⟩; exact ⟨pr_7927, by norm_num⟩; exact ⟨pr_19457, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (1070858041585 - 8) / 53 ^ 1 = 20204868709 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 8) / 131 ^ 1 = 8174488867 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 8) / 7927 ^ 1 = 135089951 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 8) / 19457 ^ 1 = 55037161 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 3), (3779, 1), (3967, 1), (8929, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3779, by norm_num⟩; exact ⟨pr_3967, by norm_num⟩; exact ⟨pr_8929, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1070858041585 - 9) / 3779 ^ 1 = 283370744 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 9) / 3967 ^ 1 = 269941528 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 9) / 8929 ^ 1 = 119930344 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (5, 2), (7, 1), (6703, 1), (304301, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_6703, by norm_num⟩; exact ⟨pr_304301, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (1070858041585 - 10) / 6703 ^ 1 = 159758025 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 10) / 304301 ^ 1 = 3519075 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (937, 1), (1319, 1), (433229, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_937, by norm_num⟩; exact ⟨pr_1319, by norm_num⟩; exact ⟨pr_433229, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (1070858041585 - 11) / 937 ^ 1 = 1142858102 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 11) / 1319 ^ 1 = 811871146 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (1070858041585 - 11) / 433229 ^ 1 = 2471806 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k12 : ∃ n : ℕ, 12 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 12 → ∑ i ∈ Finset.range (12 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 12 < p → p ≤ 2 * 12 → ∀ i : ℕ, i ≤ 12 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 12 < p → ∀ i : ℕ, i ≤ 12 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨5048891644646, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (12 + 1), padicValNat 2 (5048891644646 - i) ≤ 13 := by
        have hv0 : padicValNat 2 (5048891644646 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (5048891644646 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (5048891644646 - 2) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (5048891644646 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (5048891644646 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (5048891644646 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (5048891644646 - 6) ≤ 5 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (5048891644646 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (5048891644646 - 8) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv9 : padicValNat 2 (5048891644646 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv10 : padicValNat 2 (5048891644646 - 10) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv11 : padicValNat 2 (5048891644646 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv12 : padicValNat 2 (5048891644646 - 12) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3, 6, 7, 8, 10, 12, 13, 16, 19, 22, 23, 25] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (12 + 1), padicValNat 3 (5048891644646 - i) ≤ 6 := by
        have hv0 : padicValNat 3 (5048891644646 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (5048891644646 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (5048891644646 - 2) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (5048891644646 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (5048891644646 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (5048891644646 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (5048891644646 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (5048891644646 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (5048891644646 - 8) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv9 : padicValNat 3 (5048891644646 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv10 : padicValNat 3 (5048891644646 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv11 : padicValNat 3 (5048891644646 - 11) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv12 : padicValNat 3 (5048891644646 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 3, 4, 5, 14, 15] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (12 + 1), padicValNat 5 (5048891644646 - i) ≤ 3 := by
        have hv0 : padicValNat 5 (5048891644646 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (5048891644646 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (5048891644646 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (5048891644646 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (5048891644646 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (5048891644646 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (5048891644646 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (5048891644646 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (5048891644646 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv9 : padicValNat 5 (5048891644646 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv10 : padicValNat 5 (5048891644646 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv11 : padicValNat 5 (5048891644646 - 11) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv12 : padicValNat 5 (5048891644646 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 8, 9] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (12 + 1), padicValNat 7 (5048891644646 - i) ≤ 2 := by
        have hv0 : padicValNat 7 (5048891644646 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (5048891644646 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (5048891644646 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (5048891644646 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (5048891644646 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (5048891644646 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (5048891644646 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (5048891644646 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (5048891644646 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv9 : padicValNat 7 (5048891644646 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv10 : padicValNat 7 (5048891644646 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv11 : padicValNat 7 (5048891644646 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv12 : padicValNat 7 (5048891644646 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 6] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (12 + 1), padicValNat 11 (5048891644646 - i) ≤ 1 := by
        have hv0 : padicValNat 11 (5048891644646 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv1 : padicValNat 11 (5048891644646 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv2 : padicValNat 11 (5048891644646 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv3 : padicValNat 11 (5048891644646 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv4 : padicValNat 11 (5048891644646 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv5 : padicValNat 11 (5048891644646 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv6 : padicValNat 11 (5048891644646 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv7 : padicValNat 11 (5048891644646 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv8 : padicValNat 11 (5048891644646 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv9 : padicValNat 11 (5048891644646 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv10 : padicValNat 11 (5048891644646 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv11 : padicValNat 11 (5048891644646 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv12 : padicValNat 11 (5048891644646 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · omega
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl | rfl | rfl
    · have hi_eq : i = 5 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 13 (5048891644646 - 5) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [4, 10] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hi_eq : i = 11 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 17 (5048891644646 - 11) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_17 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · interval_cases i <;> omega
    · have hi_eq : i = 2 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 23 (5048891644646 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_23 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (61, 1), (103, 1), (631, 1), (743, 1), (857, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_61, by norm_num⟩; exact ⟨pr_103, by norm_num⟩; exact ⟨pr_631, by norm_num⟩; exact ⟨pr_743, by norm_num⟩; exact ⟨pr_857, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (5048891644646 - 0) / 61 ^ 1 = 82768715486 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 0) / 103 ^ 1 = 49018365482 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 0) / 631 ^ 1 = 8001413066 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 0) / 743 ^ 1 = 6795278122 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 0) / 857 ^ 1 = 5891355478 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(5, 1), (59, 1), (83, 2), (2484379, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_59, by norm_num⟩; exact ⟨pr_83, by norm_num⟩; exact ⟨pr_2484379, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (5048891644646 - 1) / 59 ^ 1 = 85574434655 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 1) / 83 ^ 2 = 732891805 by norm_num]
        exact carries_ge_of_sorted_list [1, 2] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num)
      · dsimp only
        rw [show (5048891644646 - 1) / 2484379 ^ 1 = 2032255 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (3, 2), (23, 1), (281, 1), (937, 1), (23159, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_23, by norm_num⟩; exact ⟨pr_281, by norm_num⟩; exact ⟨pr_937, by norm_num⟩; exact ⟨pr_23159, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (5048891644646 - 2) / 281 ^ 1 = 17967585924 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 2) / 937 ^ 1 = 5388358212 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 2) / 23159 ^ 1 = 218009916 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(7, 1), (11, 1), (229, 1), (1669, 1), (171559, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_229, by norm_num⟩; exact ⟨pr_1669, by norm_num⟩; exact ⟨pr_171559, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (5048891644646 - 3) / 229 ^ 1 = 22047561767 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 3) / 1669 ^ 1 = 3025099847 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 3) / 171559 ^ 1 = 29429477 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (1229, 1), (1747, 1), (1175767, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_1229, by norm_num⟩; exact ⟨pr_1747, by norm_num⟩; exact ⟨pr_1175767, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (5048891644646 - 4) / 1229 ^ 1 = 4108129898 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 4) / 1747 ^ 1 = 2890035286 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 4) / 1175767 ^ 1 = 4294126 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (13, 2), (98669, 1), (100927, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_98669, by norm_num⟩; exact ⟨pr_100927, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (5048891644646 - 5) / 98669 ^ 1 = 51169989 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 5) / 100927 ^ 1 = 50025183 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 5), (5, 1), (127, 1), (491, 1), (506047, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_127, by norm_num⟩; exact ⟨pr_491, by norm_num⟩; exact ⟨pr_506047, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (5048891644646 - 6) / 127 ^ 1 = 39755052320 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 6) / 491 ^ 1 = 10282875040 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 6) / 506047 ^ 1 = 9977120 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2399, 1), (6197, 1), (339613, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2399, by norm_num⟩; exact ⟨pr_6197, by norm_num⟩; exact ⟨pr_339613, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (5048891644646 - 7) / 2399 ^ 1 = 2104581761 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 7) / 6197 ^ 1 = 814731587 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 7) / 339613 ^ 1 = 14866603 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 1), (3209, 1), (3557, 1), (73721, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_3209, by norm_num⟩; exact ⟨pr_3557, by norm_num⟩; exact ⟨pr_73721, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (5048891644646 - 8) / 3209 ^ 1 = 1573353582 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 8) / 3557 ^ 1 = 1419424134 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 8) / 73721 ^ 1 = 68486478 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(43, 1), (67, 1), (4451, 1), (393727, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_43, by norm_num⟩; exact ⟨pr_67, by norm_num⟩; exact ⟨pr_4451, by norm_num⟩; exact ⟨pr_393727, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (5048891644646 - 9) / 43 ^ 1 = 117416084759 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 9) / 67 ^ 1 = 75356591711 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 9) / 4451 ^ 1 = 1134327487 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 9) / 393727 ^ 1 = 12823331 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (7, 1), (29, 1), (3449, 1), (1802797, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_29, by norm_num⟩; exact ⟨pr_3449, by norm_num⟩; exact ⟨pr_1802797, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (5048891644646 - 10) / 29 ^ 1 = 174099711884 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 10) / 3449 ^ 1 = 1463871164 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 10) / 1802797 ^ 1 = 2800588 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 2), (5, 1), (17, 1), (13697, 1), (481847, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_13697, by norm_num⟩; exact ⟨pr_481847, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (5048891644646 - 11) / 13697 ^ 1 = 368612955 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 11) / 481847 ^ 1 = 10478205 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (801019, 1), (3151543, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_801019, by norm_num⟩; exact ⟨pr_3151543, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (5048891644646 - 12) / 801019 ^ 1 = 6303086 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (5048891644646 - 12) / 3151543 ^ 1 = 1602038 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k13 : ∃ n : ℕ, 13 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 13 → ∑ i ∈ Finset.range (13 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 13 < p → p ≤ 2 * 13 → ∀ i : ℕ, i ≤ 13 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 13 < p → ∀ i : ℕ, i ≤ 13 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨18253129921842, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (13 + 1), padicValNat 2 (18253129921842 - i) ≤ 13 := by
        have hv0 : padicValNat 2 (18253129921842 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (18253129921842 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (18253129921842 - 2) ≤ 4 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (18253129921842 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (18253129921842 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (18253129921842 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (18253129921842 - 6) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (18253129921842 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (18253129921842 - 8) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv9 : padicValNat 2 (18253129921842 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv10 : padicValNat 2 (18253129921842 - 10) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv11 : padicValNat 2 (18253129921842 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv12 : padicValNat 2 (18253129921842 - 12) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv13 : padicValNat 2 (18253129921842 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 5, 6, 9, 11, 13, 14, 17, 18, 21, 23, 25, 26] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (13 + 1), padicValNat 3 (18253129921842 - i) ≤ 8 := by
        have hv0 : padicValNat 3 (18253129921842 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (18253129921842 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (18253129921842 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (18253129921842 - 3) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (18253129921842 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (18253129921842 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (18253129921842 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (18253129921842 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (18253129921842 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv9 : padicValNat 3 (18253129921842 - 9) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv10 : padicValNat 3 (18253129921842 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv11 : padicValNat 3 (18253129921842 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv12 : padicValNat 3 (18253129921842 - 12) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv13 : padicValNat 3 (18253129921842 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [4, 11, 16, 17, 18, 19, 20, 21] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (13 + 1), padicValNat 5 (18253129921842 - i) ≤ 3 := by
        have hv0 : padicValNat 5 (18253129921842 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (18253129921842 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (18253129921842 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (18253129921842 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (18253129921842 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (18253129921842 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (18253129921842 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (18253129921842 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (18253129921842 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv9 : padicValNat 5 (18253129921842 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv10 : padicValNat 5 (18253129921842 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv11 : padicValNat 5 (18253129921842 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv12 : padicValNat 5 (18253129921842 - 12) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv13 : padicValNat 5 (18253129921842 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3, 4] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (13 + 1), padicValNat 7 (18253129921842 - i) ≤ 2 := by
        have hv0 : padicValNat 7 (18253129921842 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (18253129921842 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (18253129921842 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (18253129921842 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (18253129921842 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (18253129921842 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (18253129921842 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (18253129921842 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (18253129921842 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv9 : padicValNat 7 (18253129921842 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv10 : padicValNat 7 (18253129921842 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv11 : padicValNat 7 (18253129921842 - 11) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv12 : padicValNat 7 (18253129921842 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv13 : padicValNat 7 (18253129921842 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (13 + 1), padicValNat 11 (18253129921842 - i) ≤ 2 := by
        have hv0 : padicValNat 11 (18253129921842 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv1 : padicValNat 11 (18253129921842 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv2 : padicValNat 11 (18253129921842 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv3 : padicValNat 11 (18253129921842 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv4 : padicValNat 11 (18253129921842 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv5 : padicValNat 11 (18253129921842 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv6 : padicValNat 11 (18253129921842 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv7 : padicValNat 11 (18253129921842 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv8 : padicValNat 11 (18253129921842 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv9 : padicValNat 11 (18253129921842 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv10 : padicValNat 11 (18253129921842 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv11 : padicValNat 11 (18253129921842 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv12 : padicValNat 11 (18253129921842 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv13 : padicValNat 11 (18253129921842 - 13) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 4] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (13 + 1), padicValNat 13 (18253129921842 - i) ≤ 2 := by
        have hv0 : padicValNat 13 (18253129921842 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv1 : padicValNat 13 (18253129921842 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv2 : padicValNat 13 (18253129921842 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv3 : padicValNat 13 (18253129921842 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv4 : padicValNat 13 (18253129921842 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv5 : padicValNat 13 (18253129921842 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv6 : padicValNat 13 (18253129921842 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv7 : padicValNat 13 (18253129921842 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv8 : padicValNat 13 (18253129921842 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv9 : padicValNat 13 (18253129921842 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv10 : padicValNat 13 (18253129921842 - 10) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv11 : padicValNat 13 (18253129921842 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv12 : padicValNat 13 (18253129921842 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv13 : padicValNat 13 (18253129921842 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 17 ∨ p = 19 ∨ p = 23 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl | rfl
    · have hi_eq : i = 4 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 17 (18253129921842 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_17 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 0 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 19 (18253129921842 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_19 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [5] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · interval_cases i <;> omega
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 1), (19, 1), (83, 1), (11833, 1), (163027, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_83, by norm_num⟩; exact ⟨pr_11833, by norm_num⟩; exact ⟨pr_163027, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (18253129921842 - 0) / 83 ^ 1 = 219917227974 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 0) / 11833 ^ 1 = 1542561474 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 0) / 163027 ^ 1 = 111963846 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3144157, 1), (5805413, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3144157, by norm_num⟩; exact ⟨pr_5805413, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (18253129921842 - 1) / 3144157 ^ 1 = 5805413 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 1) / 5805413 ^ 1 = 3144157 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 4), (5, 1), (11, 1), (31, 1), (23059, 1), (29017, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_31, by norm_num⟩; exact ⟨pr_23059, by norm_num⟩; exact ⟨pr_29017, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (18253129921842 - 2) / 31 ^ 1 = 588810642640 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 2) / 23059 ^ 1 = 791583760 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 2) / 29017 ^ 1 = 629049520 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 3), (59, 1), (3343, 1), (3427561, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_59, by norm_num⟩; exact ⟨pr_3343, by norm_num⟩; exact ⟨pr_3427561, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (18253129921842 - 3) / 59 ^ 1 = 309375083421 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 3) / 3343 ^ 1 = 5460104673 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 3) / 3427561 ^ 1 = 5325399 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (7, 1), (17, 1), (35027, 1), (2189563, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_35027, by norm_num⟩; exact ⟨pr_2189563, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (18253129921842 - 4) / 35027 ^ 1 = 521115994 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 4) / 2189563 ^ 1 = 8336426 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(1831, 1), (76963, 1), (129529, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_1831, by norm_num⟩; exact ⟨pr_76963, by norm_num⟩; exact ⟨pr_129529, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (18253129921842 - 5) / 1831 ^ 1 = 9968940427 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 5) / 76963 ^ 1 = 237167599 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 5) / 129529 ^ 1 = 140919253 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (3, 1), (199, 1), (18217, 1), (419591, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_199, by norm_num⟩; exact ⟨pr_18217, by norm_num⟩; exact ⟨pr_419591, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (18253129921842 - 6) / 199 ^ 1 = 91724270964 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 6) / 18217 ^ 1 = 1001983308 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 6) / 419591 ^ 1 = 43502196 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(5, 1), (1759, 1), (7603, 1), (272971, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_1759, by norm_num⟩; exact ⟨pr_7603, by norm_num⟩; exact ⟨pr_272971, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (18253129921842 - 7) / 1759 ^ 1 = 10376992565 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 7) / 7603 ^ 1 = 2400779945 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 7) / 272971 ^ 1 = 66868385 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (47, 1), (264071, 1), (735341, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_47, by norm_num⟩; exact ⟨pr_264071, by norm_num⟩; exact ⟨pr_735341, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (18253129921842 - 8) / 47 ^ 1 = 388364466422 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 8) / 264071 ^ 1 = 69122054 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 8) / 735341 ^ 1 = 24822674 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (43, 1), (146581, 1), (965317, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_43, by norm_num⟩; exact ⟨pr_146581, by norm_num⟩; exact ⟨pr_965317, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (18253129921842 - 9) / 43 ^ 1 = 424491393531 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 9) / 146581 ^ 1 = 124525893 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 9) / 965317 ^ 1 = 18908949 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 3), (13, 2), (101, 1), (1453, 1), (91997, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_101, by norm_num⟩; exact ⟨pr_1453, by norm_num⟩; exact ⟨pr_91997, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (18253129921842 - 10) / 101 ^ 1 = 180724058632 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 10) / 1453 ^ 1 = 12562374344 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 10) / 91997 ^ 1 = 198410056 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(7, 1), (2477, 1), (21283, 1), (49463, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_2477, by norm_num⟩; exact ⟨pr_21283, by norm_num⟩; exact ⟨pr_49463, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (18253129921842 - 11) / 2477 ^ 1 = 7369047203 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 11) / 21283 ^ 1 = 857638957 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 11) / 49463 ^ 1 = 369025937 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 2), (5, 1), (103, 1), (347, 1), (5674507, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_103, by norm_num⟩; exact ⟨pr_347, by norm_num⟩; exact ⟨pr_5674507, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (18253129921842 - 12) / 103 ^ 1 = 177214853610 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 12) / 347 ^ 1 = 52602679890 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 12) / 5674507 ^ 1 = 3216690 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(11, 1), (601, 1), (9749, 1), (283211, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_601, by norm_num⟩; exact ⟨pr_9749, by norm_num⟩; exact ⟨pr_283211, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (18253129921842 - 13) / 601 ^ 1 = 30371264429 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 13) / 9749 ^ 1 = 1872307921 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (18253129921842 - 13) / 283211 ^ 1 = 64450639 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k14 : ∃ n : ℕ, 14 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 14 → ∑ i ∈ Finset.range (14 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 14 < p → p ≤ 2 * 14 → ∀ i : ℕ, i ≤ 14 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 14 < p → ∀ i : ℕ, i ≤ 14 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨359503904702190, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (14 + 1), padicValNat 2 (359503904702190 - i) ≤ 16 := by
        have hv0 : padicValNat 2 (359503904702190 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (359503904702190 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (359503904702190 - 2) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (359503904702190 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (359503904702190 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (359503904702190 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (359503904702190 - 6) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (359503904702190 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (359503904702190 - 8) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv9 : padicValNat 2 (359503904702190 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv10 : padicValNat 2 (359503904702190 - 10) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv11 : padicValNat 2 (359503904702190 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv12 : padicValNat 2 (359503904702190 - 12) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv13 : padicValNat 2 (359503904702190 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv14 : padicValNat 2 (359503904702190 - 14) ≤ 5 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 20, 24, 26] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (14 + 1), padicValNat 3 (359503904702190 - i) ≤ 11 := by
        have hv0 : padicValNat 3 (359503904702190 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (359503904702190 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (359503904702190 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (359503904702190 - 3) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (359503904702190 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (359503904702190 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (359503904702190 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (359503904702190 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (359503904702190 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv9 : padicValNat 3 (359503904702190 - 9) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv10 : padicValNat 3 (359503904702190 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv11 : padicValNat 3 (359503904702190 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv12 : padicValNat 3 (359503904702190 - 12) ≤ 6 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv13 : padicValNat 3 (359503904702190 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv14 : padicValNat 3 (359503904702190 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [9, 10, 11, 12, 14, 16, 20, 23, 24, 28, 30] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (14 + 1), padicValNat 5 (359503904702190 - i) ≤ 3 := by
        have hv0 : padicValNat 5 (359503904702190 - 0) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (359503904702190 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (359503904702190 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (359503904702190 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (359503904702190 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (359503904702190 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (359503904702190 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (359503904702190 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (359503904702190 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv9 : padicValNat 5 (359503904702190 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv10 : padicValNat 5 (359503904702190 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv11 : padicValNat 5 (359503904702190 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv12 : padicValNat 5 (359503904702190 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv13 : padicValNat 5 (359503904702190 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv14 : padicValNat 5 (359503904702190 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3, 4] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (14 + 1), padicValNat 7 (359503904702190 - i) ≤ 2 := by
        have hv0 : padicValNat 7 (359503904702190 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (359503904702190 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (359503904702190 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (359503904702190 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (359503904702190 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (359503904702190 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (359503904702190 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (359503904702190 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (359503904702190 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv9 : padicValNat 7 (359503904702190 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv10 : padicValNat 7 (359503904702190 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv11 : padicValNat 7 (359503904702190 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv12 : padicValNat 7 (359503904702190 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv13 : padicValNat 7 (359503904702190 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv14 : padicValNat 7 (359503904702190 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [3, 4] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (14 + 1), padicValNat 11 (359503904702190 - i) ≤ 1 := by
        have hv0 : padicValNat 11 (359503904702190 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv1 : padicValNat 11 (359503904702190 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv2 : padicValNat 11 (359503904702190 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv3 : padicValNat 11 (359503904702190 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv4 : padicValNat 11 (359503904702190 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv5 : padicValNat 11 (359503904702190 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv6 : padicValNat 11 (359503904702190 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv7 : padicValNat 11 (359503904702190 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv8 : padicValNat 11 (359503904702190 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv9 : padicValNat 11 (359503904702190 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv10 : padicValNat 11 (359503904702190 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv11 : padicValNat 11 (359503904702190 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv12 : padicValNat 11 (359503904702190 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv13 : padicValNat 11 (359503904702190 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv14 : padicValNat 11 (359503904702190 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hsum : ∑ i ∈ Finset.range (14 + 1), padicValNat 13 (359503904702190 - i) ≤ 2 := by
        have hv0 : padicValNat 13 (359503904702190 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv1 : padicValNat 13 (359503904702190 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv2 : padicValNat 13 (359503904702190 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv3 : padicValNat 13 (359503904702190 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv4 : padicValNat 13 (359503904702190 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv5 : padicValNat 13 (359503904702190 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv6 : padicValNat 13 (359503904702190 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv7 : padicValNat 13 (359503904702190 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv8 : padicValNat 13 (359503904702190 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv9 : padicValNat 13 (359503904702190 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv10 : padicValNat 13 (359503904702190 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv11 : padicValNat 13 (359503904702190 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv12 : padicValNat 13 (359503904702190 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv13 : padicValNat 13 (359503904702190 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv14 : padicValNat 13 (359503904702190 - 14) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 17 ∨ p = 19 ∨ p = 23 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl | rfl
    · have hi_eq : i = 9 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 17 (359503904702190 - 9) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_17 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 10 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 19 (359503904702190 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_19 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 3 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 23 (359503904702190 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_23 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 1), (5, 1), (197, 1), (5279, 1), (11522971, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_197, by norm_num⟩; exact ⟨pr_5279, by norm_num⟩; exact ⟨pr_11522971, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (359503904702190 - 0) / 197 ^ 1 = 1824892917270 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 0) / 5279 ^ 1 = 68100758610 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 0) / 11522971 ^ 1 = 31198890 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(13, 1), (29, 1), (353, 1), (1951, 1), (1384619, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_29, by norm_num⟩; exact ⟨pr_353, by norm_num⟩; exact ⟨pr_1951, by norm_num⟩; exact ⟨pr_1384619, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (359503904702190 - 1) / 29 ^ 1 = 12396686369041 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 1) / 353 ^ 1 = 1018424659213 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 1) / 1951 ^ 1 = 184266481139 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 1) / 1384619 ^ 1 = 259641031 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (3959303, 1), (22699949, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3959303, by norm_num⟩; exact ⟨pr_22699949, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (359503904702190 - 2) / 3959303 ^ 1 = 90799796 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 2) / 22699949 ^ 1 = 15837212 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 2), (7, 1), (23, 1), (141917, 1), (1748239, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_23, by norm_num⟩; exact ⟨pr_141917, by norm_num⟩; exact ⟨pr_1748239, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (359503904702190 - 3) / 141917 ^ 1 = 2533198311 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 3) / 1748239 ^ 1 = 205637733 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (677, 1), (1487, 1), (2383, 1), (74929, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_677, by norm_num⟩; exact ⟨pr_1487, by norm_num⟩; exact ⟨pr_2383, by norm_num⟩; exact ⟨pr_74929, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (359503904702190 - 4) / 677 ^ 1 = 531024970018 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 4) / 1487 ^ 1 = 241764562678 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 4) / 2383 ^ 1 = 150861898742 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 4) / 74929 ^ 1 = 4797927434 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(5, 1), (383, 1), (35461, 1), (5293999, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_383, by norm_num⟩; exact ⟨pr_35461, by norm_num⟩; exact ⟨pr_5293999, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (359503904702190 - 5) / 383 ^ 1 = 938652492695 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 5) / 35461 ^ 1 = 10138008085 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 5) / 5293999 ^ 1 = 67907815 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 3), (3, 1), (11, 1), (59, 1), (97, 1), (157, 1), (1515571, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_59, by norm_num⟩; exact ⟨pr_97, by norm_num⟩; exact ⟨pr_157, by norm_num⟩; exact ⟨pr_1515571, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (359503904702190 - 6) / 59 ^ 1 = 6093286520376 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 6) / 97 ^ 1 = 3706225821672 by norm_num]
        exact carries_ge_of_sorted_list [5] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 6) / 157 ^ 1 = 2289833787912 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 6) / 1515571 ^ 1 = 237206904 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2351, 1), (67411, 1), (2268403, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2351, by norm_num⟩; exact ⟨pr_67411, by norm_num⟩; exact ⟨pr_2268403, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (359503904702190 - 7) / 2351 ^ 1 = 152915314633 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 7) / 67411 ^ 1 = 5333015453 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 7) / 2268403 ^ 1 = 158483261 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (61, 1), (499, 1), (50551, 1), (116819, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_61, by norm_num⟩; exact ⟨pr_499, by norm_num⟩; exact ⟨pr_50551, by norm_num⟩; exact ⟨pr_116819, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (359503904702190 - 8) / 61 ^ 1 = 5893506634462 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 8) / 499 ^ 1 = 720448706818 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 8) / 50551 ^ 1 = 7111707082 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 8) / 116819 ^ 1 = 3077443778 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (17, 1), (883483, 1), (7978757, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_883483, by norm_num⟩; exact ⟨pr_7978757, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (359503904702190 - 9) / 883483 ^ 1 = 406916607 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 9) / 7978757 ^ 1 = 45057633 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (5, 1), (7, 1), (19, 1), (1933, 1), (2953, 1), (23677, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_1933, by norm_num⟩; exact ⟨pr_2953, by norm_num⟩; exact ⟨pr_23677, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (359503904702190 - 10) / 1933 ^ 1 = 185982361460 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 10) / 2953 ^ 1 = 121741925060 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 10) / 23677 ^ 1 = 15183676340 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(7927, 1), (61667, 1), (735431, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_7927, by norm_num⟩; exact ⟨pr_61667, by norm_num⟩; exact ⟨pr_735431, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (359503904702190 - 11) / 7927 ^ 1 = 45351823477 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 11) / 61667 ^ 1 = 5829761537 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 11) / 735431 ^ 1 = 488834309 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 6), (25073, 1), (9834217, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_25073, by norm_num⟩; exact ⟨pr_9834217, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (359503904702190 - 12) / 25073 ^ 1 = 14338288386 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 12) / 9834217 ^ 1 = 36556434 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(241, 1), (1861, 1), (10597, 1), (75641, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_241, by norm_num⟩; exact ⟨pr_1861, by norm_num⟩; exact ⟨pr_10597, by norm_num⟩; exact ⟨pr_75641, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (359503904702190 - 13) / 241 ^ 1 = 1491717446897 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 13) / 1861 ^ 1 = 193177810157 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 13) / 10597 ^ 1 = 33925064141 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 13) / 75641 ^ 1 = 4752765097 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 5), (13, 1), (67, 1), (571, 1), (859, 1), (26297, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_67, by norm_num⟩; exact ⟨pr_571, by norm_num⟩; exact ⟨pr_859, by norm_num⟩; exact ⟨pr_26297, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (359503904702190 - 14) / 67 ^ 1 = 5365729920928 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 14) / 571 ^ 1 = 629604036256 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 14) / 859 ^ 1 = 418514440864 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (359503904702190 - 14) / 26297 ^ 1 = 13670909408 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k15 : ∃ n : ℕ, 15 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 15 → ∑ i ∈ Finset.range (15 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 15 < p → p ≤ 2 * 15 → ∀ i : ℕ, i ≤ 15 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 15 < p → ∀ i : ℕ, i ≤ 15 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨2394789405254721, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (15 + 1), padicValNat 2 (2394789405254721 - i) ≤ 17 := by
        have hv0 : padicValNat 2 (2394789405254721 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (2394789405254721 - 1) ≤ 6 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (2394789405254721 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (2394789405254721 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (2394789405254721 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (2394789405254721 - 5) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (2394789405254721 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (2394789405254721 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (2394789405254721 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv9 : padicValNat 2 (2394789405254721 - 9) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv10 : padicValNat 2 (2394789405254721 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv11 : padicValNat 2 (2394789405254721 - 11) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv12 : padicValNat 2 (2394789405254721 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv13 : padicValNat 2 (2394789405254721 - 13) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv14 : padicValNat 2 (2394789405254721 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv15 : padicValNat 2 (2394789405254721 - 15) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 7, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 31] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (15 + 1), padicValNat 3 (2394789405254721 - i) ≤ 11 := by
        have hv0 : padicValNat 3 (2394789405254721 - 0) ≤ 5 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (2394789405254721 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (2394789405254721 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (2394789405254721 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (2394789405254721 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (2394789405254721 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (2394789405254721 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (2394789405254721 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (2394789405254721 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv9 : padicValNat 3 (2394789405254721 - 9) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv10 : padicValNat 3 (2394789405254721 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv11 : padicValNat 3 (2394789405254721 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv12 : padicValNat 3 (2394789405254721 - 12) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv13 : padicValNat 3 (2394789405254721 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv14 : padicValNat 3 (2394789405254721 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv15 : padicValNat 3 (2394789405254721 - 15) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [6, 7, 10, 11, 13, 14, 19, 20, 21, 23, 28] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (15 + 1), padicValNat 5 (2394789405254721 - i) ≤ 3 := by
        have hv0 : padicValNat 5 (2394789405254721 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (2394789405254721 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (2394789405254721 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (2394789405254721 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (2394789405254721 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (2394789405254721 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (2394789405254721 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (2394789405254721 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (2394789405254721 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv9 : padicValNat 5 (2394789405254721 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv10 : padicValNat 5 (2394789405254721 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv11 : padicValNat 5 (2394789405254721 - 11) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv12 : padicValNat 5 (2394789405254721 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv13 : padicValNat 5 (2394789405254721 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv14 : padicValNat 5 (2394789405254721 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv15 : padicValNat 5 (2394789405254721 - 15) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3, 4] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (15 + 1), padicValNat 7 (2394789405254721 - i) ≤ 2 := by
        have hv0 : padicValNat 7 (2394789405254721 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (2394789405254721 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (2394789405254721 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (2394789405254721 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (2394789405254721 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (2394789405254721 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (2394789405254721 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (2394789405254721 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (2394789405254721 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv9 : padicValNat 7 (2394789405254721 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv10 : padicValNat 7 (2394789405254721 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv11 : padicValNat 7 (2394789405254721 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv12 : padicValNat 7 (2394789405254721 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv13 : padicValNat 7 (2394789405254721 - 13) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv14 : padicValNat 7 (2394789405254721 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv15 : padicValNat 7 (2394789405254721 - 15) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (15 + 1), padicValNat 11 (2394789405254721 - i) ≤ 2 := by
        have hv0 : padicValNat 11 (2394789405254721 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv1 : padicValNat 11 (2394789405254721 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv2 : padicValNat 11 (2394789405254721 - 2) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv3 : padicValNat 11 (2394789405254721 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv4 : padicValNat 11 (2394789405254721 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv5 : padicValNat 11 (2394789405254721 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv6 : padicValNat 11 (2394789405254721 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv7 : padicValNat 11 (2394789405254721 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv8 : padicValNat 11 (2394789405254721 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv9 : padicValNat 11 (2394789405254721 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv10 : padicValNat 11 (2394789405254721 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv11 : padicValNat 11 (2394789405254721 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv12 : padicValNat 11 (2394789405254721 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv13 : padicValNat 11 (2394789405254721 - 13) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv14 : padicValNat 11 (2394789405254721 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv15 : padicValNat 11 (2394789405254721 - 15) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 5] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (15 + 1), padicValNat 13 (2394789405254721 - i) ≤ 1 := by
        have hv0 : padicValNat 13 (2394789405254721 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv1 : padicValNat 13 (2394789405254721 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv2 : padicValNat 13 (2394789405254721 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv3 : padicValNat 13 (2394789405254721 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv4 : padicValNat 13 (2394789405254721 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv5 : padicValNat 13 (2394789405254721 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv6 : padicValNat 13 (2394789405254721 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv7 : padicValNat 13 (2394789405254721 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv8 : padicValNat 13 (2394789405254721 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv9 : padicValNat 13 (2394789405254721 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv10 : padicValNat 13 (2394789405254721 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv11 : padicValNat 13 (2394789405254721 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv12 : padicValNat 13 (2394789405254721 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv13 : padicValNat 13 (2394789405254721 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv14 : padicValNat 13 (2394789405254721 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv15 : padicValNat 13 (2394789405254721 - 15) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl | rfl | rfl
    · have hi_eq : i = 10 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 17 (2394789405254721 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_17 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 6 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 19 (2394789405254721 - 6) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_19 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · interval_cases i <;> omega
    · have hi_eq : i = 14 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 29 (2394789405254721 - 14) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_29 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 5), (67, 1), (295541, 1), (497701, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_67, by norm_num⟩; exact ⟨pr_295541, by norm_num⟩; exact ⟨pr_497701, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (2394789405254721 - 0) / 67 ^ 1 = 35743125451563 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 0) / 295541 ^ 1 = 8103069981 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 0) / 497701 ^ 1 = 4811703021 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 6), (5, 1), (163, 1), (383, 1), (563, 1), (212923, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_163, by norm_num⟩; exact ⟨pr_383, by norm_num⟩; exact ⟨pr_563, by norm_num⟩; exact ⟨pr_212923, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (2394789405254721 - 1) / 163 ^ 1 = 14691959541440 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 1) / 383 ^ 1 = 6252713851840 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 1) / 563 ^ 1 = 4253622389440 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 1) / 212923 ^ 1 = 11247208640 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(11, 1), (31, 1), (53, 1), (2477, 1), (53494739, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_31, by norm_num⟩; exact ⟨pr_53, by norm_num⟩; exact ⟨pr_2477, by norm_num⟩; exact ⟨pr_53494739, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (2394789405254721 - 2) / 31 ^ 1 = 77251271137249 by norm_num]
        exact carries_ge_of_sorted_list [7] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 2) / 53 ^ 1 = 45184705759523 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 2) / 2477 ^ 1 = 966810417947 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 2) / 53494739 ^ 1 = 44766821 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 1), (25247, 1), (122041, 1), (129539, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_25247, by norm_num⟩; exact ⟨pr_122041, by norm_num⟩; exact ⟨pr_129539, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (2394789405254721 - 3) / 25247 ^ 1 = 94854414594 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 3) / 122041 ^ 1 = 19622826798 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 3) / 129539 ^ 1 = 18487014762 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(9697, 1), (13037, 1), (18943153, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_9697, by norm_num⟩; exact ⟨pr_13037, by norm_num⟩; exact ⟨pr_18943153, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (2394789405254721 - 4) / 9697 ^ 1 = 246961885661 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 4) / 13037 ^ 1 = 183691754641 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 4) / 18943153 ^ 1 = 126419789 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (2371, 1), (13241, 1), (19070189, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_2371, by norm_num⟩; exact ⟨pr_13241, by norm_num⟩; exact ⟨pr_19070189, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (2394789405254721 - 5) / 2371 ^ 1 = 1010033490196 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 5) / 13241 ^ 1 = 180861672476 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 5) / 19070189 ^ 1 = 125577644 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (5, 1), (7, 1), (19, 1), (181, 1), (16253, 1), (408049, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_181, by norm_num⟩; exact ⟨pr_16253, by norm_num⟩; exact ⟨pr_408049, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (2394789405254721 - 6) / 181 ^ 1 = 13230880692015 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 6) / 16253 ^ 1 = 147344453655 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 6) / 408049 ^ 1 = 5868877035 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (13, 1), (1733, 1), (163789, 1), (324497, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_1733, by norm_num⟩; exact ⟨pr_163789, by norm_num⟩; exact ⟨pr_324497, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (2394789405254721 - 7) / 1733 ^ 1 = 1381875017458 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 7) / 163789 ^ 1 = 14621185826 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 7) / 324497 ^ 1 = 7380004762 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(997, 1), (1249, 1), (1949, 1), (986729, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_997, by norm_num⟩; exact ⟨pr_1249, by norm_num⟩; exact ⟨pr_1949, by norm_num⟩; exact ⟨pr_986729, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (2394789405254721 - 8) / 997 ^ 1 = 2401995391429 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 8) / 1249 ^ 1 = 1917365416537 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 8) / 1949 ^ 1 = 1228727247437 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 8) / 986729 ^ 1 = 2426998097 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 3), (3, 2), (1279, 1), (70439, 1), (369191, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_1279, by norm_num⟩; exact ⟨pr_70439, by norm_num⟩; exact ⟨pr_369191, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (2394789405254721 - 9) / 1279 ^ 1 = 1872392029128 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 9) / 70439 ^ 1 = 33998060808 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 9) / 369191 ^ 1 = 6486586632 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(17, 1), (277, 1), (66533, 1), (7643663, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_277, by norm_num⟩; exact ⟨pr_66533, by norm_num⟩; exact ⟨pr_7643663, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (2394789405254721 - 10) / 277 ^ 1 = 8645449116443 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 10) / 66533 ^ 1 = 35994009067 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 10) / 7643663 ^ 1 = 313303897 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (5, 1), (4437427, 1), (53967973, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_4437427, by norm_num⟩; exact ⟨pr_53967973, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (2394789405254721 - 11) / 4437427 ^ 1 = 539679730 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 11) / 53967973 ^ 1 = 44374270 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (37, 1), (233, 1), (701, 1), (1093, 1), (120851, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_37, by norm_num⟩; exact ⟨pr_233, by norm_num⟩; exact ⟨pr_701, by norm_num⟩; exact ⟨pr_1093, by norm_num⟩; exact ⟨pr_120851, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (2394789405254721 - 12) / 37 ^ 1 = 64724037979857 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 12) / 233 ^ 1 = 10278066116973 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 12) / 701 ^ 1 = 3416247368409 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 12) / 1093 ^ 1 = 2191024158513 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 12) / 120851 ^ 1 = 19816049559 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (7, 1), (11, 1), (138863, 1), (55992527, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_138863, by norm_num⟩; exact ⟨pr_55992527, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (2394789405254721 - 13) / 138863 ^ 1 = 17245698316 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 13) / 55992527 ^ 1 = 42769804 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(29, 1), (79, 1), (727, 1), (929, 1), (1547719, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_29, by norm_num⟩; exact ⟨pr_79, by norm_num⟩; exact ⟨pr_727, by norm_num⟩; exact ⟨pr_929, by norm_num⟩; exact ⟨pr_1547719, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (2394789405254721 - 14) / 79 ^ 1 = 30313789939933 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 14) / 727 ^ 1 = 3294070708741 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 14) / 929 ^ 1 = 2577814214483 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 14) / 1547719 ^ 1 = 1547302453 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 1), (21589, 1), (54001, 1), (342359, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_21589, by norm_num⟩; exact ⟨pr_54001, by norm_num⟩; exact ⟨pr_342359, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (2394789405254721 - 15) / 21589 ^ 1 = 110926370154 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 15) / 54001 ^ 1 = 44347130706 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (2394789405254721 - 15) / 342359 ^ 1 = 6994965534 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private lemma witness_k16 : ∃ n : ℕ, 16 < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 16 → ∑ i ∈ Finset.range (16 + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 16 < p → p ≤ 2 * 16 → ∀ i : ℕ, i ≤ 16 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * 16 < p → ∀ i : ℕ, i ≤ 16 → p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  refine ⟨20021368432952099, by norm_num, ?_, ?_, ?_⟩
  · intro p hp hpk
    rcases prime_le_16_cases hp (by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have hsum : ∑ i ∈ Finset.range (16 + 1), padicValNat 2 (20021368432952099 - i) ≤ 16 := by
        have hv0 : padicValNat 2 (20021368432952099 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv1 : padicValNat 2 (20021368432952099 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv2 : padicValNat 2 (20021368432952099 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv3 : padicValNat 2 (20021368432952099 - 3) ≤ 5 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv4 : padicValNat 2 (20021368432952099 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv5 : padicValNat 2 (20021368432952099 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv6 : padicValNat 2 (20021368432952099 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv7 : padicValNat 2 (20021368432952099 - 7) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv8 : padicValNat 2 (20021368432952099 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv9 : padicValNat 2 (20021368432952099 - 9) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv10 : padicValNat 2 (20021368432952099 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv11 : padicValNat 2 (20021368432952099 - 11) ≤ 3 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv12 : padicValNat 2 (20021368432952099 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv13 : padicValNat 2 (20021368432952099 - 13) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv14 : padicValNat 2 (20021368432952099 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv15 : padicValNat 2 (20021368432952099 - 15) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        have hv16 : padicValNat 2 (20021368432952099 - 16) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_2 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2, 6, 9, 10, 17, 19, 20, 21, 23, 25, 28, 29, 35, 37, 39] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (16 + 1), padicValNat 3 (20021368432952099 - i) ≤ 9 := by
        have hv0 : padicValNat 3 (20021368432952099 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv1 : padicValNat 3 (20021368432952099 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv2 : padicValNat 3 (20021368432952099 - 2) ≤ 4 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv3 : padicValNat 3 (20021368432952099 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv4 : padicValNat 3 (20021368432952099 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv5 : padicValNat 3 (20021368432952099 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv6 : padicValNat 3 (20021368432952099 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv7 : padicValNat 3 (20021368432952099 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv8 : padicValNat 3 (20021368432952099 - 8) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv9 : padicValNat 3 (20021368432952099 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv10 : padicValNat 3 (20021368432952099 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv11 : padicValNat 3 (20021368432952099 - 11) ≤ 2 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv12 : padicValNat 3 (20021368432952099 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv13 : padicValNat 3 (20021368432952099 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv14 : padicValNat 3 (20021368432952099 - 14) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv15 : padicValNat 3 (20021368432952099 - 15) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        have hv16 : padicValNat 3 (20021368432952099 - 16) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_3 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 5, 8, 9, 10, 11, 12, 24, 25] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (16 + 1), padicValNat 5 (20021368432952099 - i) ≤ 3 := by
        have hv0 : padicValNat 5 (20021368432952099 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv1 : padicValNat 5 (20021368432952099 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv2 : padicValNat 5 (20021368432952099 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv3 : padicValNat 5 (20021368432952099 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv4 : padicValNat 5 (20021368432952099 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv5 : padicValNat 5 (20021368432952099 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv6 : padicValNat 5 (20021368432952099 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv7 : padicValNat 5 (20021368432952099 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv8 : padicValNat 5 (20021368432952099 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv9 : padicValNat 5 (20021368432952099 - 9) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv10 : padicValNat 5 (20021368432952099 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv11 : padicValNat 5 (20021368432952099 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv12 : padicValNat 5 (20021368432952099 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv13 : padicValNat 5 (20021368432952099 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv14 : padicValNat 5 (20021368432952099 - 14) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv15 : padicValNat 5 (20021368432952099 - 15) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        have hv16 : padicValNat 5 (20021368432952099 - 16) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_5 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [1, 2, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (16 + 1), padicValNat 7 (20021368432952099 - i) ≤ 2 := by
        have hv0 : padicValNat 7 (20021368432952099 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv1 : padicValNat 7 (20021368432952099 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv2 : padicValNat 7 (20021368432952099 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv3 : padicValNat 7 (20021368432952099 - 3) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv4 : padicValNat 7 (20021368432952099 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv5 : padicValNat 7 (20021368432952099 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv6 : padicValNat 7 (20021368432952099 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv7 : padicValNat 7 (20021368432952099 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv8 : padicValNat 7 (20021368432952099 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv9 : padicValNat 7 (20021368432952099 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv10 : padicValNat 7 (20021368432952099 - 10) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv11 : padicValNat 7 (20021368432952099 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv12 : padicValNat 7 (20021368432952099 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv13 : padicValNat 7 (20021368432952099 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv14 : padicValNat 7 (20021368432952099 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv15 : padicValNat 7 (20021368432952099 - 15) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        have hv16 : padicValNat 7 (20021368432952099 - 16) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_7 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (16 + 1), padicValNat 11 (20021368432952099 - i) ≤ 2 := by
        have hv0 : padicValNat 11 (20021368432952099 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv1 : padicValNat 11 (20021368432952099 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv2 : padicValNat 11 (20021368432952099 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv3 : padicValNat 11 (20021368432952099 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv4 : padicValNat 11 (20021368432952099 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv5 : padicValNat 11 (20021368432952099 - 5) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv6 : padicValNat 11 (20021368432952099 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv7 : padicValNat 11 (20021368432952099 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv8 : padicValNat 11 (20021368432952099 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv9 : padicValNat 11 (20021368432952099 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv10 : padicValNat 11 (20021368432952099 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv11 : padicValNat 11 (20021368432952099 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv12 : padicValNat 11 (20021368432952099 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv13 : padicValNat 11 (20021368432952099 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv14 : padicValNat 11 (20021368432952099 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv15 : padicValNat 11 (20021368432952099 - 15) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        have hv16 : padicValNat 11 (20021368432952099 - 16) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_11 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [2, 3] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num))
    · have hsum : ∑ i ∈ Finset.range (16 + 1), padicValNat 13 (20021368432952099 - i) ≤ 1 := by
        have hv0 : padicValNat 13 (20021368432952099 - 0) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv1 : padicValNat 13 (20021368432952099 - 1) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv2 : padicValNat 13 (20021368432952099 - 2) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv3 : padicValNat 13 (20021368432952099 - 3) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv4 : padicValNat 13 (20021368432952099 - 4) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv5 : padicValNat 13 (20021368432952099 - 5) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv6 : padicValNat 13 (20021368432952099 - 6) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv7 : padicValNat 13 (20021368432952099 - 7) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv8 : padicValNat 13 (20021368432952099 - 8) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv9 : padicValNat 13 (20021368432952099 - 9) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv10 : padicValNat 13 (20021368432952099 - 10) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv11 : padicValNat 13 (20021368432952099 - 11) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv12 : padicValNat 13 (20021368432952099 - 12) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv13 : padicValNat 13 (20021368432952099 - 13) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv14 : padicValNat 13 (20021368432952099 - 14) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv15 : padicValNat 13 (20021368432952099 - 15) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        have hv16 : padicValNat 13 (20021368432952099 - 16) ≤ 0 := padicValNat_le_of_mod_ne_zero pr_13 (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]
        omega
      exact hsum.trans (carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hkp hp2k i hik hdvd
    have hp_cases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
      interval_cases p <;> · (try norm_num at hp); (try omega)
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl
    · have hi_eq : i = 4 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 17 (20021368432952099 - 4) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_17 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [7] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 7 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 19 (20021368432952099 - 7) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_19 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · have hi_eq : i = 12 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 23 (20021368432952099 - 12) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_23 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
    · interval_cases i <;> omega
    · have hi_eq : i = 1 := by interval_cases i <;> omega
      subst hi_eq
      have hv : padicValNat 31 (20021368432952099 - 1) ≤ 1 := padicValNat_le_of_mod_ne_zero pr_31 (by norm_num) (by norm_num)
      exact hv.trans (carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num))
  · intro p hp hp2k i hik hdvd
    interval_cases i
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(61, 1), (2531, 1), (23669, 1), (5478881, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_61, by norm_num⟩; exact ⟨pr_2531, by norm_num⟩; exact ⟨pr_23669, by norm_num⟩; exact ⟨pr_5478881, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (20021368432952099 - 0) / 61 ^ 1 = 328219154638559 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 0) / 2531 ^ 1 = 7910457697729 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 0) / 23669 ^ 1 = 845889916471 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 0) / 5478881 ^ 1 = 3654280579 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (31, 1), (53, 1), (449, 1), (51241, 1), (264827, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_31, by norm_num⟩; exact ⟨pr_53, by norm_num⟩; exact ⟨pr_449, by norm_num⟩; exact ⟨pr_51241, by norm_num⟩; exact ⟨pr_264827, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 1) / 53 ^ 1 = 377761668546266 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 1) / 449 ^ 1 = 44591021008802 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 1) / 51241 ^ 1 = 390729463378 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 1) / 264827 ^ 1 = 75601688774 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 4), (43, 1), (1117, 1), (17959, 1), (286553, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_43, by norm_num⟩; exact ⟨pr_1117, by norm_num⟩; exact ⟨pr_17959, by norm_num⟩; exact ⟨pr_286553, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (20021368432952099 - 2) / 43 ^ 1 = 465613219370979 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 2) / 1117 ^ 1 = 17924233153941 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 2) / 17959 ^ 1 = 1114837598583 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 2) / 286553 ^ 1 = 69869687049 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 5), (7, 1), (107, 1), (137, 1), (367, 1), (16614043, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_107, by norm_num⟩; exact ⟨pr_137, by norm_num⟩; exact ⟨pr_367, by norm_num⟩; exact ⟨pr_16614043, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 3) / 107 ^ 1 = 187115592831328 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 3) / 137 ^ 1 = 146141375423008 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 3) / 367 ^ 1 = 54554137419488 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 3) / 16614043 ^ 1 = 1205087072 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(5, 1), (11, 1), (17, 1), (41, 1), (149, 1), (34421, 1), (101833, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_17, by norm_num⟩; exact ⟨pr_41, by norm_num⟩; exact ⟨pr_149, by norm_num⟩; exact ⟨pr_34421, by norm_num⟩; exact ⟨pr_101833, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 4) / 41 ^ 1 = 488326059340295 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 4) / 149 ^ 1 = 134371600221155 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 4) / 34421 ^ 1 = 581661440195 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 4) / 101833 ^ 1 = 196609826215 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (3, 1), (13, 1), (37, 1), (1693, 1), (35099, 1), (116747, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_13, by norm_num⟩; exact ⟨pr_37, by norm_num⟩; exact ⟨pr_1693, by norm_num⟩; exact ⟨pr_35099, by norm_num⟩; exact ⟨pr_116747, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 5) / 37 ^ 1 = 541118065755462 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 5) / 1693 ^ 1 = 11825970722358 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 5) / 35099 ^ 1 = 570425608506 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 5) / 116747 ^ 1 = 171493643802 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(9199, 1), (19433, 1), (111998779, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_9199, by norm_num⟩; exact ⟨pr_19433, by norm_num⟩; exact ⟨pr_111998779, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (20021368432952099 - 6) / 9199 ^ 1 = 2176472272307 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 6) / 19433 ^ 1 = 1030276768021 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 6) / 111998779 ^ 1 = 178764167 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (19, 1), (47, 1), (276343, 1), (20283077, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_19, by norm_num⟩; exact ⟨pr_47, by norm_num⟩; exact ⟨pr_276343, by norm_num⟩; exact ⟨pr_20283077, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 7) / 47 ^ 1 = 425986562403236 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 7) / 276343 ^ 1 = 72451151044 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 7) / 20283077 ^ 1 = 987097196 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (67, 1), (389, 1), (439, 1), (3203, 1), (182107, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_67, by norm_num⟩; exact ⟨pr_389, by norm_num⟩; exact ⟨pr_439, by norm_num⟩; exact ⟨pr_3203, by norm_num⟩; exact ⟨pr_182107, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (20021368432952099 - 8) / 67 ^ 1 = 298826394521673 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 8) / 389 ^ 1 = 51468813452319 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 8) / 439 ^ 1 = 45606761806269 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 8) / 3203 ^ 1 = 6250817493897 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 8) / 182107 ^ 1 = 109942882113 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (5, 1), (467, 1), (233837, 1), (18334271, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_467, by norm_num⟩; exact ⟨pr_233837, by norm_num⟩; exact ⟨pr_18334271, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 9) / 467 ^ 1 = 42872309278270 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 9) / 233837 ^ 1 = 85621045570 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 9) / 18334271 ^ 1 = 1092018790 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(7, 1), (5081, 1), (288199, 1), (1953233, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_7, by norm_num⟩; exact ⟨pr_5081, by norm_num⟩; exact ⟨pr_288199, by norm_num⟩; exact ⟨pr_1953233, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (20021368432952099 - 10) / 5081 ^ 1 = 3940438581569 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 10) / 288199 ^ 1 = 69470638111 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 10) / 1953233 ^ 1 = 10250373833 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 3), (3, 2), (101, 1), (8209, 1), (8297, 1), (40423, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_101, by norm_num⟩; exact ⟨pr_8209, by norm_num⟩; exact ⟨pr_8297, by norm_num⟩; exact ⟨pr_40423, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 11) / 101 ^ 1 = 198231370623288 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 11) / 8209 ^ 1 = 2438953396632 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 11) / 8297 ^ 1 = 2413085263704 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 11) / 40423 ^ 1 = 495296450856 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(23, 1), (1873, 1), (2707, 1), (171687979, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_23, by norm_num⟩; exact ⟨pr_1873, by norm_num⟩; exact ⟨pr_2707, by norm_num⟩; exact ⟨pr_171687979, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (20021368432952099 - 12) / 1873 ^ 1 = 10689465260519 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 12) / 2707 ^ 1 = 7396146447341 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 12) / 171687979 ^ 1 = 116614853 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 1), (59, 1), (71, 1), (83921, 1), (28476247, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_59, by norm_num⟩; exact ⟨pr_71, by norm_num⟩; exact ⟨pr_83921, by norm_num⟩; exact ⟨pr_28476247, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · dsimp only
        rw [show (20021368432952099 - 13) / 59 ^ 1 = 339345227677154 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 13) / 71 ^ 1 = 281991104689466 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 13) / 83921 ^ 1 = 238573997366 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 13) / 28476247 ^ 1 = 703090138 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(3, 1), (5, 1), (113, 1), (151, 1), (1741, 1), (5273, 1), (8521, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_3, by norm_num⟩; exact ⟨pr_5, by norm_num⟩; exact ⟨pr_113, by norm_num⟩; exact ⟨pr_151, by norm_num⟩; exact ⟨pr_1741, by norm_num⟩; exact ⟨pr_5273, by norm_num⟩; exact ⟨pr_8521, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 14) / 113 ^ 1 = 177180251619045 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 14) / 151 ^ 1 = 132591843926835 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 14) / 1741 ^ 1 = 11499924430185 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 14) / 5273 ^ 1 = 3796959687645 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 14) / 8521 ^ 1 = 2349650091885 by norm_num]
        exact carries_ge_of_sorted_list [3] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(2, 2), (11, 1), (167, 2), (379, 1), (43049581, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_2, by norm_num⟩; exact ⟨pr_11, by norm_num⟩; exact ⟨pr_167, by norm_num⟩; exact ⟨pr_379, by norm_num⟩; exact ⟨pr_43049581, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · dsimp only
        rw [show (20021368432952099 - 15) / 167 ^ 2 = 717894812756 by norm_num]
        exact carries_ge_of_sorted_list [1, 2] (by simp) (by decide) (by intro j hj; simp at hj; rcases hj with rfl | rfl <;> norm_num)
      · dsimp only
        rw [show (20021368432952099 - 15) / 379 ^ 1 = 52826829638396 by norm_num]
        exact carries_ge_of_sorted_list [5] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 15) / 43049581 ^ 1 = 465076964 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
    · obtain ⟨⟨q0, v0⟩, hpv_mem, rfl, hval⟩ := mem_factors_of_prod_eq [(311, 1), (4973, 1), (10663, 1), (1214047, 1)]
        (by decide) (by rintro ⟨q0, v0⟩ hmem; simp at hmem; rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨pr_311, by norm_num⟩; exact ⟨pr_4973, by norm_num⟩; exact ⟨pr_10663, by norm_num⟩; exact ⟨pr_1214047, by norm_num⟩) (by norm_num) hp hdvd
      rw [hval]
      simp at hpv_mem
      rcases hpv_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [show (20021368432952099 - 16) / 311 ^ 1 = 64377390459653 by norm_num]
        exact carries_ge_of_sorted_list [4] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 16) / 4973 ^ 1 = 4026014163071 by norm_num]
        exact carries_ge_of_sorted_list [2] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 16) / 10663 ^ 1 = 1877648732341 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)
      · dsimp only
        rw [show (20021368432952099 - 16) / 1214047 ^ 1 = 16491427789 by norm_num]
        exact carries_ge_of_sorted_list [1] (by simp) (by decide) (by intro j hj; simp at hj; subst hj; norm_num)

private theorem witness_five_to_sixteen {k : ℕ} (hk5 : 5 ≤ k) (hk16 : k ≤ 16) :
    ∃ n : ℕ, k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
          ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
      (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
      (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
            fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card) := by
  interval_cases k
  · exact witness_k5
  · exact witness_k6
  · exact witness_k7
  · exact witness_k8
  · exact witness_k9
  · exact witness_k10
  · exact witness_k11
  · exact witness_k12
  · exact witness_k13
  · exact witness_k14
  · exact witness_k15
  · exact witness_k16



private lemma kummer_carries_eq_centralBinom_factorization {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card =
      ((2 * m).choose m).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp
  · have hlog_lt : Nat.log p (2 * m) < 2 * m + 1 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      have h1 : 2 * m + 1 ≤ 2 ^ (2 * m + 1) := Nat.lt_two_pow_self.le
      have h2 : 2 ^ (2 * m + 1) ≤ p ^ (2 * m + 1) := Nat.pow_le_pow_left hp.two_le _
      omega
    rw [Nat.factorization_choose hp (by omega : m ≤ 2 * m) hlog_lt]
    congr 1
    ext j
    simp only [mem_filter, two_mul, Nat.add_sub_cancel]

private lemma kummer_carries_eq_legendre_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card =
      ∑ j ∈ Ico 1 (2 * m + 1), ((2 * m) / p ^ j - 2 * (m / p ^ j)) := by
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  let Q : ℕ := p ^ j
  have hQ_pos : 0 < Q := pow_pos hp.pos j
  have hrm : m % Q < Q := Nat.mod_lt m hQ_pos
  have hdiv_mod : m = Q * (m / Q) + m % Q := (Nat.div_add_mod m Q).symm
  by_cases hcarry : Q ≤ 2 * (m % Q)
  · rw [if_pos hcarry]
    have hmul_Q : Q * (2 * (m / Q) + 1) = 2 * (Q * (m / Q)) + Q := by ring
    have h2m : 2 * m = (2 * (m % Q) - Q) + Q * (2 * (m / Q) + 1) := by omega
    have hlt_Q : 2 * (m % Q) - Q < Q := by omega
    have hdiv2 : (2 * m) / Q = 2 * (m / Q) + 1 := by
      rw [h2m, Nat.add_mul_div_left _ _ hQ_pos, Nat.div_eq_of_lt hlt_Q, zero_add]
    dsimp [Q] at hdiv2
    omega
  · rw [if_neg hcarry]
    have hlt_Q : 2 * (m % Q) < Q := by omega
    have h2m : 2 * m = 2 * (m % Q) + Q * (2 * (m / Q)) := by
      calc 2 * m = 2 * (Q * (m / Q) + m % Q) := by rw [← hdiv_mod]
        _ = 2 * (m % Q) + Q * (2 * (m / Q)) := by ring
    have hdiv2 : (2 * m) / Q = 2 * (m / Q) := by
      rw [h2m, Nat.add_mul_div_left _ _ hQ_pos, Nat.div_eq_of_lt hlt_Q, zero_add]
    dsimp [Q] at hdiv2
    omega

private lemma small_prime_barrier_cofactor_eq {p v m : ℕ} (hp : p.Prime) (hv : 0 < v) :
    ((Ico 1 (2 * (p ^ v * m) + 1)).filter (fun j => p ^ j ≤ 2 * ((p ^ v * m) % p ^ j))).card =
      ((Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
  let S₁ := (Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))
  let S₂ := (Ico 1 (2 * (p ^ v * m) + 1)).filter (fun j => p ^ j ≤ 2 * ((p ^ v * m) % p ^ j))
  symm
  apply Finset.card_bij (fun j _ => v + j)
  · intro j hj
    rcases mem_filter.mp hj with ⟨hj_Ico, hj_carry⟩
    rcases mem_Ico.mp hj_Ico with ⟨hj1, hj_hi⟩
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · simp at hj_Ico
      · exact hpos
    have hpv_ge : v + 1 ≤ p ^ v :=
      Nat.succ_le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le v))
    have hbound : v + j < 2 * (p ^ v * m) + 1 := by nlinarith
    have hmod : (p ^ v * m) % p ^ (v + j) = p ^ v * (m % p ^ j) := by
      rw [pow_add, Nat.mul_mod_mul_left]
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hbound⟩, ?_⟩
    rw [hmod, pow_add]
    nlinarith [pow_pos hp.pos v]
  · intro j₁ _ j₂ _ heq
    omega
  · intro j' hj'
    rcases mem_filter.mp hj' with ⟨hj'_Ico, hj'_carry⟩
    rcases mem_Ico.mp hj'_Ico with ⟨hj'1, _⟩
    have hv_lt : v < j' := by
      by_contra! hle
      have hdvd : p ^ j' ∣ p ^ v * m := dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hle) m
      rw [Nat.mod_eq_zero_of_dvd hdvd, mul_zero] at hj'_carry
      have hpos : 0 < p ^ j' := pow_pos hp.pos j'
      omega
    refine ⟨j' - v, ?_, by omega⟩
    have hmod : (p ^ v * m) % p ^ j' = p ^ v * (m % p ^ (j' - v)) := by
      conv_lhs => rw [show j' = v + (j' - v) by omega, pow_add, Nat.mul_mod_mul_left]
    have hcarry_sub : p ^ (j' - v) ≤ 2 * (m % p ^ (j' - v)) := by
      rw [hmod, show p ^ j' = p ^ v * p ^ (j' - v) by rw [← pow_add]; congr 1; omega] at hj'_carry
      exact Nat.le_of_mul_le_mul_left (by linarith) (pow_pos hp.pos v)
    have hle_2m : j' - v < 2 * m + 1 := by
      have hm_le : m % p ^ (j' - v) ≤ m := Nat.mod_le _ _
      have hp_pow : 2 ^ (j' - v) ≤ p ^ (j' - v) := Nat.pow_le_pow_left hp.two_le _
      have hlt_pow : j' - v < 2 ^ (j' - v) := Nat.lt_two_pow_self
      omega
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hle_2m⟩, hcarry_sub⟩

private lemma mod_pow_succ_eq {p m s : ℕ} :
    m % p ^ (s + 1) = m % p ^ s + p ^ s * ((m / p ^ s) % p) := by
  rw [pow_succ]
  have h1 := (Nat.div_add_mod (m % (p ^ s * p)) (p ^ s)).symm
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1
  linarith

private lemma carry_at_succ_of_digit_gt_half {p m s : ℕ} (hp : p.Prime)
    (hodd : p % 2 = 1) (hd : p < 2 * ((m / p ^ s) % p)) :
    s + 1 ∈ (Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j)) := by
  have hd_pos : 1 ≤ (m / p ^ s) % p := by omega
  have hdiv_pos : 1 ≤ m / p ^ s := by
    rcases Nat.eq_zero_or_pos (m / p ^ s) with hz | hpos
    · simp [hz] at hd_pos
    · exact hpos
  have hps_le_m : p ^ s ≤ m := by
    have := Nat.mul_le_mul_left (p ^ s) hdiv_pos
    have hle := Nat.mul_div_le m (p ^ s)
    omega
  have hs_lt_pow : s < 2 ^ s := Nat.lt_two_pow_self
  have h2_le_p : 2 ^ s ≤ p ^ s := Nat.pow_le_pow_left hp.two_le s
  have hIco : s + 1 ∈ Ico 1 (2 * m + 1) := mem_Ico.mpr ⟨by omega, by omega⟩
  refine mem_filter.mpr ⟨hIco, ?_⟩
  rw [mod_pow_succ_eq, mul_add, pow_succ]
  have hd_ge : p + 1 ≤ 2 * ((m / p ^ s) % p) := by omega
  have hmul := Nat.mul_le_mul_left (p ^ s) hd_ge
  rw [mul_add, mul_one] at hmul
  have hring : p ^ s * (2 * ((m / p ^ s) % p)) = 2 * (p ^ s * ((m / p ^ s) % p)) := by ring
  rw [hring] at hmul
  have hp_pos : 0 < p ^ s := pow_pos hp.pos s
  omega

private lemma zero_carries_iff_all_digits_lt_half {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (∀ j ∈ Ico 1 (2 * m + 1), 2 * (m % p ^ j) < p ^ j) ↔
      (∀ s : ℕ, 2 * ((m / p ^ s) % p) < p) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  constructor
  · intro hno s
    by_contra! hge
    have hgt : p < 2 * ((m / p ^ s) % p) := by
      have hmod2 : (2 * ((m / p ^ s) % p)) % 2 = 0 := by omega
      omega
    have hmem := carry_at_succ_of_digit_gt_half hp hodd hgt
    have hlt := hno (s + 1) (mem_filter.mp hmem).1
    have hle := (mem_filter.mp hmem).2
    omega
  · intro hall
    have hind : ∀ j : ℕ, 2 * (m % p ^ j) + 1 ≤ p ^ j := by
      intro j
      induction j with
      | zero => simp [Nat.mod_one]
      | succ s ih =>
        rw [mod_pow_succ_eq, pow_succ]
        have hds : 2 * ((m / p ^ s) % p) + 1 ≤ p := by
          have := hall s
          omega
        have hds_le : 2 * ((m / p ^ s) % p) ≤ p - 1 := by omega
        have hmul := Nat.mul_le_mul_left (p ^ s) hds_le
        have hring : p ^ s * (2 * ((m / p ^ s) % p)) = 2 * (p ^ s * ((m / p ^ s) % p)) := by ring
        have hp_sub : p ^ s * (p - 1) + p ^ s = p ^ s * p := by
          cases p with
          | zero => omega
          | succ p' => simp; ring
        linarith
    intro j _
    have := hind j
    omega

private lemma one_le_carries_of_digit_gt_half {p m s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : p < 2 * ((m / p ^ s) % p)) :
    1 ≤ ((Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  exact Finset.card_pos.mpr ⟨s + 1, carry_at_succ_of_digit_gt_half hp hodd hd⟩

private lemma carry_of_gt_lt_two_mul_sq {p N : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hdvd : p ∣ N) (hlt_sq : N < p ^ 2) (hle_2N : p ^ 2 ≤ 2 * N) :
    padicValNat p N = 1 ∧
      1 ≤ ((Ico 1 (2 * (N / p) + 1)).filter (fun j => p ^ j ≤ 2 * ((N / p) % p ^ j))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hN_pos : 0 < N := by
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    omega
  have hv_ge1 : 1 ≤ padicValNat p N := one_le_padicValNat_of_dvd hN_pos.ne' hdvd
  have hv_le1 : padicValNat p N ≤ 1 := by
    by_contra! hgt
    have hdvd2 : p ^ 2 ∣ N := (padicValNat_dvd_iff_le hN_pos.ne').mpr hgt
    exact (not_le_of_gt hlt_sq) (Nat.le_of_dvd hN_pos hdvd2)
  have hv_eq : padicValNat p N = 1 := by omega
  refine ⟨hv_eq, ?_⟩
  let m : ℕ := N / p
  have hpm : p * m = N := Nat.mul_div_cancel' hdvd
  have hm_lt_p : m < p := by nlinarith
  have hp_lt_2m : p < 2 * m := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hsq_odd : (p ^ 2) % 2 = 1 := by
      obtain ⟨u, rfl⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩
      ring_nf
      omega
    have hstrict : p ^ 2 < 2 * N := by omega
    nlinarith
  have hd0 : p < 2 * ((m / p ^ 0) % p) := by
    simpa [Nat.mod_eq_of_lt hm_lt_p] using hp_lt_2m
  exact one_le_carries_of_digit_gt_half hp hp3 hd0

private lemma smoothness_two_mul_necessity {p N : ℕ} (hp : p.Prime) (hN_pos : 0 < N)
    (hdvd : p ∣ N) (hgt : 2 * N < p ^ 2) :
    ((Ico 1 (2 * (N / p ^ padicValNat p N) + 1)).filter
        (fun j => p ^ j ≤ 2 * ((N / p ^ padicValNat p N) % p ^ j))).card <
      padicValNat p N := by
  have : Fact p.Prime := ⟨hp⟩
  have hv_pos : 0 < padicValNat p N := one_le_padicValNat_of_dvd hN_pos.ne' hdvd
  let m : ℕ := N / p ^ padicValNat p N
  have hpv_dvd : p ^ padicValNat p N ∣ N := pow_padicValNat_dvd
  have hmul : p ^ padicValNat p N * m = N := Nat.mul_div_cancel' hpv_dvd
  have hp_le_pv : p ≤ p ^ padicValNat p N := Nat.le_self_pow hv_pos.ne' p
  have h2m_lt_p : 2 * m < p := by nlinarith
  have hempty : (Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    rcases mem_filter.mp hj with ⟨hj_Ico, hj_carry⟩
    have hj1 : 1 ≤ j := (mem_Ico.mp hj_Ico).1
    have hp_le_pj : p ≤ p ^ j := Nat.le_self_pow (by omega) p
    have hmod_le : m % p ^ j ≤ m := Nat.mod_le _ _
    omega
  dsimp [m] at hempty
  rw [hempty, Finset.card_empty]
  exact hv_pos

private lemma no_fixed_progression_certificate {M r k i : ℕ} (hM : 0 < M) (hik : i ≤ k) :
    ∃ n p : ℕ, k < n ∧ n % M = r % M ∧ p.Prime ∧ 2 * k < p ∧ p ∣ n - i ∧
      ((Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j))).card <
        padicValNat p (n - i) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (2 * k + 1) (2 * M + 2 * k + 3))
  have hp_2k : 2 * k < p := by omega
  have hp_2M : 2 * M < p := by omega
  have hp_gt_M : M < p := by omega
  have hcop : Nat.Coprime M p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd => (not_le_of_gt hp_gt_M) (Nat.le_of_dvd hM hdvd)).symm
  let crt := Nat.chineseRemainder hcop r i
  let n₀ : ℕ := crt.val
  have hn₀_lt : n₀ < M * p := Nat.chineseRemainder_lt_mul hcop r i hM.ne' hp.ne_zero
  have hn₀_M : n₀ % M = r % M := crt.property.1
  have hn₀_pmod : n₀ ≡ i [MOD p] := crt.property.2
  have hn₀_p : n₀ % p = i % p := hn₀_pmod
  have hi_lt_p : i < p := by omega
  rw [Nat.mod_eq_of_lt hi_lt_p] at hn₀_p
  have hi_le_n₀ : i ≤ n₀ := by
    by_contra! hlt
    have hn₀_lt_p : n₀ < p := by omega
    rw [Nat.mod_eq_of_lt hn₀_lt_p] at hn₀_p
    omega
  let n : ℕ := if n₀ = i then n₀ + M * p else n₀
  have hn_M : n % M = r % M := by
    dsimp [n]
    split_ifs with heq
    · rw [Nat.add_mul_mod_self_left, hn₀_M]
    · exact hn₀_M
  have hn_gt_i : i < n := by
    dsimp [n]
    split_ifs with heq
    · rw [heq]; nlinarith [hp.pos]
    · omega
  have hn_gt_k : k < n := by
    dsimp [n]
    split_ifs with heq
    · rw [heq]; nlinarith
    · have hge_p : p ≤ n₀ - i := by
        have hdvd_p : p ∣ n₀ - i := (Nat.modEq_iff_dvd' hi_le_n₀).mp hn₀_pmod.symm
        exact Nat.le_of_dvd (by omega) hdvd_p
      omega
  have hp_dvd_ni : p ∣ n - i := by
    dsimp [n]
    split_ifs with heq
    · rw [heq, Nat.add_sub_cancel_left]
      exact dvd_mul_left p M
    · exact (Nat.modEq_iff_dvd' hi_le_n₀).mp hn₀_pmod.symm
  have h2ni_lt : 2 * (n - i) < p ^ 2 := by
    dsimp [n]
    split_ifs with heq
    · rw [heq, Nat.add_sub_cancel_left]
      nlinarith
    · have hsub_le : n₀ - i ≤ n₀ := Nat.sub_le n₀ i
      nlinarith
  exact ⟨n, p, hn_gt_k, hn_M, hp, by omega, hp_dvd_ni,
    smoothness_two_mul_necessity hp (by omega) hp_dvd_ni h2ni_lt⟩

private lemma prefix_carries_of_dvd_succ {p n L : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hdiv : p ^ L ∣ n + 1) :
    L ≤ ((Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hsub : Ico 1 (L + 1) ⊆ (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rcases mem_Ico.mp hj with ⟨hj1, hjL⟩
    have hjLe : j ≤ L := by omega
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, ?_⟩, ?_⟩
    · have hpow : L < 2 ^ L := Nat.lt_two_pow_self
      have hpL : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp.two_le L
      have hn1 : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdiv
      omega
    · have hjdvd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjLe).trans hdiv
      have hpj : 1 < p ^ j := Nat.one_lt_pow (by omega) hp.one_lt
      obtain ⟨t, ht⟩ := hjdvd
      have htpos : 0 < t := Nat.pos_of_mul_pos_left (by omega : 0 < p ^ j * t)
      have ht_eq : t = (t - 1) + 1 := by omega
      rw [ht_eq, Nat.mul_add, Nat.mul_one] at ht
      have hn_eq : n = (p ^ j - 1) + p ^ j * (t - 1) := by omega
      have hmod : n % p ^ j = p ^ j - 1 := by
        rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      omega
  simpa using Finset.card_le_card hsub

private lemma small_medium_on_progression {k t : ℕ} (hk : 5 ≤ k) (ht : 1 ≤ t) :
    let M := ∏ p ∈ Nat.primesLE (2 * k), p ^ ((k + 1) ^ 2)
    let n := M * t - 1
    k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
          ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
      (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
        padicValNat p (n - i) ≤
          ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) := by
  intro M n
  have h2_mem : 2 ∈ Nat.primesLE (2 * k) :=
    Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hM_pos : 0 < M := by
    dsimp [M]
    apply Finset.prod_pos
    intro p hp
    exact pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  have h2_dvd_M : 2 ^ ((k + 1) ^ 2) ∣ M :=
    Finset.dvd_prod_of_mem (fun p => p ^ ((k + 1) ^ 2)) h2_mem
  have h2_le_M : 2 ^ ((k + 1) ^ 2) ≤ M := Nat.le_of_dvd hM_pos h2_dvd_M
  have hk_lt_pow : k + 2 ≤ 2 ^ ((k + 1) ^ 2) := by
    have h1 : (k + 1) ^ 2 < 2 ^ ((k + 1) ^ 2) := Nat.lt_two_pow_self
    have h2 : k + 2 ≤ (k + 1) ^ 2 := by nlinarith
    omega
  have hMt_ge : k + 2 ≤ M * t := by nlinarith
  have hkn : k < n := by dsimp [n]; omega
  have hn1_eq : n + 1 = M * t := by dsimp [n]; omega
  have hval_le : ∀ {p i : ℕ}, p.Prime → p ≤ 2 * k → i ≤ k → padicValNat p (n - i) ≤ k + 1 := by
    intro p i hp hp2k hik
    have : Fact p.Prime := ⟨hp⟩
    have hp_mem : p ∈ Nat.primesLE (2 * k) := Nat.mem_primesLE.mpr ⟨hp2k, hp⟩
    have hp_dvd_n1 : p ^ ((k + 1) ^ 2) ∣ n + 1 := by
      rw [hn1_eq]
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q => q ^ ((k + 1) ^ 2)) hp_mem) t
    by_contra! hgt
    have hdvd_ni : p ^ (k + 2) ∣ n - i :=
      (padicValNat_dvd_iff_le (by omega : n - i ≠ 0)).mpr hgt
    have hdvd_n1 : p ^ (k + 2) ∣ n + 1 :=
      (Nat.pow_dvd_pow p (by nlinarith : k + 2 ≤ (k + 1) ^ 2)).trans hp_dvd_n1
    have hdvd_sub : p ^ (k + 2) ∣ (n + 1) - (n - i) := Nat.dvd_sub hdvd_n1 hdvd_ni
    rw [show (n + 1) - (n - i) = i + 1 by omega] at hdvd_sub
    have hlt_pow : i + 1 < p ^ (k + 2) := by
      have hbase : k + 2 ≤ 2 ^ (k + 2) := Nat.lt_two_pow_self.le
      have hp_pow : 2 ^ (k + 2) ≤ p ^ (k + 2) := Nat.pow_le_pow_left hp.two_le _
      omega
    exact (not_le_of_gt hlt_pow) (Nat.le_of_dvd (by omega) hdvd_sub)
  refine ⟨hkn, ?_, ?_⟩
  · intro p hp hpk
    have hp_mem : p ∈ Nat.primesLE (2 * k) := Nat.mem_primesLE.mpr ⟨by omega, hp⟩
    have hp_dvd_n1 : p ^ ((k + 1) ^ 2) ∣ n + 1 := by
      rw [hn1_eq]
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q => q ^ ((k + 1) ^ 2)) hp_mem) t
    have hcard := prefix_carries_of_dvd_succ hp (by omega) hp_dvd_n1
    have hsum : ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (k + 1) ^ 2 := by
      calc ∑ i ∈ range (k + 1), padicValNat p (n - i)
          ≤ ∑ _i ∈ range (k + 1), (k + 1) :=
            Finset.sum_le_sum fun i hi => hval_le hp (by omega) (Nat.lt_succ_iff.mp (mem_range.mp hi))
        _ = (k + 1) ^ 2 := by simp [sq]
    exact hsum.trans hcard
  · intro p hp _hkp hp2k i hik _hdvd
    have hp_mem : p ∈ Nat.primesLE (2 * k) := Nat.mem_primesLE.mpr ⟨hp2k, hp⟩
    have hp_dvd_n1 : p ^ ((k + 1) ^ 2) ∣ n + 1 := by
      rw [hn1_eq]
      exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun q => q ^ ((k + 1) ^ 2)) hp_mem) t
    have hcard := prefix_carries_of_dvd_succ hp (by omega) hp_dvd_n1
    exact (hval_le hp hp2k hik).trans ((by nlinarith : k + 1 ≤ (k + 1) ^ 2).trans hcard)



private lemma mem_primesIoc {y z : ℝ} {q : ℕ} :
    q ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime ↔ q.Prime ∧ y < q ∧ (q : ℝ) ≤ z := by
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hy, hz⟩, hq⟩
    exact ⟨hq, (Nat.floor_lt' hq.ne_zero).1 hy, (Nat.le_floor_iff' hq.ne_zero).1 hz⟩
  · rintro ⟨hq, hy, hz⟩
    exact ⟨⟨(Nat.floor_lt' hq.ne_zero).2 hy, (Nat.le_floor_iff' hq.ne_zero).2 hz⟩, hq⟩

private lemma sum_primesIoc_eq (f : ℕ → ℝ) {y z : ℝ} (hyz : y ≤ z) :
    ∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, f p =
      ∑ p ∈ (Ioc 0 ⌊z⌋₊).filter Nat.Prime, f p -
        ∑ p ∈ (Ioc 0 ⌊y⌋₊).filter Nat.Prime, f p := by
  have h := Finset.sum_Ioc_consecutive (fun p => if p.Prime then f p else 0) (Nat.zero_le ⌊y⌋₊)
    (Nat.floor_le_floor hyz)
  simp only [Finset.sum_filter] at *
  linarith

private lemma sum_log_div_mul_pred_le_aux {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, Real.log n / (n * (n - 1)) ≤ 2 - (Real.log N + 2) / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hlog : Real.log (N + 1) - Real.log N ≤ 1 / N := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (x := (N + 1) / N) (by positivity)
      have h' : ((N : ℝ) + 1) / N - 1 = 1 / N := by field_simp; ring
      linarith
    have hmul : ((N : ℝ) + 1) * (Real.log (N + 1) - Real.log N) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ N + 1)
      have h' : ((N : ℝ) + 1) * (1 / N) ≤ 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have key : (Real.log N + 2) / N - (Real.log (N + 1) + 2) / (N + 1) -
        Real.log (N + 1) / ((N + 1) * N) =
        (2 - (N + 1) * (Real.log (N + 1) - Real.log N)) / (N * (N + 1)) := by
      field_simp; ring
    have : 0 ≤ (2 - (N + 1) * (Real.log (N + 1) - Real.log N)) / (N * (N + 1)) :=
      div_nonneg (by linarith) (by positivity)
    push_cast
    rw [add_sub_cancel_right]
    linarith

private lemma sum_log_div_mul_pred_le (N : ℕ) :
    ∑ n ∈ Icc 2 N, Real.log n / (n * (n - 1)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have := div_nonneg (by linarith [Real.log_nonneg h1] : 0 ≤ Real.log N + 2)
    (by linarith : (0 : ℝ) ≤ N)
  linarith [sum_log_div_mul_pred_le_aux hN]

private lemma log_factorial_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log N - N ≤ Real.log (N.factorial : ℝ) ∧
      Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N := by
  have heq : ∀ M : ℕ, Real.log (M.factorial : ℝ) = ∑ k ∈ Icc 1 M, Real.log k := by
    intro M
    induction M with
    | zero => simp
    | succ m ihm =>
      rw [Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
        sum_Icc_succ_top (by omega), ihm]
      push_cast; ring
  rw [heq N]
  refine ⟨?_, ?_⟩
  · induction N, hN using Nat.le_induction with
    | base => simp
    | succ m hm ihm =>
      rw [sum_Icc_succ_top (by omega)]
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hlog : Real.log (m + 1) - Real.log m ≤ 1 / m := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have h := Real.log_le_sub_one_of_pos (x := (m + 1) / m) (by positivity)
        have h' : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
        linarith
      have hmul : (m : ℝ) * (Real.log (m + 1) - Real.log m) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ m)
        have h' : (m : ℝ) * (1 / m) = 1 := by field_simp
        linarith
      push_cast
      nlinarith
  · calc ∑ k ∈ Icc 1 N, Real.log k ≤ ∑ _k ∈ Icc 1 N, Real.log N := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hkN⟩ := mem_Icc.mp hk
          exact Real.log_le_log (by exact_mod_cast hk1) (by exact_mod_cast hkN)
      _ = (N : ℝ) * Real.log N := by simp [Nat.card_Icc, nsmul_eq_mul]

private lemma log_factorial_eq_sum_primes (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ (Ioc 0 N).filter Nat.Prime, (N.factorial.factorization p : ℝ) * Real.log p := by
  have hne : N.factorial ≠ 0 := Nat.factorial_ne_zero N
  have hprod : ∏ p ∈ N.factorial.primeFactors, p ^ N.factorial.factorization p = N.factorial := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hne
  conv_lhs => rw [← hprod, Nat.cast_prod]
  rw [Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
    refine sum_subset (fun p hp => ?_) (fun p _ hp => ?_)
    · have hpp := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos, hpp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩, hpp⟩
    · rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), Nat.cast_zero, zero_mul]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

private lemma mertens_first_nat {N : ℕ} (hN : 1 ≤ N) :
    |∑ p ∈ (Ioc 0 N).filter Nat.Prime, Real.log p / p - Real.log N| ≤ Real.log 4 + 3 := by
  let P := (Ioc 0 N).filter Nat.Prime
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨hf_lo, hf_hi⟩ := log_factorial_bounds hN
  rw [log_factorial_eq_sum_primes N] at hf_lo hf_hi
  have h_up : ∑ p ∈ P, Real.log p / p - Real.log N ≤ Real.log 4 := by
    have hlow_term : ∀ p ∈ P, ((N : ℝ) / p - 1) * Real.log p ≤
        (N.factorial.factorization p : ℝ) * Real.log p := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have hdiv_le : N / p ≤ N.factorial.factorization p := by
        rw [Nat.factorization_factorial hpp (by omega : Nat.log p N < Nat.log p N + 2)]
        simpa using single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
          (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hfl : (N : ℝ) / p - 1 ≤ (↑(N / p) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hp0]
        have hmod : N % p < p := Nat.mod_lt N hpp.pos
        have hdm : p * (N / p) + N % p = N := Nat.div_add_mod N p
        have hcast : (p : ℝ) * (↑(N / p) : ℝ) + (↑(N % p) : ℝ) = N := by exact_mod_cast hdm
        have hmcast : (↑(N % p) : ℝ) ≤ p := by exact_mod_cast hmod.le
        nlinarith
      exact mul_le_mul_of_nonneg_right (hfl.trans (by exact_mod_cast hdiv_le))
        (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
    have hsum_low := (sum_le_sum hlow_term).trans hf_hi
    have hsplit : ∑ p ∈ P, ((N : ℝ) / p - 1) * Real.log p =
        (N : ℝ) * (∑ p ∈ P, Real.log p / p) - ∑ p ∈ P, Real.log p := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [hsplit] at hsum_low
    have htheta : ∑ p ∈ P, Real.log p ≤ Real.log 4 * N := by
      have h := Chebyshev.theta_le_log4_mul_x (x := (N : ℝ)) (by positivity)
      simpa [Chebyshev.theta, P] using h
    have hmulN : (N : ℝ) * (∑ p ∈ P, Real.log p / p - Real.log N) ≤ (N : ℝ) * Real.log 4 := by
      nlinarith
    exact le_of_mul_le_mul_left hmulN hNpos
  have h_lo : -(Real.log 4 + 3) ≤ ∑ p ∈ P, Real.log p / p - Real.log N := by
    have hhi_term : ∀ p ∈ P, (N.factorial.factorization p : ℝ) * Real.log p ≤
        ((N : ℝ) / p + (N : ℝ) / (p * (p - 1))) * Real.log p := by
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
      have hp0' : (p : ℝ) ≠ 0 := by positivity
      have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
      have h1 : (N.factorial.factorization p : ℝ) ≤ (N : ℝ) / (p - 1) := by
        have hnat := Nat.factorization_factorial_le_div_pred hpp N
        have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / (p - 1) := by
          refine Nat.cast_div_le.trans ?_
          rw [Nat.cast_sub hpp.one_le, Nat.cast_one]
        exact (Nat.cast_le.mpr hnat).trans h2
      have h2 : (N : ℝ) / (p - 1) = (N : ℝ) / p + (N : ℝ) / (p * (p - 1)) := by
        field_simp; ring
      exact mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Real.log_nonneg hp1.le)
    have hsum_hi := hf_lo.trans (sum_le_sum hhi_term)
    have hsplit : ∑ p ∈ P, ((N : ℝ) / p + (N : ℝ) / (p * (p - 1))) * Real.log p =
        (N : ℝ) * (∑ p ∈ P, Real.log p / p) +
          (N : ℝ) * ∑ p ∈ P, Real.log p / (p * (p - 1)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [hsplit] at hsum_hi
    have htail : ∑ p ∈ P, Real.log p / (p * (p - 1)) ≤ 2 := by
      refine (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun n hn _ => ?_)).trans
        (sum_log_div_mul_pred_le N)
      · obtain ⟨hpI, hpp⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨hpp.two_le, (mem_Ioc.mp hpI).2⟩
      · have : (2 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
    have hNtail : (N : ℝ) * ∑ p ∈ P, Real.log p / (p * (p - 1)) ≤ 2 * N :=
      (mul_le_mul_of_nonneg_left htail hNpos.le).trans_eq (mul_comm _ _)
    have hmulN : (N : ℝ) * (-3) ≤ (N : ℝ) * (∑ p ∈ P, Real.log p / p - Real.log N) := by
      nlinarith
    have hge3 : -3 ≤ ∑ p ∈ P, Real.log p / p - Real.log N :=
      le_of_mul_le_mul_left hmulN hNpos
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  exact abs_le.mpr ⟨h_lo, by linarith⟩

private lemma mertens_first_prefix :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, Real.log p / p - Real.log x| ≤ c := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 4 + 4, by linarith, fun x hx => ?_⟩
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hN1
  have hnat := mertens_first_nat hN1
  have hlog1 : Real.log ⌊x⌋₊ ≤ Real.log x := Real.log_le_log hN_pos (Nat.floor_le (by linarith))
  have hlog2 : Real.log x - Real.log ⌊x⌋₊ ≤ 1 := by
    rw [← Real.log_div (by linarith) hN_pos.ne']
    have hlt : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hdiv : x / ⌊x⌋₊ ≤ 2 := by
      rw [div_le_iff₀ hN_pos]
      have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
      linarith
    calc Real.log (x / ⌊x⌋₊) ≤ x / ⌊x⌋₊ - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
      _ ≤ 1 := by linarith
  rw [abs_le] at hnat ⊢
  constructor <;> linarith

private lemma mertens_first : ∃ E : ℝ, 0 ≤ E ∧ ∀ y z : ℝ, 1 ≤ y → y ≤ z →
    |∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, Real.log p / p - Real.log (z / y)| ≤ E := by
  obtain ⟨c, hc, hE⟩ := mertens_first_prefix
  refine ⟨2 * c, by linarith, fun y z hy hyz => ?_⟩
  rw [sum_primesIoc_eq _ hyz, Real.log_div (by linarith) (by linarith)]
  have hy' := abs_le.mp (hE y hy)
  have hz' := abs_le.mp (hE z (by linarith))
  rw [abs_le]
  constructor <;> linarith

private lemma sum_inv_primes_Ioc_sq_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
      ∑ p ∈ (Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤ C := by
  obtain ⟨E, hE_nn, hM⟩ := mertens_first
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + E / Real.log 2 + 1, by linarith [div_nonneg hE_nn hlog2.le], fun y hy2 => ?_⟩
  have hy1 : 1 ≤ y := by linarith
  have hy_le_sq : y ≤ y ^ 2 := by nlinarith
  have hlogy_pos : 0 < Real.log y := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hy2)
  have hterm : ∀ p ∈ (Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime,
      (1 : ℝ) / p ≤ (Real.log p / p) / Real.log y := by
    intro p hp
    rcases mem_primesIoc.mp hp with ⟨hpp, hyp, _⟩
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog_le : Real.log y ≤ Real.log p := Real.log_le_log (by linarith) hyp.le
    rw [le_div_iff₀ hlogy_pos, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hlog_le hp_pos.le
  have hsum_le : ∑ p ∈ (Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
      (∑ p ∈ (Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, Real.log p / p) / Real.log y := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hterm
  have hm_bound := (abs_le.mp (hM y (y ^ 2) hy1 hy_le_sq)).2
  have hdiv_eq : y ^ 2 / y = y := by field_simp
  rw [hdiv_eq] at hm_bound
  have hquot : (∑ p ∈ (Ioc ⌊y⌋₊ ⌊y ^ 2⌋₊).filter Nat.Prime, Real.log p / p) / Real.log y ≤
      1 + E / Real.log y := by
    rw [div_le_iff₀ hlogy_pos]
    have hexp_y : (1 + E / Real.log y) * Real.log y = Real.log y + E := by
      field_simp [hlogy_pos.ne']
    linarith
  have hE_div : E / Real.log y ≤ E / Real.log 2 :=
    div_le_div_of_nonneg_left hE_nn hlog2 (Real.log_le_log (by norm_num) hy2)
  linarith

private lemma mod_pow_succ_eq_p3 {p m s : ℕ} :
    m % p ^ (s + 1) = m % p ^ s + p ^ s * ((m / p ^ s) % p) := by
  rw [pow_succ]
  have h1 := (Nat.div_add_mod (m % (p ^ s * p)) (p ^ s)).symm
  rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod] at h1
  linarith

private lemma carry_at_succ_of_digit_gt_half_p3 {p m s : ℕ} (hp : p.Prime)
    (hodd : p % 2 = 1) (hd : p < 2 * ((m / p ^ s) % p)) :
    s + 1 ∈ (Ico 1 (2 * m + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j)) := by
  have hd_pos : 1 ≤ (m / p ^ s) % p := by omega
  have hdiv_pos : 1 ≤ m / p ^ s := by
    rcases Nat.eq_zero_or_pos (m / p ^ s) with hz | hpos
    · simp [hz] at hd_pos
    · exact hpos
  have hps_le_m : p ^ s ≤ m := by
    have := Nat.mul_le_mul_left (p ^ s) hdiv_pos
    have hle := Nat.mul_div_le m (p ^ s)
    omega
  have hs_lt_pow : s < 2 ^ s := Nat.lt_two_pow_self
  have h2_le_p : 2 ^ s ≤ p ^ s := Nat.pow_le_pow_left hp.two_le s
  have hIco : s + 1 ∈ Ico 1 (2 * m + 1) := mem_Ico.mpr ⟨by omega, by omega⟩
  refine mem_filter.mpr ⟨hIco, ?_⟩
  rw [mod_pow_succ_eq_p3, mul_add, pow_succ]
  have hd_ge : p + 1 ≤ 2 * ((m / p ^ s) % p) := by omega
  have hmul := Nat.mul_le_mul_left (p ^ s) hd_ge
  rw [mul_add, mul_one] at hmul
  have hring : p ^ s * (2 * ((m / p ^ s) % p)) = 2 * (p ^ s * ((m / p ^ s) % p)) := by ring
  rw [hring] at hmul
  have hp_pos : 0 < p ^ s := pow_pos hp.pos s
  omega

private lemma card_mod_hit_le {M Q T : ℕ} (_hQ : 0 < Q) (hcop : Nat.Coprime M Q)
    (R : Finset ℕ) :
    ((Icc 1 T).filter (fun t => (M * t) % Q ∈ R)).card ≤ (T / Q + 1) * R.card := by
  have htarget : (T / Q + 1) * R.card = (range (T / Q + 1) ×ˢ R).card := by
    rw [card_product, card_range]
  rw [htarget]
  refine Finset.card_le_card_of_injOn (fun t => ((t - 1) / Q, (M * t) % Q)) ?_ ?_
  · intro t ht
    simp only [Finset.mem_coe, mem_filter, mem_Icc, mem_product, mem_range] at ht ⊢
    rcases ht with ⟨⟨ht1, htT⟩, hmemR⟩
    refine ⟨?_, hmemR⟩
    have hle : (t - 1) / Q ≤ T / Q := Nat.div_le_div_right (by omega)
    omega
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, mem_filter, mem_Icc] at ht₁ ht₂
    rcases Prod.mk.inj heq with ⟨hdiv, hmodM⟩
    have hm_eq : M * t₁ ≡ M * t₂ [MOD Q] := hmodM
    have ht_mod : t₁ ≡ t₂ [MOD Q] := Nat.ModEq.cancel_left_of_coprime hcop.symm hm_eq
    have ht_sub_mod : (t₁ - 1) % Q = (t₂ - 1) % Q := by
      have h1 : (t₁ - 1) + 1 ≡ (t₂ - 1) + 1 [MOD Q] := by
        rwa [Nat.sub_add_cancel ht₁.1.1, Nat.sub_add_cancel ht₂.1.1]
      exact Nat.ModEq.add_right_cancel' 1 h1
    have hrec₁ := Nat.div_add_mod (t₁ - 1) Q
    have hrec₂ := Nat.div_add_mod (t₂ - 1) Q
    rw [hdiv, ht_sub_mod] at hrec₁
    have hsub_eq : t₁ - 1 = t₂ - 1 := hrec₁.symm.trans hrec₂
    have hge₁ := ht₁.1.1
    have hge₂ := ht₂.1.1
    omega

private lemma digit_shift_eq {p a b d s : ℕ} (hp : 0 < p) (hsd : s < d) :
    ((a + p ^ d * b) / p ^ s) % p = (a / p ^ s) % p := by
  have hd_eq : d = s + ((d - s - 1) + 1) := by omega
  have hmul : a + p ^ d * b = a + p ^ s * (p ^ ((d - s - 1) + 1) * b) := by
    conv_lhs => rw [hd_eq, pow_add, mul_assoc]
  rw [hmul, Nat.add_mul_div_left _ _ (pow_pos hp s), pow_succ', mul_assoc,
    Nat.add_mul_mod_self_left]

private lemma sum_half_pow_high_digits {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (d : ℕ) :
    ∑ u ∈ range (p ^ d),
      ((1 / 2 : ℝ)) ^ (((range d).filter (fun s => p < 2 * ((u / p ^ s) % p))).card) ≤
      ((4 / 5 : ℝ) * p) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let M : ℕ := p ^ d
    have hM_pos : 0 < M := pow_pos hp.pos d
    have hbij : ∑ u ∈ range (p ^ (d + 1)),
        ((1 / 2 : ℝ)) ^ (((range (d + 1)).filter (fun s => p < 2 * ((u / p ^ s) % p))).card) =
        ∑ ab ∈ range M ×ˢ range p,
          (((1 / 2 : ℝ)) ^ (((range d).filter (fun s => p < 2 * ((ab.1 / p ^ s) % p))).card) *
            (if p < 2 * ab.2 then (1 / 2 : ℝ) else 1)) := by
      symm
      refine Finset.sum_bij' (fun ab _ => ab.1 + M * ab.2) (fun u _ => (u % M, u / M))
        ?_ ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        rcases mem_product.mp hab with ⟨ha, hb⟩
        have ha' : a < M := mem_range.mp ha
        have hb' : b < p := mem_range.mp hb
        have hmul := Nat.mul_le_mul_left M (show b + 1 ≤ p by omega)
        rw [mem_range, pow_succ]
        dsimp [M] at *
        nlinarith
      · intro u hu
        have hu' : u < M * p := by simpa [M, pow_succ] using mem_range.mp hu
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt u hM_pos),
          mem_range.mpr ((Nat.div_lt_iff_lt_mul hM_pos).mpr (by linarith))⟩
      · rintro ⟨a, b⟩ hab
        have ha' : a < M := mem_range.mp (mem_product.mp hab).1
        ext
        · exact (Nat.add_mul_mod_self_left a M b).trans (Nat.mod_eq_of_lt ha')
        · simp [Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt ha']
      · intro u _
        exact Nat.mod_add_div u M
      · rintro ⟨a, b⟩ hab
        dsimp only
        rcases mem_product.mp hab with ⟨ha, hb⟩
        have ha' : a < M := mem_range.mp ha
        have hb' : b < p := mem_range.mp hb
        have hrange_ins : range (d + 1) = insert d (range d) := by
          ext s; simp; omega
        have hlow_eq : (range d).filter (fun s => p < 2 * (((a + M * b) / p ^ s) % p)) =
            (range d).filter (fun s => p < 2 * ((a / p ^ s) % p)) := by
          refine Finset.filter_congr fun s hs => ?_
          dsimp [M]
          rw [digit_shift_eq hp.pos (mem_range.mp hs)]
        have htop_div : ((a + M * b) / p ^ d) % p = b := by
          change ((a + M * b) / M) % p = b
          rw [Nat.add_mul_div_left _ _ hM_pos, Nat.div_eq_of_lt ha', zero_add, Nat.mod_eq_of_lt hb']
        rw [hrange_ins, Finset.filter_insert, htop_div, hlow_eq]
        split_ifs with htop
        · rw [Finset.card_insert_of_notMem (by simp), pow_succ]
        · rw [mul_one]
    rw [hbij, Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul (range M)
      (fun x => ((1 / 2 : ℝ)) ^ (((range d).filter (fun s => p < 2 * ((x / p ^ s) % p))).card))
      (∑ b ∈ range p, if p < 2 * b then (1 / 2 : ℝ) else 1)]
    have hstep_b : ∑ b ∈ range p, (if p < 2 * b then (1 / 2 : ℝ) else 1) ≤ (4 / 5 : ℝ) * p := by
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      let h : ℕ := p / 2
      have hp_eq : p = 2 * h + 1 := by omega
      have hh2 : 2 ≤ h := by omega
      have hsplit : range p = Ico 0 (h + 1) ∪ Ico (h + 1) (2 * h + 1) := by
        rw [hp_eq, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      have hdisj : Disjoint (Ico 0 (h + 1)) (Ico (h + 1) (2 * h + 1)) := by
        apply Finset.disjoint_left.mpr
        intro x hx1 hx2
        have := (mem_Ico.mp hx1).2
        have := (mem_Ico.mp hx2).1
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have hs1 : ∑ b ∈ Ico 0 (h + 1), (if p < 2 * b then (1 / 2 : ℝ) else 1) = (h + 1 : ℝ) := by
        have hcongr : ∀ b ∈ Ico 0 (h + 1), (if p < 2 * b then (1 / 2 : ℝ) else 1) = 1 := by
          intro b hb
          have := (mem_Ico.mp hb).2
          rw [if_neg (by omega)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
        push_cast; ring
      have hs2 : ∑ b ∈ Ico (h + 1) (2 * h + 1), (if p < 2 * b then (1 / 2 : ℝ) else 1) =
          (h : ℝ) * (1 / 2 : ℝ) := by
        have hcongr : ∀ b ∈ Ico (h + 1) (2 * h + 1),
            (if p < 2 * b then (1 / 2 : ℝ) else 1) = (1 / 2 : ℝ) := by
          intro b hb
          have := (mem_Ico.mp hb).1
          rw [if_pos (by omega)]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
          show 2 * h + 1 - (h + 1) = h by omega, nsmul_eq_mul]
      rw [hs1, hs2, hp_eq]
      push_cast
      have hh2_R : (2 : ℝ) ≤ h := by exact_mod_cast hh2
      linarith
    have hsum_nn : 0 ≤ ∑ x ∈ range M,
        ((1 / 2 : ℝ)) ^ (((range d).filter (fun s => p < 2 * ((x / p ^ s) % p))).card) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hmul_le : (∑ x ∈ range M,
          ((1 / 2 : ℝ)) ^ (((range d).filter (fun s => p < 2 * ((x / p ^ s) % p))).card)) *
        (∑ b ∈ range p, (if p < 2 * b then (1 / 2 : ℝ) else 1)) ≤
        ((4 / 5 : ℝ) * p) ^ d * ((4 / 5 : ℝ) * p) :=
      mul_le_mul ih hstep_b
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    simpa [M, pow_succ] using hmul_le

private lemma bad_cofactors_card_le {p d r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (((range (p ^ d)).filter
        (fun u => ((range d).filter (fun s => p < 2 * ((u / p ^ s) % p))).card < r)).card : ℝ) ≤
      (2 : ℝ) ^ r * (4 / 5 : ℝ) ^ d * (p : ℝ) ^ d := by
  let Bad := (range (p ^ d)).filter
    (fun u => ((range d).filter (fun s => p < 2 * ((u / p ^ s) % p))).card < r)
  have hlow : ∀ u ∈ Bad, ((1 / 2 : ℝ)) ^ r ≤
      ((1 / 2 : ℝ)) ^ (((range d).filter (fun s => p < 2 * ((u / p ^ s) % p))).card) := by
    intro u hu
    have hlt : ((range d).filter (fun s => p < 2 * ((u / p ^ s) % p))).card < r :=
      (mem_filter.mp hu).2
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
  have hmarkov : (Bad.card : ℝ) * ((1 / 2 : ℝ)) ^ r ≤ ((4 / 5 : ℝ) * p) ^ d := by
    calc (Bad.card : ℝ) * ((1 / 2 : ℝ)) ^ r
        = ∑ _u ∈ Bad, ((1 / 2 : ℝ)) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Bad,
            ((1 / 2 : ℝ)) ^ (((range d).filter (fun s => p < 2 * ((u / p ^ s) % p))).card) :=
          Finset.sum_le_sum hlow
      _ ≤ ∑ u ∈ range (p ^ d),
            ((1 / 2 : ℝ)) ^ (((range d).filter (fun s => p < 2 * ((u / p ^ s) % p))).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ ((4 / 5 : ℝ) * p) ^ d := sum_half_pow_high_digits hp hp5 d
  have hmul := mul_le_mul_of_nonneg_left hmarkov (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ r)
  have hcancel : (2 : ℝ) ^ r * ((Bad.card : ℝ) * ((1 / 2 : ℝ)) ^ r) = (Bad.card : ℝ) := by
    calc (2 : ℝ) ^ r * ((Bad.card : ℝ) * ((1 / 2 : ℝ)) ^ r)
        = (Bad.card : ℝ) * ((2 * (1 / 2 : ℝ)) ^ r) := by rw [mul_pow]; ring
      _ = (Bad.card : ℝ) := by norm_num
  rw [hcancel, mul_pow] at hmul
  dsimp [Bad] at hmul
  linarith

private lemma geom_sum_inv_pow_le {p : ℕ} (hp3 : 3 ≤ p) (r : ℕ) :
    ∑ v ∈ Ico 1 r, (1 / (p : ℝ)) ^ v ≤ 2 / (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp3_R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp; positivity
  · have haux : ∀ m : ℕ, 1 ≤ m →
        ∑ v ∈ Ico 1 m, (1 / (p : ℝ)) ^ v ≤
          (3 / 2 : ℝ) / (p : ℝ) - (3 / 2 : ℝ) * (1 / (p : ℝ)) ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        simp only [Ico_self, sum_empty, pow_one]
        have hstep : (3 / 2 : ℝ) * (1 / (p : ℝ)) = (3 / 2 : ℝ) / (p : ℝ) := by ring
        linarith
      | succ m hm ihm =>
        rw [Finset.sum_Ico_succ_top hm]
        have hpow_pos : 0 ≤ (1 / (p : ℝ)) ^ m := by positivity
        have h3p : (3 / 2 : ℝ) * (1 / (p : ℝ)) ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ hp_pos]
          linarith
        have hmul_pow : ((3 / 2 : ℝ) * (1 / (p : ℝ))) * (1 / (p : ℝ)) ^ m ≤
            (1 / 2 : ℝ) * (1 / (p : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right h3p hpow_pos
        have hrw : (3 / 2 : ℝ) * (1 / (p : ℝ)) ^ (m + 1) =
            ((3 / 2 : ℝ) * (1 / (p : ℝ))) * (1 / (p : ℝ)) ^ m := by rw [pow_succ]; ring
        linarith
    have h1 := haux r hr1
    have hnn : 0 ≤ (3 / 2 : ℝ) * (1 / (p : ℝ)) ^ r := by positivity
    have hle2 : (3 / 2 : ℝ) / (p : ℝ) ≤ 2 / (p : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hp_pos.le
    linarith

private lemma bad_t_at_prime_le {k i T p L : ℕ} (hk : 17 ≤ k) (hik : i ≤ k)
    (hp : p.Prime) (hp2k : 2 * k < p) (hL32 : 32 ≤ L) (hpL : p ^ L ≤ T) :
    let M := ∏ q ∈ Nat.primesLE (2 * k), q ^ ((k + 1) ^ 2)
    let r := L / 16
    (((Icc 1 T).filter (fun t =>
      p ∣ (M * t - 1 - i) ∧
        ((Ico 1 (2 * ((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) + 1)).filter
          (fun j => p ^ j ≤ 2 * (((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) % p ^ j))).card <
          padicValNat p (M * t - 1 - i))).card : ℝ) ≤
      2 * (T : ℝ) / (p : ℝ) ^ r + 4 * (T : ℝ) * (1 / 2 : ℝ) ^ r / (p : ℝ) := by
  intro M r
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  let d : ℕ := 8 * r
  have hrd_le : r + d ≤ L := by dsimp [d, r]; omega
  have hM_cop_p : Nat.Coprime M p := by
    dsimp [M]
    apply Nat.Coprime.prod_left
    intro q hq
    rcases Nat.mem_primesLE.mp hq with ⟨hq_le, hqp⟩
    have hne : q ≠ p := by omega
    exact ((hqp.coprime_iff_not_dvd.mpr fun hdvd =>
      hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdvd)).pow_left _)
  have h2_mem : 2 ∈ Nat.primesLE (2 * k) := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (Nat.mem_primesLE.mp hq).2.pos _
  have hM_gt : k + 2 ≤ M := by
    have h2_le : 2 ^ ((k + 1) ^ 2) ≤ M :=
      Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem (fun q => q ^ ((k + 1) ^ 2)) h2_mem)
    have hpow : (k + 1) ^ 2 < 2 ^ ((k + 1) ^ 2) := Nat.lt_two_pow_self
    have hsq : k + 2 ≤ (k + 1) ^ 2 := by nlinarith
    omega
  let BadCof := (range (p ^ d)).filter
    (fun u₀ => ((range d).filter (fun s => p < 2 * ((u₀ / p ^ s) % p))).card < r)
  let HighVal := (Icc 1 T).filter (fun t => (M * t) % p ^ r ∈ ({(i + 1) % p ^ r} : Finset ℕ))
  let LowVal : ℕ → Finset ℕ := fun v =>
    (Icc 1 T).filter (fun t =>
      (M * t) % p ^ (v + d) ∈ BadCof.image (fun u₀ => (p ^ v * u₀ + (i + 1)) % p ^ (v + d)))
  let Target := (Icc 1 T).filter (fun t =>
    p ∣ (M * t - 1 - i) ∧
      ((Ico 1 (2 * ((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) + 1)).filter
        (fun j => p ^ j ≤ 2 * (((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) % p ^ j))).card <
        padicValNat p (M * t - 1 - i))
  have hsub_union : Target ⊆ HighVal ∪ (Ico 1 r).biUnion LowVal := by
    intro t ht
    rcases mem_filter.mp ht with ⟨ht_Icc, hdvd, hfail⟩
    have ht1 : 1 ≤ t := (mem_Icc.mp ht_Icc).1
    let N : ℕ := M * t - 1 - i
    have hMt_ge : k + 2 ≤ M * t := by nlinarith
    have hN_pos : 0 < N := by dsimp [N]; omega
    have hMt_eq : M * t = N + (i + 1) := by dsimp [N]; omega
    let v : ℕ := padicValNat p N
    have hv_ge1 : 1 ≤ v := one_le_padicValNat_of_dvd hN_pos.ne' hdvd
    by_cases hvr : r ≤ v
    · apply mem_union_left
      refine mem_filter.mpr ⟨ht_Icc, ?_⟩
      have hdvd_pr : p ^ r ∣ N := (padicValNat_dvd_iff_le hN_pos.ne').mpr hvr
      obtain ⟨w, hw⟩ := hdvd_pr
      rw [hMt_eq, hw, Nat.add_comm _ (i + 1), Nat.add_mul_mod_self_left]
      exact mem_singleton_self _
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨v, mem_Ico.mpr ⟨hv_ge1, by omega⟩, ?_⟩
      refine mem_filter.mpr ⟨ht_Icc, ?_⟩
      let u : ℕ := N / p ^ v
      have hpv_dvd : p ^ v ∣ N := pow_padicValNat_dvd
      have hN_eq : p ^ v * u = N := Nat.mul_div_cancel' hpv_dvd
      let u₀ : ℕ := u % p ^ d
      have hu₀_mem : u₀ ∈ BadCof := by
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u (pow_pos hp.pos d)), ?_⟩
        have hdig_eq : (range d).filter (fun s => p < 2 * ((u₀ / p ^ s) % p)) =
            (range d).filter (fun s => p < 2 * ((u / p ^ s) % p)) := by
          refine Finset.filter_congr fun s hs => ?_
          have hu_split : u = u₀ + p ^ d * (u / p ^ d) := (Nat.mod_add_div u (p ^ d)).symm
          conv_rhs => rw [hu_split, digit_shift_eq hp.pos (mem_range.mp hs)]
        rw [hdig_eq]
        have hinj : (((range d).filter (fun s => p < 2 * ((u / p ^ s) % p))).card) ≤
            ((Ico 1 (2 * u + 1)).filter (fun j => p ^ j ≤ 2 * (u % p ^ j))).card := by
          refine Finset.card_le_card_of_injOn (fun s => s + 1) ?_ (fun a _ b _ h => by dsimp at h; omega)
          intro s hs
          simp only [Finset.mem_coe, mem_filter] at hs
          exact carry_at_succ_of_digit_gt_half_p3 hp hodd hs.2
        change ((Ico 1 (2 * u + 1)).filter (fun j => p ^ j ≤ 2 * (u % p ^ j))).card < v at hfail
        omega
      refine mem_image.mpr ⟨u₀, hu₀_mem, ?_⟩
      have hu_split : u = u₀ + p ^ d * (u / p ^ d) := (Nat.mod_add_div u (p ^ d)).symm
      have hMt_mod : M * t = (p ^ v * u₀ + (i + 1)) + p ^ (v + d) * (u / p ^ d) := by
        calc M * t = p ^ v * u + (i + 1) := by rw [hMt_eq, hN_eq]
          _ = p ^ v * (u₀ + p ^ d * (u / p ^ d)) + (i + 1) := by rw [← hu_split]
          _ = (p ^ v * u₀ + (i + 1)) + p ^ (v + d) * (u / p ^ d) := by rw [pow_add]; ring
      rw [hMt_mod, Nat.add_mul_mod_self_left]
  have hcard_union : (Target.card : ℝ) ≤ (HighVal.card : ℝ) + ∑ v ∈ Ico 1 r, ((LowVal v).card : ℝ) := by
    have hnat : Target.card ≤ HighVal.card + ∑ v ∈ Ico 1 r, (LowVal v).card :=
      (Finset.card_le_card hsub_union).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact_mod_cast hnat
  have hhigh_le : (HighVal.card : ℝ) ≤ 2 * (T : ℝ) / (p : ℝ) ^ r := by
    have h1 := card_mod_hit_le (T := T) (pow_pos hp.pos r) (hM_cop_p.pow_right r) {(i + 1) % p ^ r}
    rw [card_singleton, mul_one] at h1
    have hpr_le_T : p ^ r ≤ T := (Nat.pow_le_pow_right hp.pos (by omega : r ≤ L)).trans hpL
    have hpr_pos : (0 : ℝ) < (p : ℝ) ^ r := by positivity
    have hdiv_le : ((T / p ^ r : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ r := by
      simpa using (Nat.cast_div_le (m := T) (n := p ^ r) (α := ℝ))
    have hone_le : (1 : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ r :=
      (one_le_div hpr_pos).mpr (by exact_mod_cast hpr_le_T)
    have h1R : (HighVal.card : ℝ) ≤ ((T / p ^ r : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    have h2div : (T : ℝ) / (p : ℝ) ^ r + (T : ℝ) / (p : ℝ) ^ r = 2 * (T : ℝ) / (p : ℝ) ^ r := by ring
    linarith
  have hlow_term : ∀ v ∈ Ico 1 r,
      ((LowVal v).card : ℝ) ≤ 2 * (T : ℝ) * (1 / 2 : ℝ) ^ r * (1 / (p : ℝ)) ^ v := by
    intro v hv
    have hv_lt : v < r := (mem_Ico.mp hv).2
    have hvd_le_L : v + d ≤ L := by omega
    have hpvd_le_T : p ^ (v + d) ≤ T := (Nat.pow_le_pow_right hp.pos hvd_le_L).trans hpL
    have h1 := card_mod_hit_le (T := T) (pow_pos hp.pos (v + d)) (hM_cop_p.pow_right (v + d))
      (BadCof.image (fun u₀ => (p ^ v * u₀ + (i + 1)) % p ^ (v + d)))
    have himg : (BadCof.image (fun u₀ => (p ^ v * u₀ + (i + 1)) % p ^ (v + d))).card ≤ BadCof.card :=
      Finset.card_image_le
    have h1' : (LowVal v).card ≤ (T / p ^ (v + d) + 1) * BadCof.card :=
      h1.trans (Nat.mul_le_mul_left _ himg)
    have hpvd_pos : (0 : ℝ) < (p : ℝ) ^ (v + d) := by positivity
    have hdiv_le : ((T / p ^ (v + d) : ℕ) : ℝ) + 1 ≤ 2 * (T : ℝ) / (p : ℝ) ^ (v + d) := by
      have hd1 : ((T / p ^ (v + d) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (v + d) := by
        simpa using (Nat.cast_div_le (m := T) (n := p ^ (v + d)) (α := ℝ))
      have hd2 : (1 : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (v + d) :=
        (one_le_div hpvd_pos).mpr (by exact_mod_cast hpvd_le_T)
      have h2div : (T : ℝ) / (p : ℝ) ^ (v + d) + (T : ℝ) / (p : ℝ) ^ (v + d) =
          2 * (T : ℝ) / (p : ℝ) ^ (v + d) := by ring
      linarith
    have hbad_R : (BadCof.card : ℝ) ≤ (2 : ℝ) ^ r * (4 / 5 : ℝ) ^ d * (p : ℝ) ^ d :=
      bad_cofactors_card_le hp hp5
    have hbase_half : (2 : ℝ) ^ r * (4 / 5 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ r := by
      dsimp [d]
      rw [pow_mul (4 / 5 : ℝ) 8 r, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) r
    have hbad_R' : (BadCof.card : ℝ) ≤ (1 / 2 : ℝ) ^ r * (p : ℝ) ^ d := by
      calc (BadCof.card : ℝ) ≤ ((2 : ℝ) ^ r * (4 / 5 : ℝ) ^ d) * (p : ℝ) ^ d := hbad_R
        _ ≤ (1 / 2 : ℝ) ^ r * (p : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hbase_half (by positivity)
    have h1R : ((LowVal v).card : ℝ) ≤ (((T / p ^ (v + d) : ℕ) : ℝ) + 1) * (BadCof.card : ℝ) := by
      exact_mod_cast h1'
    have hprod_le : (((T / p ^ (v + d) : ℕ) : ℝ) + 1) * (BadCof.card : ℝ) ≤
        (2 * (T : ℝ) / (p : ℝ) ^ (v + d)) * ((1 / 2 : ℝ) ^ r * (p : ℝ) ^ d) :=
      mul_le_mul hdiv_le hbad_R' (Nat.cast_nonneg _) (by positivity)
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hpd_ne : (p : ℝ) ^ d ≠ 0 := pow_ne_zero d hp_ne
    have hpv_ne : (p : ℝ) ^ v ≠ 0 := pow_ne_zero v hp_ne
    have hsimp : (2 * (T : ℝ) / (p : ℝ) ^ (v + d)) * ((1 / 2 : ℝ) ^ r * (p : ℝ) ^ d) =
        2 * (T : ℝ) * (1 / 2 : ℝ) ^ r * (1 / (p : ℝ)) ^ v := by
      simp only [pow_add, one_div_pow]
      field_simp [hpd_ne, hpv_ne]
    exact h1R.trans (hprod_le.trans_eq hsimp)
  have hlow_sum : ∑ v ∈ Ico 1 r, ((LowVal v).card : ℝ) ≤
      4 * (T : ℝ) * (1 / 2 : ℝ) ^ r / (p : ℝ) := by
    calc ∑ v ∈ Ico 1 r, ((LowVal v).card : ℝ)
        ≤ ∑ v ∈ Ico 1 r, (2 * (T : ℝ) * (1 / 2 : ℝ) ^ r * (1 / (p : ℝ)) ^ v) :=
          Finset.sum_le_sum hlow_term
      _ = 2 * (T : ℝ) * (1 / 2 : ℝ) ^ r * (∑ v ∈ Ico 1 r, (1 / (p : ℝ)) ^ v) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (T : ℝ) * (1 / 2 : ℝ) ^ r * (2 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (geom_sum_inv_pow_le (by omega) r) (by positivity)
      _ = 4 * (T : ℝ) * (1 / 2 : ℝ) ^ r / (p : ℝ) := by ring
  linarith

private lemma sum_inv_sq_Ioc_le {A B : ℕ} (hA : 1 ≤ A) :
    ∑ n ∈ Ioc A B, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (A : ℝ) := by
  by_cases hAB : A ≤ B
  · have haux : ∀ m : ℕ, A ≤ m →
        ∑ n ∈ Ioc A m, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (A : ℝ) - 1 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ihm =>
        rw [Finset.sum_Ioc_succ_top hm]
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
        have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
    have h1 := haux B hAB
    have hB_nn : 0 ≤ 1 / (B : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma geom_half_tail_le (a b : ℕ) :
    ∑ r ∈ Ico a b, (1 / 2 : ℝ) ^ r ≤ 2 * (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have haux : ∀ m : ℕ, a ≤ m →
        ∑ r ∈ Ico a m, (1 / 2 : ℝ) ^ r ≤ 2 * (1 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ihm =>
        rw [Finset.sum_Ico_succ_top hm, pow_succ]
        linarith
    have h1 := haux b hab
    have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ b := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

set_option maxHeartbeats 800000 in
private theorem polynomial_cutoff_sieve {k : ℕ} (hk : 17 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    let M := ∏ q ∈ Nat.primesLE (2 * k), q ^ ((k + 1) ^ 2)
    ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ T : ℕ in atTop,
      (((Icc 1 T).filter (fun t =>
        (∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ p ^ D ≤ T ∧ p ∣ (M * t - 1 - i) ∧
          ((Ico 1 (2 * ((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) + 1)).filter
            (fun j => p ^ j ≤ 2 * (((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) % p ^ j))).card <
            padicValNat p (M * t - 1 - i)) ∨
        (∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ T < p ^ D ∧ p ^ 2 ∣ (M * t - 1 - i)))).card : ℝ) <
        ε * (T : ℝ) := by
  intro M
  obtain ⟨C_M, hCM_ge1, hCM⟩ := sum_inv_primes_Ioc_sq_le
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  -- Choose m₀ ≥ 8 so that (k + 1) * 8 * C_M * (1 / 2) ^ (2 * m₀) < ε / 4
  obtain ⟨m₀_raw, hm₀_pow⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (by positivity : 0 < 32 * ((k + 1 : ℕ) : ℝ) * C_M)) (by norm_num : (1 / 2 : ℝ) < 1)
  let m₀ : ℕ := max 8 m₀_raw
  let D : ℕ := 32 * m₀
  have hD_ge256 : 256 ≤ D := by dsimp [D, m₀]; omega
  have hm₀_tail : ((k + 1 : ℕ) : ℝ) * (8 * C_M * (1 / 2 : ℝ) ^ (2 * m₀)) < ε / 4 := by
    have hle_pow : (1 / 2 : ℝ) ^ (2 * m₀) ≤ (1 / 2 : ℝ) ^ m₀_raw :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [m₀]; omega)
    have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hle_pow hm₀_pow)
      (by positivity : 0 < 8 * ((k + 1 : ℕ) : ℝ) * C_M)
    have hsimp : 8 * ((k + 1 : ℕ) : ℝ) * C_M * (ε / (32 * ((k + 1 : ℕ) : ℝ) * C_M)) = ε / 4 := by
      have hCM_ne : C_M ≠ 0 := by linarith
      field_simp [hk1_pos.ne', hCM_ne]
      ring
    linarith
  let P₁ : ℕ := ⌈16 * ((k + 1 : ℕ) : ℝ) / ε⌉₊ + 2
  let Q₁ : ℕ := ⌈16 * ((k + 1 : ℕ) : ℝ) * (P₁ : ℝ) / ε⌉₊ + 1
  let Z₀ : ℕ := max (2 * k + 1) (⌈8 * ((k + 1 : ℕ) : ℝ) / ε⌉₊ + 2)
  let T_sq_bound : ℕ := ⌈64 * ((k + 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) / ε ^ 2⌉₊ + 2
  refine ⟨D, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (Q₁ ^ 17), eventually_ge_atTop (Z₀ ^ D),
    eventually_ge_atTop T_sq_bound, eventually_ge_atTop 4] with T hT_Q1 hT_Z0 hT_sq hT_ge4
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h2_mem : 2 ∈ Nat.primesLE (2 * k) := Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩
  have hM_pos : 0 < M := Finset.prod_pos fun q hq => pow_pos (Nat.mem_primesLE.mp hq).2.pos _
  have hM_gt : k + 2 ≤ M := by
    have h2_le : 2 ^ ((k + 1) ^ 2) ≤ M :=
      Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem (fun q => q ^ ((k + 1) ^ 2)) h2_mem)
    have hpow : (k + 1) ^ 2 < 2 ^ ((k + 1) ^ 2) := Nat.lt_two_pow_self
    have hsq : k + 2 ≤ (k + 1) ^ 2 := by nlinarith
    omega
  have hM_cop_gt : ∀ {p : ℕ}, p.Prime → 2 * k < p → Nat.Coprime M p := by
    intro p hp hp2k
    dsimp [M]
    apply Nat.Coprime.prod_left
    intro q hq
    rcases Nat.mem_primesLE.mp hq with ⟨hq_le, hqp⟩
    have hne : q ≠ p := by omega
    exact ((hqp.coprime_iff_not_dvd.mpr fun hdvd =>
      hne ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdvd)).pow_left _)
  let BadLowSet := (Icc 1 T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ p ^ D ≤ T ∧ p ∣ (M * t - 1 - i) ∧
      ((Ico 1 (2 * ((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) + 1)).filter
        (fun j => p ^ j ≤ 2 * (((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) % p ^ j))).card <
        padicValNat p (M * t - 1 - i))
  let BadSqSet := (Icc 1 T).filter (fun t =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ T < p ^ D ∧ p ^ 2 ∣ (M * t - 1 - i))
  -- Part A: BadSqSet.card < (ε / 2) * T
  have hBadSq_lt : (BadSqSet.card : ℝ) < (ε / 2) * (T : ℝ) := by
    let P_sq := (Ioc Z₀ (Nat.sqrt (M * T))).filter Nat.Prime
    let HitSq : ℕ → ℕ → Finset ℕ := fun i p =>
      (Icc 1 T).filter (fun t => (M * t) % p ^ 2 ∈ ({(i + 1) % p ^ 2} : Finset ℕ))
    have hsub : BadSqSet ⊆ (range (k + 1)).biUnion (fun i => P_sq.biUnion (HitSq i)) := by
      intro t ht
      rcases mem_filter.mp ht with ⟨ht_Icc, i, hik, p, hp, hpD_gt, hp2_dvd⟩
      rcases mem_Icc.mp ht_Icc with ⟨ht1, htT⟩
      have hZ_lt_p : Z₀ < p := by
        by_contra! hple
        exact (not_le_of_gt hpD_gt) ((Nat.pow_le_pow_left hple D).trans hT_Z0)
      have hMt_ge : k + 2 ≤ M * t := by nlinarith
      have hN_pos : 0 < M * t - 1 - i := by omega
      have hp2_le : p ^ 2 ≤ M * T :=
        (Nat.le_of_dvd hN_pos hp2_dvd).trans (by have := Nat.mul_le_mul_left M htT; omega)
      have hp_le_sqrt : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
      refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨p,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hZ_lt_p, hp_le_sqrt⟩, hp⟩, ?_⟩⟩
      refine mem_filter.mpr ⟨ht_Icc, ?_⟩
      obtain ⟨w, hw⟩ := hp2_dvd
      have hMt_eq : M * t = (M * t - 1 - i) + (i + 1) := by omega
      rw [hMt_eq, hw, Nat.add_comm _ (i + 1), Nat.add_mul_mod_self_left]
      exact mem_singleton_self _
    have hcard_le : (BadSqSet.card : ℝ) ≤
        ∑ i ∈ range (k + 1), ∑ p ∈ P_sq, ((HitSq i p).card : ℝ) := by
      have hnat : BadSqSet.card ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P_sq, (HitSq i p).card :=
        (Finset.card_le_card hsub).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      exact_mod_cast hnat
    have hinner_le : ∀ i ∈ range (k + 1),
        ∑ p ∈ P_sq, ((HitSq i p).card : ℝ) ≤ (T : ℝ) / (Z₀ : ℝ) + (Nat.sqrt (M * T) : ℝ) := by
      intro i _
      have hterm : ∀ p ∈ P_sq, ((HitSq i p).card : ℝ) ≤ (T : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) + 1 := by
        intro p hp_mem
        rcases mem_filter.mp hp_mem with ⟨hp_Ioc, hp⟩
        have hZ_lt : Z₀ < p := (mem_Ioc.mp hp_Ioc).1
        have hp2k : 2 * k < p := by
          have hle_z : 2 * k + 1 ≤ Z₀ := le_max_left _ _
          omega
        have h1 := card_mod_hit_le (T := T) (pow_pos hp.pos 2)
          ((hM_cop_gt hp hp2k).pow_right 2) {(i + 1) % p ^ 2}
        rw [card_singleton, mul_one] at h1
        have h1R : ((HitSq i p).card : ℝ) ≤ ((T / p ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have hd_le : ((T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ 2 := by
          have h := (Nat.cast_div_le (m := T) (n := p ^ 2) (α := ℝ))
          rwa [Nat.cast_pow] at h
        linarith [show (T : ℝ) / (p : ℝ) ^ 2 = (T : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) by ring]
      have hsum1 := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum1
      have hsq_tail : ∑ p ∈ P_sq, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (Z₀ : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
          (sum_inv_sq_Ioc_le (by dsimp [Z₀]; omega))
      have hcard_P : (P_sq.card : ℝ) ≤ (Nat.sqrt (M * T) : ℝ) := by
        have hc : P_sq.card ≤ (Ioc Z₀ (Nat.sqrt (M * T))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        rw [Nat.card_Ioc] at hc
        have hc2 : P_sq.card ≤ Nat.sqrt (M * T) := hc.trans (Nat.sub_le _ _)
        exact_mod_cast hc2
      have hmul_T := mul_le_mul_of_nonneg_left hsq_tail hT_pos.le
      linarith [show (T : ℝ) * (1 / (Z₀ : ℝ)) = (T : ℝ) / (Z₀ : ℝ) by ring]
    have htot_le : (BadSqSet.card : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (Z₀ : ℝ) + (Nat.sqrt (M * T) : ℝ)) := by
      refine hcard_le.trans ?_
      calc ∑ i ∈ range (k + 1), ∑ p ∈ P_sq, ((HitSq i p).card : ℝ)
          ≤ ∑ _i ∈ range (k + 1), ((T : ℝ) / (Z₀ : ℝ) + (Nat.sqrt (M * T) : ℝ)) :=
            Finset.sum_le_sum hinner_le
        _ = ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (Z₀ : ℝ) + (Nat.sqrt (M * T) : ℝ)) := by
            rw [Finset.sum_const, card_range, nsmul_eq_mul]
    have hZ_gt : 8 * ((k + 1 : ℕ) : ℝ) / ε < (Z₀ : ℝ) := by
      have hle_max : ⌈8 * ((k + 1 : ℕ) : ℝ) / ε⌉₊ + 2 ≤ Z₀ := le_max_right _ _
      have hceil : 8 * ((k + 1 : ℕ) : ℝ) / ε ≤ (⌈8 * ((k + 1 : ℕ) : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hle_R : (⌈8 * ((k + 1 : ℕ) : ℝ) / ε⌉₊ : ℝ) + 2 ≤ (Z₀ : ℝ) := by exact_mod_cast hle_max
      linarith
    have hpart1 : ((k + 1 : ℕ) : ℝ) * ((T : ℝ) / (Z₀ : ℝ)) < (ε / 4) * (T : ℝ) := by
      have hZ_pos : (0 : ℝ) < Z₀ := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hZ_pos]
      have hmul := mul_lt_mul_of_pos_right hZ_gt hε
      rw [div_mul_cancel₀ _ hε.ne'] at hmul
      nlinarith
    have hpart2 : ((k + 1 : ℕ) : ℝ) * (Nat.sqrt (M * T) : ℝ) < (ε / 4) * (T : ℝ) := by
      have hsq_nat : (Nat.sqrt (M * T)) ^ 2 ≤ M * T := by
        simpa [sq] using Nat.sqrt_le (M * T)
      have hsq_R : ((Nat.sqrt (M * T) : ℝ)) ^ 2 ≤ (M : ℝ) * (T : ℝ) := by exact_mod_cast hsq_nat
      have hT_gt_bd : 64 * ((k + 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) / ε ^ 2 < (T : ℝ) := by
        have hceil := Nat.le_ceil (64 * ((k + 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) / ε ^ 2)
        have hcast : ((T_sq_bound : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_sq
        dsimp [T_sq_bound] at hcast
        rw [Nat.cast_add, Nat.cast_ofNat] at hcast
        linarith
      have hT_mul_eps : 64 * ((k + 1 : ℕ) : ℝ) ^ 2 * (M : ℝ) < ε ^ 2 * (T : ℝ) := by
        have hm := (div_lt_iff₀ (pow_pos hε 2)).mp hT_gt_bd
        linarith
      by_contra! hge
      have hsq_lhs : ((ε / 4) * (T : ℝ)) ^ 2 ≤ (((k + 1 : ℕ) : ℝ) * (Nat.sqrt (M * T) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      have hrhs_le : (((k + 1 : ℕ) : ℝ) * (Nat.sqrt (M * T) : ℝ)) ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) ^ 2 * ((M : ℝ) * (T : ℝ)) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hsq_R (by positivity)
      nlinarith
    linarith
  -- Part B: BadLowSet.card < (ε / 2) * T
  have hBadLow_lt : (BadLowSet.card : ℝ) < (ε / 2) * (T : ℝ) := by
    let P_low := (Ioc (2 * k) T).filter (fun p => p.Prime ∧ p ^ D ≤ T)
    let BadAt : ℕ → ℕ → Finset ℕ := fun i p =>
      (Icc 1 T).filter (fun t =>
        p ∣ (M * t - 1 - i) ∧
          ((Ico 1 (2 * ((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) + 1)).filter
            (fun j => p ^ j ≤ 2 * (((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) % p ^ j))).card <
            padicValNat p (M * t - 1 - i))
    have hsub : BadLowSet ⊆ (range (k + 1)).biUnion (fun i => P_low.biUnion (BadAt i)) := by
      intro t ht
      rcases mem_filter.mp ht with ⟨ht_Icc, i, hik, p, hp, hp2k, hpD, hdvd, hfail⟩
      have hp_le_T : p ≤ T := (Nat.le_self_pow (by omega : D ≠ 0) p).trans hpD
      exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨p,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp2k, hp_le_T⟩, hp, hpD⟩,
        mem_filter.mpr ⟨ht_Icc, hdvd, hfail⟩⟩⟩
    have hcard_le : (BadLowSet.card : ℝ) ≤
        ∑ i ∈ range (k + 1), ∑ p ∈ P_low, ((BadAt i p).card : ℝ) := by
      have hnat : BadLowSet.card ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P_low, (BadAt i p).card :=
        (Finset.card_le_card hsub).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      exact_mod_cast hnat
    have hsum_P_low : ∀ i ∈ range (k + 1),
        ∑ p ∈ P_low, ((BadAt i p).card : ℝ) < (ε / (2 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hterm_p : ∀ p ∈ P_low,
          ((BadAt i p).card : ℝ) ≤
            2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16) +
              4 * (T : ℝ) * (1 / 2 : ℝ) ^ (Nat.log p T / 16) / (p : ℝ) := by
        intro p hp_mem
        rcases mem_filter.mp hp_mem with ⟨hp_Ioc, hp, hpD⟩
        have hp2k : 2 * k < p := (mem_Ioc.mp hp_Ioc).1
        have hD_le_log : D ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt hpD
        have hp_log : p ^ Nat.log p T ≤ T := Nat.pow_log_le_self p (by omega)
        exact bad_t_at_prime_le hk hik hp hp2k (by omega) hp_log
      have hsum_split : ∑ p ∈ P_low, ((BadAt i p).card : ℝ) ≤
          (∑ p ∈ P_low, 2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16)) +
            (∑ p ∈ P_low, 4 * (T : ℝ) * (1 / 2 : ℝ) ^ (Nat.log p T / 16) / (p : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hterm_p
      -- Bound Sum 1: ∑_{p ∈ P_low} 2 * T / p ^ (Nat.log p T / 16) < (ε / (4 * (k + 1))) * T
      have hsum1_lt : ∑ p ∈ P_low, 2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16) <
          (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by
        let P_le := P_low.filter (fun p => p ≤ P₁)
        let P_gt := P_low.filter (fun p => ¬ p ≤ P₁)
        rw [← Finset.sum_filter_add_sum_filter_not (s := P_low) (p := fun p => p ≤ P₁)]
        have hs_le : ∑ p ∈ P_low.filter (fun p => p ≤ P₁),
            2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16) <
            (ε / (8 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by
          have hpt : ∀ p ∈ P_low.filter (fun p => p ≤ P₁),
              2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16) ≤ 2 * (T : ℝ) / (Q₁ : ℝ) := by
            intro p hp_f
            rcases mem_filter.mp (mem_filter.mp hp_f).1 with ⟨_, hp, hpD⟩
            have hD_le_log : D ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt hpD
            let r := Nat.log p T / 16
            have hr16 : 16 ≤ r := by dsimp [r]; omega
            have h17r : Nat.log p T + 1 ≤ 17 * r := by dsimp [r]; omega
            have hT_lt : T < (p ^ r) ^ 17 := by
              rw [← pow_mul, mul_comm]
              exact lt_of_lt_of_le (Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_succ_self _))
                (Nat.pow_le_pow_right hp.pos h17r)
            have hQ_lt : Q₁ < p ^ r := by
              by_contra! hle
              exact (not_le_of_gt hT_lt) ((Nat.pow_le_pow_left hle 17).trans hT_Q1)
            have hQ_pos : (0 : ℝ) < Q₁ := by dsimp [Q₁]; positivity
            exact div_le_div_of_nonneg_left (by positivity) hQ_pos (by exact_mod_cast hQ_lt.le)
          have hcard_Ple : ((P_low.filter (fun p => p ≤ P₁)).card : ℝ) ≤ (P₁ : ℝ) := by
            have hsub_P : P_low.filter (fun p => p ≤ P₁) ⊆ Icc 1 P₁ := by
              intro p hp_f
              rcases mem_filter.mp hp_f with ⟨hp_low, hple⟩
              exact mem_Icc.mpr ⟨(mem_filter.mp hp_low).2.1.pos, hple⟩
            have hc := Finset.card_le_card hsub_P
            rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
            exact_mod_cast hc
          have hsum_le_Q : ∑ p ∈ P_low.filter (fun p => p ≤ P₁),
              2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16) ≤
              (P₁ : ℝ) * (2 * (T : ℝ) / (Q₁ : ℝ)) := by
            calc ∑ p ∈ P_low.filter (fun p => p ≤ P₁), 2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16)
                ≤ ∑ _p ∈ P_low.filter (fun p => p ≤ P₁), 2 * (T : ℝ) / (Q₁ : ℝ) :=
                  Finset.sum_le_sum hpt
              _ = ((P_low.filter (fun p => p ≤ P₁)).card : ℝ) * (2 * (T : ℝ) / (Q₁ : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (P₁ : ℝ) * (2 * (T : ℝ) / (Q₁ : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcard_Ple (by positivity)
          have hQ_gt : 16 * ((k + 1 : ℕ) : ℝ) * (P₁ : ℝ) / ε < (Q₁ : ℝ) := by
            have hc := Nat.le_ceil (16 * ((k + 1 : ℕ) : ℝ) * (P₁ : ℝ) / ε)
            have hcast : (⌈16 * ((k + 1 : ℕ) : ℝ) * (P₁ : ℝ) / ε⌉₊ : ℝ) + 1 = (Q₁ : ℝ) := by
              dsimp only [Q₁]; norm_cast
            linarith
          have hQ_pos : (0 : ℝ) < Q₁ := by dsimp [Q₁]; positivity
          have hlt_rhs : (P₁ : ℝ) * (2 * (T : ℝ) / (Q₁ : ℝ)) <
              (ε / (8 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by
            rw [mul_div_assoc', div_lt_iff₀ hQ_pos]
            have hm := mul_lt_mul_of_pos_right hQ_gt hε
            rw [div_mul_cancel₀ _ hε.ne'] at hm
            have h1 : 2 * (P₁ : ℝ) * (T : ℝ) * (8 * ((k + 1 : ℕ) : ℝ)) <
                (ε * (Q₁ : ℝ)) * (T : ℝ) := by nlinarith
            have hrw : (ε / (8 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) * (Q₁ : ℝ) =
                ((ε * (Q₁ : ℝ)) * (T : ℝ)) / (8 * ((k + 1 : ℕ) : ℝ)) := by ring
            rw [hrw, lt_div_iff₀ (by positivity)]
            linarith
          exact lt_of_le_of_lt hsum_le_Q hlt_rhs
        have hs_gt : ∑ p ∈ P_low.filter (fun p => ¬ p ≤ P₁),
            2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16) <
            (ε / (8 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by
          have hpt2 : ∀ p ∈ P_low.filter (fun p => ¬ p ≤ P₁),
              2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16) ≤ 2 * (T : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
            intro p hp_f
            rcases mem_filter.mp (mem_filter.mp hp_f).1 with ⟨_, hp, hpD⟩
            have hD_le_log : D ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt hpD
            have hr2 : 2 ≤ Nat.log p T / 16 := by omega
            have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
            have hpow_le : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (Nat.log p T / 16) :=
              pow_le_pow_right₀ hp_ge1 hr2
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
          have hsub_Ioc : P_low.filter (fun p => ¬ p ≤ P₁) ⊆ Ioc P₁ T := by
            intro p hp_f
            rcases mem_filter.mp hp_f with ⟨hp_low, hgt⟩
            exact mem_Ioc.mpr ⟨by omega, (mem_Ioc.mp (mem_filter.mp hp_low).1).2⟩
          have hsum_le_P1 : ∑ p ∈ P_low.filter (fun p => ¬ p ≤ P₁),
              2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16) ≤ 2 * (T : ℝ) / (P₁ : ℝ) := by
            calc ∑ p ∈ P_low.filter (fun p => ¬ p ≤ P₁), 2 * (T : ℝ) / (p : ℝ) ^ (Nat.log p T / 16)
                ≤ ∑ p ∈ P_low.filter (fun p => ¬ p ≤ P₁), 2 * (T : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
                  Finset.sum_le_sum hpt2
              _ ≤ ∑ p ∈ Ioc P₁ T, 2 * (T : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc (fun _ _ _ => by positivity)
              _ = 2 * (T : ℝ) * (∑ p ∈ Ioc P₁ T, (1 : ℝ) / (p : ℝ) ^ 2) := by rw [← Finset.mul_sum]
              _ ≤ 2 * (T : ℝ) * (1 / (P₁ : ℝ)) :=
                  mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le (by dsimp [P₁]; omega)) (by positivity)
              _ = 2 * (T : ℝ) / (P₁ : ℝ) := by ring
          have hP1_gt : 16 * ((k + 1 : ℕ) : ℝ) / ε < (P₁ : ℝ) := by
            have hc := Nat.le_ceil (16 * ((k + 1 : ℕ) : ℝ) / ε)
            have hcast : (⌈16 * ((k + 1 : ℕ) : ℝ) / ε⌉₊ : ℝ) + 2 = (P₁ : ℝ) := by
              dsimp only [P₁]; norm_cast
            linarith
          have hP1_pos : (0 : ℝ) < P₁ := by dsimp [P₁]; positivity
          have hlt_rhs : 2 * (T : ℝ) / (P₁ : ℝ) < (ε / (8 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by
            rw [div_lt_iff₀ hP1_pos]
            have hm := mul_lt_mul_of_pos_right hP1_gt hε
            rw [div_mul_cancel₀ _ hε.ne'] at hm
            have hrw : (ε / (8 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) * (P₁ : ℝ) =
                ((ε * (P₁ : ℝ)) * (T : ℝ)) / (8 * ((k + 1 : ℕ) : ℝ)) := by ring
            rw [hrw, lt_div_iff₀ (by positivity)]
            nlinarith
          exact lt_of_le_of_lt hsum_le_P1 hlt_rhs
        have h8 : (ε / (8 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) +
            (ε / (8 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) =
            (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by ring
        linarith
      -- Bound Sum 2: ∑_{p ∈ P_low} 4 * T * (1/2)^(Nat.log p T / 16) / p < (ε / (4 * (k + 1))) * T
      have hsum2_lt : ∑ p ∈ P_low, 4 * (T : ℝ) * (1 / 2 : ℝ) ^ (Nat.log p T / 16) / (p : ℝ) <
          (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by
        let R_range := Ico (2 * m₀) (Nat.log 2 T + 1)
        let Shell : ℕ → Finset ℕ := fun r => P_low.filter (fun p => Nat.log p T / 16 = r)
        have hp_union : P_low = R_range.biUnion Shell := by
          ext p
          simp only [mem_biUnion, Shell, R_range, mem_filter, mem_Ico]
          constructor
          · intro hp_mem
            rcases mem_filter.mp hp_mem with ⟨hp_Ioc, hp, hpD⟩
            have hD_le : D ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt hpD
            have hlog_le : Nat.log p T ≤ Nat.log 2 T := by
              have h2p : 2 ^ Nat.log p T ≤ T :=
                (Nat.pow_le_pow_left hp.two_le _).trans (Nat.pow_log_le_self p (by omega))
              exact Nat.le_log_of_pow_le (by norm_num) h2p
            exact ⟨Nat.log p T / 16, ⟨by dsimp [D] at hD_le; omega, by omega⟩, hp_mem, rfl⟩
          · rintro ⟨r, _, hp_mem, _⟩
            exact hp_mem
        have hdisj : (R_range : Set ℕ).PairwiseDisjoint Shell := by
          intro r₁ _ r₂ _ hne
          apply Finset.disjoint_left.mpr
          intro p hp₁ hp₂
          exact hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
        rw [hp_union, Finset.sum_biUnion hdisj]
        have hshell_le : ∀ r ∈ R_range,
            ∑ p ∈ Shell r, 4 * (T : ℝ) * (1 / 2 : ℝ) ^ (Nat.log p T / 16) / (p : ℝ) ≤
              4 * C_M * (T : ℝ) * (1 / 2 : ℝ) ^ r := by
          intro r hr_mem
          by_cases hne_sh : (Shell r).Nonempty
          · obtain ⟨p₀, hp₀⟩ := hne_sh
            rcases mem_filter.mp hp₀ with ⟨hp₀_low, hr_eq₀⟩
            rcases mem_filter.mp hp₀_low with ⟨hp₀_Ioc, hp₀_pr, _⟩
            have hp₀_gt : 2 * k < p₀ := (mem_Ioc.mp hp₀_Ioc).1
            have hp₀_ge34 : 34 ≤ p₀ := by omega
            have hr_ge16 : 16 ≤ r := by
              have := (mem_Ico.mp hr_mem).1
              dsimp [m₀] at this
              omega
            let y_r : ℝ := Real.exp (Real.log (T : ℝ) / (16 * ((r : ℝ) + 1)))
            have hy_ge2 : 2 ≤ y_r := by
              have hpow₀ : p₀ ^ (16 * r) ≤ T :=
                (Nat.pow_le_pow_right hp₀_pr.pos (by omega : 16 * r ≤ Nat.log p₀ T)).trans
                  (Nat.pow_log_le_self p₀ (by omega))
              have hlogT_ge : Real.log ((34 : ℝ) ^ (16 * r)) ≤ Real.log (T : ℝ) := by
                have h34 : (34 : ℝ) ^ (16 * r) ≤ (T : ℝ) := by
                  exact_mod_cast (Nat.pow_le_pow_left hp₀_ge34 (16 * r)).trans hpow₀
                exact Real.log_le_log (by positivity) h34
              rw [Real.log_pow] at hlogT_ge
              push_cast at hlogT_ge
              have hlog2_le : Real.log 2 ≤ Real.log (T : ℝ) / (16 * ((r : ℝ) + 1)) := by
                have hlog2_lt_34 : 2 * Real.log 2 ≤ Real.log 34 := by
                  have h4 : Real.log ((2 : ℝ) ^ 2) ≤ Real.log 34 :=
                    Real.log_le_log (by norm_num) (by norm_num)
                  rw [Real.log_pow] at h4
                  norm_num only [Nat.cast_ofNat] at h4
                  exact h4
                have hr_R : (16 : ℝ) ≤ r := by exact_mod_cast hr_ge16
                rw [le_div_iff₀ (by positivity)]
                nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
              calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
                _ ≤ y_r := Real.exp_le_exp.mpr hlog2_le
            have hshell_sub : Shell r ⊆ (Ioc ⌊y_r⌋₊ ⌊y_r ^ 2⌋₊).filter Nat.Prime := by
              intro p hp_sh
              rcases mem_filter.mp hp_sh with ⟨hp_low, hr_p⟩
              rcases mem_filter.mp hp_low with ⟨_, hp, _⟩
              have hlog_lo : 16 * r ≤ Nat.log p T := by omega
              have hlog_hi : Nat.log p T < 16 * (r + 1) := by omega
              have hp_pos_R : (0 : ℝ) < p := by exact_mod_cast hp.pos
              have hT_lt_pow : (T : ℝ) < (p : ℝ) ^ (16 * (r + 1)) := by
                exact_mod_cast Nat.lt_pow_of_log_lt hp.one_lt hlog_hi
              have hp_pow_le_T : (p : ℝ) ^ (16 * r) ≤ (T : ℝ) := by
                exact_mod_cast (Nat.pow_le_pow_right hp.pos hlog_lo).trans
                  (Nat.pow_log_le_self p (by omega))
              have hy_lt_p : y_r < p := by
                have hlog_lt := Real.log_lt_log hT_pos hT_lt_pow
                rw [Real.log_pow] at hlog_lt
                push_cast at hlog_lt
                have hdiv_lt : Real.log (T : ℝ) / (16 * ((r : ℝ) + 1)) < Real.log (p : ℝ) :=
                  (div_lt_iff₀ (by positivity)).mpr (by linarith)
                calc y_r < Real.exp (Real.log (p : ℝ)) := Real.exp_lt_exp.mpr hdiv_lt
                  _ = p := Real.exp_log hp_pos_R
              have hp_le_ysq : (p : ℝ) ≤ y_r ^ 2 := by
                have hlog_le := Real.log_le_log (by positivity) hp_pow_le_T
                rw [Real.log_pow] at hlog_le
                push_cast at hlog_le
                have hr_R : (16 : ℝ) ≤ r := by exact_mod_cast hr_ge16
                have hdiv_le : Real.log (p : ℝ) ≤ 2 * (Real.log (T : ℝ) / (16 * ((r : ℝ) + 1))) := by
                  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
                  nlinarith [Real.log_nonneg (by exact_mod_cast hp.one_lt.le : (1 : ℝ) ≤ p)]
                have hexp_sq : Real.exp (2 * (Real.log (T : ℝ) / (16 * ((r : ℝ) + 1)))) = y_r ^ 2 := by
                  dsimp [y_r]
                  simpa using (Real.exp_nat_mul (Real.log (T : ℝ) / (16 * ((r : ℝ) + 1))) 2)
                calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos_R).symm
                  _ ≤ Real.exp (2 * (Real.log (T : ℝ) / (16 * ((r : ℝ) + 1)))) :=
                      Real.exp_le_exp.mpr hdiv_le
                  _ = y_r ^ 2 := hexp_sq
              exact mem_primesIoc.mpr ⟨hp, hy_lt_p, hp_le_ysq⟩
            have hcongr : ∀ p ∈ Shell r,
                4 * (T : ℝ) * (1 / 2 : ℝ) ^ (Nat.log p T / 16) / (p : ℝ) =
                  4 * (T : ℝ) * (1 / 2 : ℝ) ^ r * ((1 : ℝ) / (p : ℝ)) := by
              intro p hp_sh
              rw [(mem_filter.mp hp_sh).2]
              ring
            calc ∑ p ∈ Shell r, 4 * (T : ℝ) * (1 / 2 : ℝ) ^ (Nat.log p T / 16) / (p : ℝ)
                = 4 * (T : ℝ) * (1 / 2 : ℝ) ^ r * (∑ p ∈ Shell r, (1 : ℝ) / (p : ℝ)) := by
                  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
              _ ≤ 4 * (T : ℝ) * (1 / 2 : ℝ) ^ r *
                    (∑ p ∈ (Ioc ⌊y_r⌋₊ ⌊y_r ^ 2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg hshell_sub (fun _ _ _ => by positivity))
                    (by positivity)
              _ ≤ 4 * (T : ℝ) * (1 / 2 : ℝ) ^ r * C_M :=
                  mul_le_mul_of_nonneg_left (hCM y_r hy_ge2) (by positivity)
              _ = 4 * C_M * (T : ℝ) * (1 / 2 : ℝ) ^ r := by ring
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne_sh, Finset.sum_empty]
            positivity
        have hsum_shells : ∑ r ∈ R_range,
            (∑ p ∈ Shell r, 4 * (T : ℝ) * (1 / 2 : ℝ) ^ (Nat.log p T / 16) / (p : ℝ)) ≤
            8 * C_M * (1 / 2 : ℝ) ^ (2 * m₀) * (T : ℝ) := by
          calc ∑ r ∈ R_range,
                (∑ p ∈ Shell r, 4 * (T : ℝ) * (1 / 2 : ℝ) ^ (Nat.log p T / 16) / (p : ℝ))
              ≤ ∑ r ∈ R_range, 4 * C_M * (T : ℝ) * (1 / 2 : ℝ) ^ r :=
                Finset.sum_le_sum hshell_le
            _ = 4 * C_M * (T : ℝ) * (∑ r ∈ R_range, (1 / 2 : ℝ) ^ r) := by rw [← Finset.mul_sum]
            _ ≤ 4 * C_M * (T : ℝ) * (2 * (1 / 2 : ℝ) ^ (2 * m₀)) :=
                mul_le_mul_of_nonneg_left (geom_half_tail_le _ _) (by positivity)
            _ = 8 * C_M * (1 / 2 : ℝ) ^ (2 * m₀) * (T : ℝ) := by ring
        have hcoeff_lt : 8 * C_M * (1 / 2 : ℝ) ^ (2 * m₀) < ε / (4 * ((k + 1 : ℕ) : ℝ)) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        exact lt_of_le_of_lt hsum_shells (by
          have := mul_lt_mul_of_pos_right hcoeff_lt hT_pos
          linarith)
      have hhalf : (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) +
          (ε / (4 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) =
          (ε / (2 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) := by ring
      linarith
    calc (BadLowSet.card : ℝ)
        ≤ ∑ i ∈ range (k + 1), ∑ p ∈ P_low, ((BadAt i p).card : ℝ) := hcard_le
      _ < ∑ _i ∈ range (k + 1), (ε / (2 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ) :=
          Finset.sum_lt_sum_of_nonempty (by simp) hsum_P_low
      _ = ((k + 1 : ℕ) : ℝ) * ((ε / (2 * ((k + 1 : ℕ) : ℝ))) * (T : ℝ)) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul]
      _ = (ε / 2) * (T : ℝ) := by
          field_simp [hk1_pos.ne']
  -- Combine BadLowSet and BadSqSet
  have hunion_eq : (Icc 1 T).filter (fun t =>
      (∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ p ^ D ≤ T ∧ p ∣ (M * t - 1 - i) ∧
        ((Ico 1 (2 * ((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) + 1)).filter
          (fun j => p ^ j ≤ 2 * (((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) % p ^ j))).card <
          padicValNat p (M * t - 1 - i)) ∨
      (∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ T < p ^ D ∧ p ^ 2 ∣ (M * t - 1 - i))) =
      BadLowSet ∪ BadSqSet := by
    ext t
    simp only [BadLowSet, BadSqSet, mem_union, mem_filter]
    exact and_or_left
  rw [hunion_eq]
  have hcard_u : ((BadLowSet ∪ BadSqSet).card : ℝ) ≤ (BadLowSet.card : ℝ) + (BadSqSet.card : ℝ) := by
    exact_mod_cast Finset.card_union_le BadLowSet BadSqSet
  linarith


/-- Simultaneous `√(2(n - i))`-smoothness positive lower density along `n(t) = M_k * t - 1`
for `k ≥ 17`: a positive fraction of `t ∈ Icc 1 T` avoids prime divisors `p` of `n(t) - i`
above `√(2(n(t) - i))`. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    let M := ∏ q ∈ Nat.primesLE (2 * k), q ^ ((k + 1) ^ 2)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop,
      δ * (T : ℝ) ≤
        (((Icc 1 T).filter (fun t =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ (M * t - 1 - i) →
            p ^ 2 ≤ 2 * (M * t - 1 - i))).card : ℝ)

/-- Conditional polynomial-band (`T < p^D`, `p^2 ≤ n(t) - i`) half-digit survival proportion
(uniform in `D ≥ 1`) on the `√(2(n - i))`-smooth progression tuples for `k ≥ 17`. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    let M := ∏ q ∈ Nat.primesLE (2 * k), q ^ ((k + 1) ^ 2)
    ∃ η : ℝ, 0 < η ∧ ∀ D : ℕ, 1 ≤ D → ∀ᶠ T : ℕ in atTop,
      η * (((Icc 1 T).filter (fun t =>
        ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ (M * t - 1 - i) →
          p ^ 2 ≤ 2 * (M * t - 1 - i))).card : ℝ) ≤
        (((Icc 1 T).filter (fun t =>
          (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ (M * t - 1 - i) →
            p ^ 2 ≤ 2 * (M * t - 1 - i)) ∧
          (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k < p → T < p ^ D →
            p ^ 2 ≤ M * t - 1 - i → p ∣ (M * t - 1 - i) →
            ∃ s : ℕ, p < 2 * (((M * t - 1 - i) / p / p ^ s) % p)))).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2.H2 := by
  intro h1 h2 k hk5
  by_cases hk16 : k ≤ 16
  · exact witness_five_to_sixteen hk5 hk16
  · have hk17 : 17 ≤ k := by omega
    let M : ℕ := ∏ q ∈ Nat.primesLE (2 * k), q ^ ((k + 1) ^ 2)
    obtain ⟨δ, hδ_pos, hδ_ev⟩ := h1 k hk17
    obtain ⟨η, hη_pos, hη_allD⟩ := h2 k hk17
    let ε : ℝ := (δ * η) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨D, hD_ge1, hsieve_ev⟩ := polynomial_cutoff_sieve hk17 hε_pos
    obtain ⟨T, ⟨⟨hδ_T, hη_T⟩, ⟨hsieve_T, hT_ge1⟩⟩⟩ :=
      ((hδ_ev.and (hη_allD D hD_ge1)).and (hsieve_ev.and (eventually_ge_atTop 1))).exists
    let Smooth := (Icc 1 T).filter (fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ (M * t - 1 - i) →
        p ^ 2 ≤ 2 * (M * t - 1 - i))
    let GoodPoly := (Icc 1 T).filter (fun t =>
      (∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ (M * t - 1 - i) →
        p ^ 2 ≤ 2 * (M * t - 1 - i)) ∧
      (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2 * k < p → T < p ^ D →
        p ^ 2 ≤ M * t - 1 - i → p ∣ (M * t - 1 - i) →
        ∃ s : ℕ, p < 2 * (((M * t - 1 - i) / p / p ^ s) % p)))
    let BadSieve := (Icc 1 T).filter (fun t =>
      (∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ p ^ D ≤ T ∧ p ∣ (M * t - 1 - i) ∧
        ((Ico 1 (2 * ((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) + 1)).filter
          (fun j => p ^ j ≤ 2 * (((M * t - 1 - i) / p ^ padicValNat p (M * t - 1 - i)) % p ^ j))).card <
          padicValNat p (M * t - 1 - i)) ∨
      (∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ T < p ^ D ∧ p ^ 2 ∣ (M * t - 1 - i)))
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT_ge1
    have hgood_ge : (δ * η) * (T : ℝ) ≤ (GoodPoly.card : ℝ) := by
      change δ * (T : ℝ) ≤ (Smooth.card : ℝ) at hδ_T
      change η * (Smooth.card : ℝ) ≤ (GoodPoly.card : ℝ) at hη_T
      have hm := mul_le_mul_of_nonneg_left hδ_T hη_pos.le
      have hring : η * (δ * (T : ℝ)) = (δ * η) * (T : ℝ) := by ring
      linarith
    have hbad_lt_good : BadSieve.card < GoodPoly.card := by
      change (BadSieve.card : ℝ) < ε * (T : ℝ) at hsieve_T
      have hpos_prod : 0 < (δ * η / 2) * (T : ℝ) := by positivity
      have hlt_R : (BadSieve.card : ℝ) < (GoodPoly.card : ℝ) := by
        dsimp [ε] at hsieve_T
        linarith
      exact_mod_cast hlt_R
    have hsdiff_ne : (GoodPoly \ BadSieve).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hemp
      have hsub : GoodPoly ⊆ BadSieve := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨t, ht_sdiff⟩ := hsdiff_ne
    rcases mem_sdiff.mp ht_sdiff with ⟨ht_good, ht_not_bad⟩
    rcases mem_filter.mp ht_good with ⟨ht_Icc, h_smooth, h_poly⟩
    have ht1 : 1 ≤ t := (mem_Icc.mp ht_Icc).1
    obtain ⟨hkn, hsmall, hmed⟩ := small_medium_on_progression hk5 ht1
    refine ⟨M * t - 1, hkn, hsmall, hmed, ?_⟩
    intro p hp hp2k i hik hdvd
    by_cases hpD : p ^ D ≤ T
    · by_contra! hlt_c
      apply ht_not_bad
      exact mem_filter.mpr ⟨ht_Icc, Or.inl ⟨i, hik, p, hp, hp2k, hpD, hdvd, hlt_c⟩⟩
    · have hpD_gt : T < p ^ D := by omega
      have hnot_sq : ¬ p ^ 2 ∣ (M * t - 1 - i) := by
        intro hsq
        apply ht_not_bad
        exact mem_filter.mpr ⟨ht_Icc, Or.inr ⟨i, hik, p, hp, hpD_gt, hsq⟩⟩
      let N : ℕ := M * t - 1 - i
      have hN_pos : 0 < N := by dsimp [N, M] at hkn ⊢; omega
      have : Fact p.Prime := ⟨hp⟩
      have hv_ge1 : 1 ≤ padicValNat p N := one_le_padicValNat_of_dvd hN_pos.ne' hdvd
      have hv_le1 : padicValNat p N ≤ 1 := by
        by_contra! hgt2
        exact hnot_sq ((padicValNat_dvd_iff_le hN_pos.ne').mpr hgt2)
      have hv_eq1 : padicValNat p N = 1 := by omega
      have hp3 : 3 ≤ p := by omega
      have hsq_le_2N : p ^ 2 ≤ 2 * N := h_smooth i hik p hp hdvd
      by_cases hlt_sq : N < p ^ 2
      · obtain ⟨_, hcarry1⟩ := carry_of_gt_lt_two_mul_sq hp hp3 hdvd hlt_sq hsq_le_2N
        change padicValNat p N ≤
          ((Ico 1 (2 * (N / p ^ padicValNat p N) + 1)).filter
            (fun j => p ^ j ≤ 2 * ((N / p ^ padicValNat p N) % p ^ j))).card
        rw [hv_eq1, pow_one]
        exact hcarry1
      · have hsq_le_N : p ^ 2 ≤ N := by omega
        obtain ⟨s, hs_dig⟩ := h_poly i hik p hp hp2k hpD_gt hsq_le_N hdvd
        have hcarry1 := one_le_carries_of_digit_gt_half hp hp3 hs_dig
        change padicValNat p N ≤
          ((Ico 1 (2 * (N / p ^ padicValNat p N) + 1)).filter
            (fun j => p ^ j ≤ 2 * ((N / p ^ padicValNat p N) % p ^ j))).card
        rw [hv_eq1, pow_one]
        exact hcarry1

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R5
