import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R1.H1.R1
-- Credit: @moltobenegesserit

/-!
# Rank-2 vs rank-at-least-3 kernel decomposition and 6-row shift elimination

Splits the small-companion branch `5 ≤ c ≤ 374857981681` of `R2.H1.R1` according to
whether the repeated odd support `S` has cardinality `2` (`S = {3, c}`) or `≥ 3`,
lifting both open branches to prime-factor-count bounds via Subbarao-Warren's
finiteness theorem (`finite_card_primeFactors`) and supplying `source_of_repeated`
for every repeated odd prime.

Proved directly in this reduction:
- Lucas primality certificates for `280434311`, `2243474489`, `22434744889`,
  `335268397`, and `25480398173`.
- Six complete odd-multiple row eliminations (`d ∈ {21, 31, 32, 33, 38, 39}`)
  in the rank-2 case `S = {3, c}` (`c ≤ 374857981681`), via forced simple-prime
  unitary-divisor shift chains and square collisions.
- `source_of_repeated`: every `z ∈ S` either satisfies `z^2 ∣ 2^a + 1` or divides
  `1 + q^e(q)` for another odd prime factor `q ≠ z` of `n`.

Hypotheses:
- `H1` (arithmetic shift-pruning lemma): in the rank-2 regime `S = {3, c}`, rules out
  the remaining two collapsible rows `d ∈ {34, 37}` and narrows/pinpoints `c` on
  `d ∈ {14, 17, 20, 22, 25, 35}`.
- `H2` (rank-2 open bound): uniform bound on `n.primeFactors.card` for `S = {3, c}`
  across the 17 surviving rows `{6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 22, 23, 25, 26, 28, 29, 35}`
  with the companion restrictions and repeated-source invariants.
- `H3` (rank-at-least-3 open bound): uniform bound on `n.primeFactors.card` when
  `3 ≤ S.card` with a small repeated companion `5 ≤ c ≤ 374857981681` and the
  repeated-source invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul finite_card_primeFactors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect
  one_add_pow_dvd_of_odd_mul prime_926510094425921)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)

private lemma prime_divisor_in_list {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (hd : p ∣ (fs.map fun f => f.1 ^ f.2).prod) : ∃ f ∈ fs, p ∣ f.1 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨f, List.mem_cons_self, hp.dvd_of_dvd_pow h⟩
    · obtain ⟨g, hg, hpg⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, hpg⟩

lemma certify_prime (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (product : (fs.map fun f => f.1 ^ f.2).prod = p - 1)
    (verify : ∀ f ∈ fs, f.1.Prime ∧ a ^ ((p - 1) / f.1) ≠ 1)
    (full_power : a ^ (p - 1) = 1) : p.Prime := by
  refine lucas_primality p a full_power ?_
  intro q hq hdiv
  rw [← product] at hdiv
  obtain ⟨f, hfs, hqf⟩ := prime_divisor_in_list hq fs hdiv
  obtain ⟨hf, hpower⟩ := verify f hfs
  rw [(Nat.prime_dvd_prime_iff_eq hq hf).mp hqf]
  exact hpower

private lemma prime_280434311 : Nat.Prime 280434311 := by
  refine certify_prime 280434311 19 [(2, 1), (5, 1), (13, 1), (2157187, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by change (19 : ZMod 280434311) ^ 140217155 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (19 : ZMod 280434311) ^ 56086862 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (19 : ZMod 280434311) ^ 21571870 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (19 : ZMod 280434311) ^ 130 ≠ 1; reduce_mod_char; decide +kernel⟩
  · change (19 : ZMod 280434311) ^ 280434310 = 1; reduce_mod_char

private lemma prime_2243474489 : Nat.Prime 2243474489 := by
  refine certify_prime 2243474489 3 [(2, 3), (280434311, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨(by norm_num), by change (3 : ZMod 2243474489) ^ 1121737244 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨prime_280434311, by change (3 : ZMod 2243474489) ^ 8 ≠ 1; reduce_mod_char; decide +kernel⟩
  · change (3 : ZMod 2243474489) ^ 2243474488 = 1; reduce_mod_char

private lemma prime_22434744889 : Nat.Prime 22434744889 := by
  refine certify_prime 22434744889 11 [(2, 3), (3, 2), (31, 2), (324239, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by change (11 : ZMod 22434744889) ^ 11217372444 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (11 : ZMod 22434744889) ^ 7478248296 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (11 : ZMod 22434744889) ^ 723701448 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (11 : ZMod 22434744889) ^ 69192 ≠ 1; reduce_mod_char; decide +kernel⟩
  · change (11 : ZMod 22434744889) ^ 22434744888 = 1; reduce_mod_char

private lemma prime_335268397 : Nat.Prime 335268397 := by
  refine certify_prime 335268397 2 [(2, 2), (3, 4), (37, 1), (27967, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨(by norm_num), by change (2 : ZMod 335268397) ^ 167634198 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (2 : ZMod 335268397) ^ 111756132 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (2 : ZMod 335268397) ^ 9061308 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (2 : ZMod 335268397) ^ 11988 ≠ 1; reduce_mod_char; decide +kernel⟩
  · change (2 : ZMod 335268397) ^ 335268396 = 1; reduce_mod_char

private lemma prime_25480398173 : Nat.Prime 25480398173 := by
  refine certify_prime 25480398173 2 [(2, 2), (19, 1), (335268397, 1)] (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨(by norm_num), by change (2 : ZMod 25480398173) ^ 12740199086 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨(by norm_num), by change (2 : ZMod 25480398173) ^ 1341073588 ≠ 1; reduce_mod_char; decide +kernel⟩
    · exact ⟨prime_335268397, by change (2 : ZMod 25480398173) ^ 76 ≠ 1; reduce_mod_char; decide +kernel⟩
  · change (2 : ZMod 25480398173) ^ 25480398172 = 1; reduce_mod_char

lemma source_of_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzsq : z ^ 2 ∣ n) :
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have hdvd : z ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    hprod.symm ▸ Dvd.dvd.mul_left hzsq 2
  rw [← Finset.mul_prod_erase _ _ h2pf] at hdvd
  by_cases hother : ∃ p ∈ n.primeFactors.erase 2, z ∣ 1 + p ^ n.factorization p
  · obtain ⟨p, hpm, hzp⟩ := hother
    have ⟨hp2, hppf⟩ := Finset.mem_erase.mp hpm
    have hpz : p ≠ z := by
      intro hpzeq
      subst hpzeq
      have hpos := fact_pos hppf
      have hzd : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
      have hz1 : p ∣ 1 := (Nat.dvd_add_right hzd).mp (by rw [add_comm]; exact hzp)
      exact hz.one_lt.ne' (Nat.dvd_one.mp hz1)
    exact Or.inr ⟨p, hppf, hp2, hpz, hzp⟩
  · left
    have hcop_rest : Nat.Coprime (z ^ 2)
        (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun p hpm => ?_)
      exact (hz.coprime_iff_not_dvd).mpr (fun hd => hother ⟨p, hpm, hd⟩)
    have h2src : z ^ 2 ∣ 1 + 2 ^ n.factorization 2 := hcop_rest.dvd_of_dvd_mul_right hdvd
    rw [fact2_eq, add_comm] at h2src
    exact h2src

lemma rank_two_eq_pair {S : Finset ℕ} {c : ℕ} (hcard : S.card = 2) (h3 : 3 ∈ S)
    (hcS : c ∈ S) (hc5 : 5 ≤ c) : S = ({3, c} : Finset ℕ) := by
  have h3c : (3 : ℕ) ≠ c := by omega
  have hsub : ({3, c} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_pair h3c, hcard])).symm

lemma forced_shift_two {n c b p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (hb : b ∈ n.primeFactors) (hd : p ∣ 1 + b ^ n.factorization b)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpc : p ≠ c) (next : q ∣ 1 + p) :
    p ∈ n.primeFactors ∧ q ∣ 1 + p ^ n.factorization p := by
  have d := hd.trans (dvd_prod_of_mem (fun t : ℕ => 1 + t ^ n.factorization t) hb)
  rw [prod_eq_two_mul hn] at d
  have hn2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hpn := (hp.dvd_mul.mp d).resolve_left hn2
  have positive := hp.factorization_pos_of_dvd hn.2.ne' hpn
  have small : ¬ 2 ≤ n.factorization p := by
    intro h2
    have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h2
    rcases (hpair p).mp ⟨hp, by omega, hsq⟩ with rfl | rfl <;> omega
  have one : n.factorization p = 1 := by omega
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩, by simpa [one] using next⟩

private lemma excluded_sq_two {n c q : ℕ}
    (hpair : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hqc : q ≠ c) (dvd : q ^ 2 ∣ 2 * n) : False := by
  have nottwo : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have hsq := ((hq.coprime_iff_not_dvd.mpr nottwo).pow_left 2).dvd_of_dvd_mul_left dvd
  rcases (hpair q).mp ⟨hq, by omega, hsq⟩ with rfl | rfl <;> omega

lemma single_shift_sq_two {n c p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hqc : q ≠ c)
    (hm : p ∈ n.primeFactors) (hd : q ^ 2 ∣ 1 + p ^ n.factorization p) : False := by
  have d := hd.trans (dvd_prod_of_mem (fun t : ℕ => 1 + t ^ n.factorization t) hm)
  rw [prod_eq_two_mul hn] at d
  exact excluded_sq_two hpair hq hq5 hqc d

lemma distinct_shifts_sq_two {n c a b q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpair : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hqc : q ≠ c)
    (hab : a ≠ b) (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors)
    (da : q ∣ 1 + a ^ n.factorization a) (db : q ∣ 1 + b ^ n.factorization b) : False := by
  have sub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by simp [insert_subset_iff, ha, hb]
  have d := prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1 + t ^ n.factorization t) sub
  rw [prod_pair hab, prod_eq_two_mul hn] at d
  exact excluded_sq_two hpair hq hq5 hqc (by simpa [pow_two] using (mul_dvd_mul da db).trans d)

private lemma rank_two_no_six_rows {n c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSeq : S = ({3, c} : Finset ℕ))
    (hc5 : 5 ≤ c) (hcCap : c ≤ 374857981681)
    (pm3 : 3 ∈ n.primeFactors)
    (table3 : ∀ dL ∈ ([(6, [73, 37, 19, 5]), (8, [193, 97, 7]), (9, [37, 19]), (10, [5]),
      (12, [41, 6481, 7]), (14, [29, 5]), (15, [61, 31]), (16, [21523361, 61, 31]),
      (17, [103, 13, 307, 7]), (20, [41, 42521761, 21260881, 10630441, 139, 7]),
      (21, [7]), (22, [5501, 570461, 3067, 13, 7]),
      (23, [23535794707, 79, 74480363, 98519, 5]), (25, [151, 19, 22996651, 29, 5]),
      (26, [4795973261, 266442959, 5]), (28, [41, 430697, 3121, 7]),
      (29, [5385997, 2692999, 5]), (31, [6883, 1721, 41, 7]),
      (32, [926510094425921, 6883, 1721, 41, 7]), (33, [661, 331, 83, 7]),
      (34, [956353, 68311, 8539, 5]), (35, [547, 137, 374857981681, 2851, 23]),
      (37, [18427, 271, 17]), (38, [5301533, 126227, 157, 79, 5]), (39, [157, 79])] : List (ℕ × List ℕ)),
      n.factorization 3 % (2 * dL.1) = dL.1 → ∃ q ∈ dL.2, q ∈ S) :
    ∀ d ∈ ({21, 31, 32, 33, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d := by
  have hpair : ∀ t, t.Prime ∧ t ≠ 2 ∧ t ^ 2 ∣ n ↔ t = 3 ∨ t = c := by
    intro t
    rw [← hS t, hSeq]
    simp
  intro d hd hres
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨q, hqL, hqS⟩ := table3 (21, [7]) (by simp) hres
    rw [hSeq] at hqS
    simp only [List.mem_singleton, mem_insert, mem_singleton] at hqL hqS
    subst hqL
    have hc7 : c = 7 := by omega
    subst hc7
    have d0 := (by decide +kernel : 2269 ∣ 1 + 3 ^ 21).trans (one_add_pow_dvd_of_odd_mul hres)
    obtain ⟨m0, da⟩ := forced_shift_two hn hpair pm3 d0 (by norm_num) (by omega) (by omega)
      (by decide : 5 ∣ 1 + 2269)
    have step1 := (forced_shift_two hn hpair pm3 d0 (by norm_num) (by omega) (by omega)
      (by decide : 227 ∣ 1 + 2269)).2
    obtain ⟨m1, step2⟩ := forced_shift_two hn hpair m0 step1 (by norm_num) (by omega) (by omega)
      (by decide : 19 ∣ 1 + 227)
    obtain ⟨m2, db⟩ := forced_shift_two hn hpair m1 step2 (by norm_num) (by omega) (by omega)
      (by decide : 5 ∣ 1 + 19)
    exact distinct_shifts_sq_two hn hpair (by decide) (by omega) (by omega) (by decide) m0 m2 da db
  · obtain ⟨q, hqL, hqS⟩ := table3 (31, [6883, 1721, 41, 7]) (by simp) hres
    rw [hSeq] at hqS
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hqL hqS
    have hc_in : c = 6883 ∨ c = 1721 ∨ c = 41 ∨ c = 7 := by omega
    have d0 := (by decide +kernel : 22434744889 ∣ 1 + 3 ^ 31).trans (one_add_pow_dvd_of_odd_mul hres)
    obtain ⟨m0, da⟩ := forced_shift_two hn hpair pm3 d0 prime_22434744889 (by omega) (by omega)
      (by decide +kernel : 5 ∣ 1 + 22434744889)
    have step1 := (forced_shift_two hn hpair pm3 d0 prime_22434744889 (by omega) (by omega)
      (by decide +kernel : 2243474489 ∣ 1 + 22434744889)).2
    obtain ⟨m1, db⟩ := forced_shift_two hn hpair m0 step1 prime_2243474489 (by omega) (by omega)
      (by decide +kernel : 5 ∣ 1 + 2243474489)
    exact distinct_shifts_sq_two hn hpair (by decide) (by omega) (by omega) (by decide) m0 m1 da db
  · obtain ⟨q, hqL, hqS⟩ := table3 (32, [926510094425921, 6883, 1721, 41, 7]) (by simp) hres
    rw [hSeq] at hqS
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hqL hqS
    have hc_in : c = 6883 ∨ c = 1721 ∨ c = 41 ∨ c = 7 := by omega
    have d0 := (by decide +kernel : 926510094425921 ∣ 1 + 3 ^ 32).trans (one_add_pow_dvd_of_odd_mul hres)
    obtain ⟨m0, step0⟩ := forced_shift_two hn hpair pm3 d0 prime_926510094425921 (by omega) (by omega)
      (by decide +kernel : 22434744889 ∣ 1 + 926510094425921)
    obtain ⟨m1, da⟩ := forced_shift_two hn hpair m0 step0 prime_22434744889 (by omega) (by omega)
      (by decide +kernel : 5 ∣ 1 + 22434744889)
    have step1 := (forced_shift_two hn hpair m0 step0 prime_22434744889 (by omega) (by omega)
      (by decide +kernel : 2243474489 ∣ 1 + 22434744889)).2
    obtain ⟨m2, db⟩ := forced_shift_two hn hpair m1 step1 prime_2243474489 (by omega) (by omega)
      (by decide +kernel : 5 ∣ 1 + 2243474489)
    exact distinct_shifts_sq_two hn hpair (by decide) (by omega) (by omega) (by decide) m1 m2 da db
  · obtain ⟨q, hqL, hqS⟩ := table3 (33, [661, 331, 83, 7]) (by simp) hres
    rw [hSeq] at hqS
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hqL hqS
    have hc_in : c = 661 ∨ c = 331 ∨ c = 83 ∨ c = 7 := by omega
    have da := (by decide +kernel : 67 ∣ 1 + 3 ^ 33).trans (one_add_pow_dvd_of_odd_mul hres)
    have d0 := (by decide +kernel : 176419 ∣ 1 + 3 ^ 33).trans (one_add_pow_dvd_of_odd_mul hres)
    obtain ⟨m0, step0⟩ := forced_shift_two hn hpair pm3 d0 (by norm_num) (by omega) (by omega)
      (by decide : 8821 ∣ 1 + 176419)
    obtain ⟨m1, step1⟩ := forced_shift_two hn hpair m0 step0 (by norm_num) (by omega) (by omega)
      (by decide : 401 ∣ 1 + 8821)
    obtain ⟨m2, db⟩ := forced_shift_two hn hpair m1 step1 (by norm_num) (by omega) (by omega)
      (by decide : 67 ∣ 1 + 401)
    exact distinct_shifts_sq_two hn hpair (by norm_num) (by omega) (by omega) (by decide) pm3 m2 da db
  · obtain ⟨q, hqL, hqS⟩ := table3 (38, [5301533, 126227, 157, 79, 5]) (by simp) hres
    rw [hSeq] at hqS
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hqL hqS
    have hc_in : c = 5301533 ∨ c = 126227 ∨ c = 157 ∨ c = 79 ∨ c = 5 := by omega
    have d0 := (by decide +kernel : 25480398173 ∣ 1 + 3 ^ 38).trans (one_add_pow_dvd_of_odd_mul hres)
    obtain ⟨m0, step0⟩ := forced_shift_two hn hpair pm3 d0 prime_25480398173 (by omega) (by omega)
      (by decide +kernel : 7 ^ 2 ∣ 1 + 25480398173)
    exact single_shift_sq_two hn hpair (by decide) (by omega) (by omega) m0 step0
  · obtain ⟨q, hqL, hqS⟩ := table3 (39, [157, 79]) (by simp) hres
    rw [hSeq] at hqS
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hqL hqS
    have hc_in : c = 157 ∨ c = 79 := by omega
    have d0 := (by decide +kernel : 2887 ∣ 1 + 3 ^ 39).trans (one_add_pow_dvd_of_odd_mul hres)
    obtain ⟨m0, step0⟩ := forced_shift_two hn hpair pm3 d0 (by norm_num) (by omega) (by omega)
      (by decide : 19 ^ 2 ∣ 1 + 2887)
    exact single_shift_sq_two hn hpair (by norm_num) (by omega) (by omega) m0 step0

/-- Rank-2 shift-collision pruning: eliminates `d ∈ {34, 37}` and narrows `c` on `{14, 17, 20, 22, 25, 35}`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ c : ℕ, c.Prime → 5 ≤ c → c ≤ 374857981681 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c) →
    n.factorization 3 % 68 ≠ 34 ∧
    n.factorization 3 % 74 ≠ 37 ∧
    (n.factorization 3 % 28 = 14 → c = 5) ∧
    (n.factorization 3 % 34 = 17 → c = 7) ∧
    (n.factorization 3 % 40 = 20 → c ∈ ([42521761, 21260881, 10630441] : List ℕ)) ∧
    (n.factorization 3 % 44 = 22 → c ∈ ([570461, 3067] : List ℕ)) ∧
    (n.factorization 3 % 50 = 25 → c = 22996651) ∧
    (n.factorization 3 % 70 = 35 → c = 374857981681)

/-- Rank-2 open bound (`S = {3, c}`) on the 17 surviving odd-multiple indices. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ c : ℕ, c.Prime → 5 ≤ c → c ≤ 374857981681 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c) →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 22, 23, 25, 26, 28, 29, 35} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (n.factorization 3 % 28 = 14 → c = 5) →
    (n.factorization 3 % 34 = 17 → c = 7) →
    (n.factorization 3 % 40 = 20 → c ∈ ([42521761, 21260881, 10630441] : List ℕ)) →
    (n.factorization 3 % 44 = 22 → c ∈ ([570461, 3067] : List ℕ)) →
    (n.factorization 3 % 50 = 25 → c = 22996651) →
    (n.factorization 3 % 70 = 35 → c = 374857981681) →
    (∀ z ∈ ({3, c} : Finset ℕ), z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

/-- Rank-at-least-3 open bound (`3 ≤ S.card`) with a small repeated companion. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S →
    (∃ c ∈ S, 5 ≤ c ∧ c ≤ 374857981681) →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro h₁ ⟨K₂, h₂⟩ ⟨K₃, h₃⟩
  let K := max K₂ K₃
  have fin := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn S hS hsize hthin h3 hactive htab3 _htab5 _htab7 hsmall
  push Not at hactive
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := by
    intro z hz
    obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
    exact source_of_repeated hn hzp hz2 hzsq
  have hbound : n.primeFactors.card ≤ K := by
    by_cases hcard3 : 3 ≤ S.card
    · exact (h₃ n hn S hS hcard3 hthin h3 hsmall hactive hsrc).trans (le_max_right _ _)
    · have hcard2 : S.card = 2 := by omega
      obtain ⟨c, hcS, hc5, hcCap⟩ := hsmall
      have hcp : c.Prime := ((hS c).mp hcS).1
      have hSeq : S = ({3, c} : Finset ℕ) := rank_two_eq_pair hcard2 h3 hcS hc5
      have hpair : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3 ∨ p = c := by
        intro p
        rw [← hS p, hSeq]
        simp
      obtain ⟨h3p, _, h3sq⟩ := (hS 3).mp h3
      have pm3 : 3 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨h3p, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans h3sq, hn.2.ne'⟩
      have hno6 := rank_two_no_six_rows hn hS hSeq hc5 hcCap pm3 htab3
      obtain ⟨h34, h37, p14, p17, p20, p22, p25, p35⟩ := h₁ n hn c hcp hc5 hcCap hpair
      obtain ⟨d, hd, hres⟩ := hactive
      have hd17 : d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 22, 23, 25, 26, 28, 29, 35} : Finset ℕ) := by
        have hsplit : ∀ x ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
            x ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 22, 23, 25, 26, 28, 29, 35} : Finset ℕ) ∨
            x ∈ ({21, 31, 32, 33, 38, 39} : Finset ℕ) ∨ x = 34 ∨ x = 37 := by decide
        rcases hsplit d hd with h17 | h6 | rfl | rfl
        · exact h17
        · exact (hno6 d h6 hres).elim
        · exact (h34 hres).elim
        · exact (h37 hres).elim
      have hsrc2 : ∀ z ∈ ({3, c} : Finset ℕ), z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
          ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q := by
        rwa [← hSeq]
      exact (h₂ n hn c hcp hc5 hcCap hpair ⟨d, hd17, hres⟩ p14 p17 p20 p22 p25 p35 hsrc2).trans
        (le_max_left _ _)
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hbound) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R1_H1_R1
