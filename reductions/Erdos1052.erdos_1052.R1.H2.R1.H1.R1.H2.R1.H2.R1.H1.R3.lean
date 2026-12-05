import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @alanaut24

/-!
This reduction removes the entire class 9 ∣ a from the sole repeated-prime
5^4 branch with a = 2 modulo 4, where a = padicValNat 2 n.  In that class,
a = 18 modulo 36 and the balance equation forces a = 18, excluded by a ≥ 128.
The two remaining uniform-bound obligations retain all of the parent's sieves.

The new argument cancels the ten simple odd primes of Wall's number, leaving a
forest with no odd exceptional target.  The Mersenne leaf 524287 receives an
improved weight because 2*1048573-1 = 2097145 is composite; all other leaves
are at least 2^31-1.  The resulting rational product bound forces a ≤ 21.

Uses @adammcarter's merged setup, facts, path_bound, and tail_bound lemmas.
Prepared for alanaut24; validation uses the project's GitHub Lean checker.
-/

namespace Erdos1052Wall18Forest

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound B_step B_anti B_nonneg one_add_le_B exists_child
   two_mul_le two_pow_of_no_odd_prime)

theorem weight_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q ∧ (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  by_cases h1 : q = 524287
  · subst q; norm_num
  by_cases h2 : q = 1048573
  · subst q; norm_num
  simp only [if_neg h1, if_neg h2]
  exact ⟨one_add_le_B hq, le_rfl⟩

private theorem next_after_first {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 524287 ∣ p + 1) (hne : p ≠ 1048573) : 2097147 ≤ p := by
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  obtain ⟨k, hk⟩ := hd
  have hm := congrArg (fun v : ℕ => v % 2) hk
  norm_num [Nat.add_mod, Nat.mul_mod, hodd] at hm
  have hk0 : k ≠ 0 := by
    intro hz
    simp [hz] at hk
  have hk2 : k ≠ 2 := by
    intro he
    apply hne
    nlinarith only [hk, he]
  have hk4 : 4 ≤ k := by
    clear hp hp2 hodd hne hk
    omega
  nlinarith only [hk, hk4]

private theorem next_after_second {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 1048573 ∣ p + 1) : 4194291 ≤ p := by
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hne : p ≠ 2097145 := by
    rintro rfl
    norm_num at hp
  obtain ⟨k, hk⟩ := hd
  have hm := congrArg (fun v : ℕ => v % 2) hk
  norm_num [Nat.add_mod, Nat.mul_mod, hodd] at hm
  have hk0 : k ≠ 0 := by
    intro hz
    simp [hz] at hk
  have hk2 : k ≠ 2 := by
    intro he
    apply hne
    nlinarith only [hk, he]
  have hk4 : 4 ≤ k := by
    clear hp hp2 hodd hne hk
    omega
  nlinarith only [hk, hk4]

theorem weight_step {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) p ≤ (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) c := by
  have hpB := (weight_bounds hp.two_le).2
  have hc0 : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  by_cases hc1 : c = 524287
  · subst c
    by_cases hp1 : p = 1048573
    · subst p; norm_num
    have hnext := next_after_first hp hp2 hd hp1
    have hb := B_anti (by norm_num : 2 ≤ 2097147) hnext
    have hh := mul_le_mul_of_nonneg_left (hpB.trans hb) hc0
    exact hh.trans (by norm_num)
  by_cases hc3 : c = 1048573
  · subst c
    have hnext := next_after_second hp hp2 hd
    have hb := B_anti (by norm_num : 2 ≤ 4194291) hnext
    have hh := mul_le_mul_of_nonneg_left (hpB.trans hb) hc0
    exact hh.trans (by norm_num)
  simp only [if_neg hc1, if_neg hc3]
  exact (mul_le_mul_of_nonneg_left hpB hc0).trans
    (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

theorem mersenne_gap {q : ℕ} (hq : q.Prime) (hge : 262145 ≤ q)
    (hpow : ∃ k, q + 1 = 2 ^ k) (hne : q ≠ 524287) : 2147483647 ≤ q := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hpow
  have hklo : 19 ≤ k := by
    by_contra hh
    have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show k ≤ 18 by omega)
    norm_num at hle
    omega
  have hkhi : k ≤ 30 := by
    by_contra hh
    have hle := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 31 ≤ k by omega)
    norm_num at hle
    omega
  have he : q = 2 ^ k - 1 := by omega
  rw [he] at hq hne
  interval_cases k
  · exact hne (by norm_num)
  all_goals norm_num at hq

/-- The remaining forest has a rational contribution below the gap between
Wall's exponent18 and every exponent at least22. -/
theorem residual_forest_bound {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (hge : ∀ q ∈ Q, 262145 ≤ q)
    (hclosed : ∀ p ∈ Q, ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ Q)
    (hunique : ∀ p ∈ Q, ∀ p' ∈ Q, ∀ c, c.Prime → c ≠ 2 →
      c ∣ p + 1 → c ∣ p' + 1 → p = p') :
    ∏ q ∈ Q, (1 + 1 / (q : ℚ)) ≤
      (2097152 / 2097145 : ℚ) * (536870912 / 536870911) := by
  classical
  obtain ⟨g, hg⟩ := exists_child (∅ : Finset ℕ)
  have hg1 : ∀ p ∈ Q, g p ∈ Q → g p ≠ 1 := by
    intro p hp hmem he
    have := (hQ _ hmem).1
    rw [he] at this
    exact Nat.not_prime_one this
  have hgQ : ∀ p ∈ Q, g p ≠ 1 → g p ∈ Q := by
    intro p hp h1
    obtain ⟨hc, hc2, _⟩ := (hg p).2.2.1 h1
    exact hclosed p hp (g p) hc hc2 (hg p).1
  have hb := path_bound g (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) Q.card Q rfl
    (fun p hp => (hQ p hp).1.pos)
    (fun p hp hm => by
      obtain ⟨hc, hc2, _⟩ := (hg p).2.2.1 (hg1 p hp hm)
      have htwo := two_mul_le hc hc2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := hc.two_le
      omega)
    (fun p hp p' hp' hm he => by
      obtain ⟨hc, hc2, _⟩ := (hg p).2.2.1 (hg1 p hp hm)
      exact hunique p hp p' hp' (g p) hc hc2 (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (weight_bounds (hQ p hp).1.two_le).1)
    (fun p hp hm => by
      obtain ⟨hc, hc2, _⟩ := (hg p).2.2.1 (hg1 p hp hm)
      exact weight_step (hQ p hp).1 (hQ p hp).2 hc hc2 (hg p).1)
  let L := Q.filter (fun q => g q ∉ Q)
  have hLQ : L ⊆ Q := Finset.filter_subset _ _
  have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hQ q (hLQ hq)).1
  have hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k := by
    intro q hq
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hqQ := hLQ hq
    have hnot := (Finset.mem_filter.mp hq).2
    have hgq : g q = 1 := by
      by_contra hn
      exact hnot (hgQ q hqQ hn)
    exact Finset.notMem_empty c ((hg q).2.1 hgq c hc hc2 hd)
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q ≤ (2097152 / 2097145 : ℚ) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆ ({524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      have he : q = 524287 := by
        by_contra hn
        exact (not_le_of_gt hlt) (mersenne_gap (hLp q hqL) (hge q (hLQ hqL)) (hLm q hqL) hn)
      simpa using he
    have hh := Finset.prod_le_prod_of_subset_of_one_le (f := (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1))) hsub
      (fun q hq => by
        have hh := (weight_bounds (hLp q (Finset.mem_filter.mp hq).1).two_le).1
        have hn : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith)
      (fun q hq _ => by simp only [Finset.mem_singleton] at hq; subst q; norm_num)
    simpa using hh
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q ≤ (536870912 / 536870911 : ℚ) := by
    have hmem : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := by
      intro q hq
      obtain ⟨hqL, hnot⟩ := Finset.mem_filter.mp hq
      exact ⟨hqL, by omega⟩
    have hle := Finset.prod_le_prod
      (fun q hq => by
        have hh := (weight_bounds (hLp q (hmem q hq).1).two_le).1
        have hn : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
        linarith)
      (fun q hq => (weight_bounds (hLp q (hmem q hq).1).two_le).2)
    have ht := tail_bound _ (L.filter (fun q => ¬ q < 2147483647)) 2147483647 rfl
      (by norm_num) (fun q hq => (hmem q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmem q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmem q' hq').1
        have hkk : k < k' := by
          by_contra hn
          have hh := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show k' ≤ k by omega)
          omega
        have hh := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show k + 1 ≤ k' by omega)
        rw [pow_succ] at hh
        omega)
    exact hle.trans (ht.trans (by norm_num))
  apply hb.trans
  change ∏ q ∈ L, (fun q : ℕ => if q = 524287 then (2097152 / 2097145 : ℚ) else if q = 1048573 then 2097148 / 2097145 else ((q : ℚ) + 1) / ((q : ℚ) - 1)) q ≤ _
  rw [← hsplit]
  apply mul_le_mul hsmall htail
  · exact Finset.prod_nonneg fun q hq => by
      have hh := (weight_bounds (hLp q (Finset.mem_filter.mp hq).1).two_le).1
      have hn : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith
  · norm_num

theorem numerical_gap :
    (1 + 1 / (2 : ℚ) ^ 22) * (2097152 / 2097145) * (536870912 / 536870911) <
      1 + 1 / (2 : ℚ) ^ 18 := by norm_num

end Erdos1052Wall18Forest

namespace Erdos1052Wall18Cancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

theorem wall_forced {a : ℕ} {P : Finset ℕ}
    (ha : a % 36 = 18)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 625 → c ∈ ({5} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 4) (by norm_num : Nat.Prime 5))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 262145 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 18) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (by simp) 313 h313 (by norm_num)
  have h79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (by simp) 157 h157 (by norm_num)
  have h13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (by simp)
    ((by norm_num : 13 ∣ 262145).trans hseed)
  have h37 : 37 ∈ P := S2 37 (by norm_num) (by norm_num) (by simp)
    ((by norm_num : 37 ∣ 262145).trans hseed)
  have h109 : 109 ∈ P := S2 109 (by norm_num) (by norm_num) (by simp)
    ((by norm_num : 109 ∣ 262145).trans hseed)
  have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by simp) 13 h13 (by norm_num)
  have h19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (by simp) 37 h37 (by norm_num)
  have h11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (by simp) 109 h109 (by norm_num)
  have h3 : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (by simp) 11 h11 (by norm_num)
  simp [Finset.insert_subset_iff, h3, h7, h11, h13, h19,
    h37, h79, h109, h157, h313]

theorem wall_cancel {a : ℕ} {P : Finset ℕ}
    (hW : ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) ⊆ P)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 262144 * ∏ p ∈ P \ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), (p + 1) =
      2 ^ a * 262145 * ∏ p ∈ P \ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  have hnum : (∏ p ∈ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), (p + 1)) = 1783783981056000 := by decide
  have hden : (∏ p ∈ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), p) = 893322425454459 := by decide
  rw [hnum, hden, pow_succ] at E
  nlinarith only [E]

theorem residual_ratio {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * 262144 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 262145 * ∏ q ∈ Q, q) :
    (1 + 1 / (2 : ℚ) ^ a) * (∏ q ∈ Q, (1 + 1 / (q : ℚ))) =
      1 + 1 / (2 : ℚ) ^ 18 := by
  have hY : (0 : ℚ) < ∏ q ∈ Q, (q : ℚ) :=
    Finset.prod_pos fun q hq => by exact_mod_cast (hQ q hq).1.pos
  have hcast : ((2 : ℚ) ^ a + 1) * 262144 * ∏ q ∈ Q, ((q : ℚ) + 1) =
      (2 : ℚ) ^ a * 262145 * ∏ q ∈ Q, (q : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) =
      (∏ q ∈ Q, ((q : ℚ) + 1)) / ∏ q ∈ Q, (q : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [e]
  norm_num only [show (2 : ℚ) ^ 18 = 262144 by norm_num]
  field_simp [h2.ne', hY.ne']
  nlinarith only [hcast]

theorem residual_min {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * 262144 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 262145 * ∏ q ∈ Q, q) :
    ∀ q ∈ Q, 262145 ≤ q := by
  have hratio := residual_ratio hQ E
  intro q hq
  by_contra hsmall
  have hle : q ≤ 262144 := by omega
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
  have hqle : (q : ℚ) ≤ 262144 := by exact_mod_cast hle
  have hinv : (1 / 262144 : ℚ) ≤ 1 / (q : ℚ) :=
    one_div_le_one_div_of_le hqpos hqle
  have herase : (1 : ℚ) ≤ ∏ p ∈ Q.erase q, (1 + 1 / (p : ℚ)) :=
    Finset.one_le_prod fun p hp => by
      have hh : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
  have hprod : 1 + 1 / (q : ℚ) ≤ ∏ p ∈ Q, (1 + 1 / (p : ℚ)) := by
    rw [← Finset.mul_prod_erase Q (fun p : ℕ => (1 + 1 / (p : ℚ))) hq]
    simpa using mul_le_mul_of_nonneg_left herase
      (show (0 : ℚ) ≤ 1 + 1 / (q : ℚ) by positivity)
  have hfactor : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
    have hh : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    linarith
  have hprodpos : (0 : ℚ) < ∏ p ∈ Q, (1 + 1 / (p : ℚ)) :=
    Finset.prod_pos fun p hp => by positivity
  have hstrict : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) <
      (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ Q, (1 + 1 / (p : ℚ))) := by
    simpa using mul_lt_mul_of_pos_right hfactor hprodpos
  rw [hratio] at hstrict
  have hconstant : (1 + 1 / (2 : ℚ) ^ 18) = (262145 / 262144 : ℚ) := by norm_num
  rw [hconstant] at hstrict
  linarith only [hinv, hprod, hstrict]

/-- Cancellation removes every possible odd exceptional target from the facts
lemma.  Applying it at the virtual exponent zero leaves a power of two kernel. -/
theorem residual_structure {a : ℕ} {Q : Finset ℕ}
    (ha : a % 36 = 18)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * 262144 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 262145 * ∏ q ∈ Q, q) :
    (∀ p ∈ Q, ∀ c, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ Q) ∧
    (∀ p ∈ Q, ∀ p' ∈ Q, ∀ c, c.Prime → c ≠ 2 →
      c ∣ p + 1 → c ∣ p' + 1 → p = p') := by
  have ha18 : 18 ≤ a := by omega
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha18
  have hseed : 262145 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 18) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  have Et : t * ∏ q ∈ Q, (q + 1) = 2 ^ d * ∏ q ∈ Q, q := by
    rw [ht, had, pow_add] at E
    norm_num only [show (2 : ℕ) ^ 18 = 262144 by norm_num] at E
    nlinarith only [E]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d → c ∈ ({2} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  constructor
  · intro p hp c hc hc2 hd
    exact S1 c hc hc2 (by simpa using hc2) p hp hd
  · intro p hp p' hp' c hc hc2 hd hd'
    exact S3 c hc hc2 (by simpa using hc2) p hp p' hp' hd hd'

/-- The entire arithmetic progression a = 18 (mod 36) collapses to a = 18. -/
theorem wall_exponent {a : ℕ} {P : Finset ℕ}
    (ha : a % 36 = 18)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) : a = 18 := by
  have hW := wall_forced ha hP E
  let Q := P \ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ)
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have EQ : (2 ^ a + 1) * 262144 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 262145 * ∏ q ∈ Q, q := wall_cancel hW E
  have hge := residual_min hQ EQ
  obtain ⟨hclosed, hunique⟩ := residual_structure ha hQ EQ
  have hforest := Erdos1052Wall18Forest.residual_forest_bound hQ hge hclosed hunique
  have hratio := residual_ratio hQ EQ
  have hale : a ≤ 21 := by
    by_contra hlarge
    have ha22 : 22 ≤ a := by omega
    have hpowers : (2 : ℚ) ^ 22 ≤ (2 : ℚ) ^ a :=
      pow_le_pow_right₀ (by norm_num) ha22
    have hfactor : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 22 := by
      have hinv := one_div_le_one_div_of_le (by positivity) hpowers
      linarith only [hinv]
    have hprodpos : (0 : ℚ) ≤ ∏ q ∈ Q, (1 + 1 / (q : ℚ)) :=
      Finset.prod_nonneg fun q hq => by positivity
    have hbound := mul_le_mul hfactor hforest hprodpos
      (show (0 : ℚ) ≤ 1 + 1 / (2 : ℚ) ^ 22 by positivity)
    rw [hratio] at hbound
    have hgap := Erdos1052Wall18Forest.numerical_gap
    nlinarith only [hbound, hgap]
  omega

/-- Once a is fixed, the remaining product equals one, so the ten simple odd
primes are exactly the Wall primes. -/
theorem wall_classification {a : ℕ} {P : Finset ℕ}
    (ha : a % 36 = 18)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    a = 18 ∧ P = ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) := by
  have heq := wall_exponent ha hP E
  have hW := wall_forced ha hP E
  have EQ := wall_cancel hW E
  have hprod : ∏ p ∈ P \ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), (p + 1) = ∏ p ∈ P \ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ), p := by
    rw [heq] at EQ
    norm_num at EQ
    nlinarith only [EQ]
  have hempty : P \ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) = ∅ := by
    by_contra hne
    have hlt := Finset.prod_lt_prod_of_nonempty (s := P \ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ))
      (f := fun p => p) (g := fun p => p + 1)
      (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).1.pos)
      (fun p _ => Nat.lt_succ_self p) (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  refine ⟨heq, Finset.Subset.antisymm ?_ hW⟩
  intro p hp
  by_contra hnot
  have hm : p ∈ P \ ({3, 7, 11, 13, 19, 37, 79, 109, 157, 313} : Finset ℕ) := Finset.mem_sdiff.mpr ⟨hp, hnot⟩
  rw [hempty] at hm
  exact Finset.notMem_empty p hm

end Erdos1052Wall18Cancellation

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3

/-- Uniform bound after removing every multiple of 3 from the exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

/-- Uniform bound when 3 divides the exponent exactly once. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 15 ∣ padicValNat 2 n → ¬ 25 ∣ padicValNat 2 n → ¬ 27 ∣ padicValNat 2 n →
    3 ∣ padicValNat 2 n → ¬ 9 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

/-- The apparent Wall progression contains only exponent 18. -/
theorem nine_not_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : padicValNat 2 n % 4 = 2)
    (hlarge : 128 ≤ padicValNat 2 n) : ¬ 9 ∣ padicValNat 2 n := by
  intro hd
  have hmod : padicValNat 2 n % 36 = 18 := by
    simpa using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_two_mod_four hd
      (by norm_num : (9 : ℕ) % 2 = 1) ha
  obtain ⟨hP, _, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hS
  rw [he] at E
  norm_num only [show (5 : ℕ) ^ 4 = 625 by norm_num,
    show (1 : ℕ) + 625 = 626 by norm_num] at E
  have heq := Erdos1052Wall18Cancellation.wall_exponent hmod hP E
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hS he ha hlarge hsieve h15 h25 h27
  by_cases h3 : 3 ∣ padicValNat 2 n
  · exact (hB n h hS he ha hlarge hsieve h15 h25 h27 h3
      (nine_not_dvd h hS he ha hlarge)).trans (le_max_right A B)
  · exact (hA n h hS he ha hlarge hsieve h15 h25 h27 h3).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3
