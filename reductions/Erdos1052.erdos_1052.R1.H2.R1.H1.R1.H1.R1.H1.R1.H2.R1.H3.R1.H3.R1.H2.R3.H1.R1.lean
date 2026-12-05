import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3

/-!
For a divisor d of a possible Fermat level t, the odd integer 2^d-1 divides 2^t-1.
Consequently all large prime divisors of 2^(2^d-1)+1 and their successor chains
must occur in the support at t. Source certificates specify a period dividing
2^d-1, so the double-exponential integer itself need never be evaluated. A forbidden vertex or a repeated incoming prime
eliminates every multiple of d. Separate the resulting sieve into prime divisors
and their exponents. The certificates for indices 8 and 9 discharge the primes
2 and 3 in the exponent sieve. A collision at 7 also rules out every
multiple of 29, and a collision at 5 rules out every multiple of 131.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

/-- All sufficiently large prime indices have a finite obstruction. -/
def H1 : Prop :=
  let obstructed := fun d : ℕ =>
    let source := fun r : ℕ => ∃ m : ℕ, m ∣ 2^d-1 ∧ r ∣ 2^m+1
    let step := fun a b : ℕ => b.Prime ∧ 3 < b ∧ b ∣ a + 1
    let reached := fun x : ℕ => ∃ r : ℕ, r.Prime ∧ 3 < r ∧ source r ∧ Relation.ReflTransGen step r x
    (reached 23 ∨ reached 137 ∨ reached 547) ∨
      ∃ q x : ℕ, q.Prime ∧ 3 < q ∧ reached x ∧ q ∣ x + 1 ∧
        (source q ∨ ∃ y : ℕ, reached y ∧ x ≠ y ∧ q ∣ y + 1)
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → obstructed p

/-- Each prime surviving the prime-index test has an obstruction at a higher power. -/
def H2 : Prop :=
  let obstructed := fun d : ℕ =>
    let source := fun r : ℕ => ∃ m : ℕ, m ∣ 2^d-1 ∧ r ∣ 2^m+1
    let step := fun a b : ℕ => b.Prime ∧ 3 < b ∧ b ∣ a + 1
    let reached := fun x : ℕ => ∃ r : ℕ, r.Prime ∧ 3 < r ∧ source r ∧ Relation.ReflTransGen step r x
    (reached 23 ∨ reached 137 ∨ reached 547) ∨
      ∃ q x : ℕ, q.Prime ∧ 3 < q ∧ reached x ∧ q ∣ x + 1 ∧
        (source q ∨ ∃ y : ℕ, reached y ∧ x ≠ y ∧ q ∣ y + 1)
  ∀ p : ℕ, p.Prime → p ∉ ({2, 3, 29, 131} : Finset ℕ) →
    ¬ obstructed p → ∃ j : ℕ, 1 < j ∧ obstructed (p ^ j)

theorem bounded_sieve (bad : ℕ → Prop)
    (large : ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → bad p)
    (powers : ∀ p : ℕ, p.Prime → ∃ j : ℕ, bad (p ^ j)) :
    ∃ T : ℕ, ∀ t : ℕ, 0 < t → (∀ d : ℕ, d ∣ t → ¬ bad d) → t ≤ T := by
  classical
  obtain ⟨B, hB⟩ := large
  have hchoice (p : ℕ) : ∃ j : ℕ, p.Prime → bad (p^j) := by
    by_cases hp : p.Prime
    · obtain ⟨j, hj⟩ := powers p hp
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose exponent he using hchoice
  refine ⟨∏ p ∈ Icc 2 B, p ^ exponent p, ?_⟩
  intro t ht feasible
  have hsub : t.primeFactors ⊆ Icc 2 B := by
    intro p hp
    obtain ⟨pr, div, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_Icc.mpr ⟨pr.two_le, le_of_not_gt fun hl => feasible p div (hB p pr hl)⟩
  calc
    t = ∏ p ∈ t.primeFactors, p ^ t.factorization p := Nat.prod_primeFactors_pow_factorization ht.ne'
    _ ≤ ∏ p ∈ t.primeFactors, p ^ exponent p := by
      apply Finset.prod_le_prod' (fun p hp => ?_)
      have pr := Nat.prime_of_mem_primeFactors hp
      have h := (pr.pow_dvd_iff_le_factorization ht.ne').not.mp
        (fun hd => feasible (p^exponent p) hd (he p pr))
      exact Nat.pow_le_pow_right pr.pos (by omega)
    _ ≤ ∏ p ∈ Icc 2 B, p ^ exponent p := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro p hp _
      exact Nat.one_le_pow _ _ (by have := (mem_Icc.mp hp).1; omega)

theorem odd_exponent_dvd {m t : ℕ} (ht : 0 < t) (hd : m ∣ 2 ^ t - 1) :
    2 ^ m + 1 ∣ 2 ^ (2 ^ t - 1 : ℕ) + 1 := by
  obtain ⟨j,hj⟩ := hd
  have hpar : Odd j := by
    by_contra h
    obtain ⟨v,hv⟩ := (Nat.not_odd_iff_even.mp h).two_dvd
    have : 2 ∣ 2^t-1 := by rw [hj,hv]; exact ⟨m*v, by ring⟩
    have hd2 : 2 ∣ 2^t := dvd_pow_self 2 ht.ne'
    have pos : 0 < 2^t := by positivity
    omega
  simpa only [one_pow, ← pow_mul, ← hj] using hpar.nat_add_dvd_pow_add_pow (2 ^ m) 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3.H1 := by
  intro large powers
  let obstructed := fun d : ℕ =>
    let source := fun r : ℕ => ∃ m : ℕ, m ∣ 2^d-1 ∧ r ∣ 2^m+1
    let step := fun a b : ℕ => b.Prime ∧ 3 < b ∧ b ∣ a + 1
    let reached := fun x : ℕ => ∃ r : ℕ, r.Prime ∧ 3 < r ∧ source r ∧ Relation.ReflTransGen step r x
    (reached 23 ∨ reached 137 ∨ reached 547) ∨
      ∃ q x : ℕ, q.Prime ∧ 3 < q ∧ reached x ∧ q ∣ x + 1 ∧
        (source q ∨ ∃ y : ℕ, reached y ∧ x ≠ y ∧ q ∣ y + 1)
  have hpowers (p : ℕ) (pr : p.Prime) : ∃ j : ℕ, obstructed (p ^ j) := by
    by_cases hp : p ∈ ({2, 3, 29, 131} : Finset ℕ)
    · simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · refine ⟨3, Or.inr ⟨11, 307, by norm_num, by decide, ?_, by decide,
          Or.inl ⟨5, by decide, by decide⟩⟩⟩
        exact ⟨307, by norm_num, by decide, ⟨51, by decide, by decide⟩, .refl⟩
      · refine ⟨2, Or.inr ⟨11, 43, by norm_num, by decide, ?_, by decide,
          Or.inr ⟨439, ?_, by decide, by decide⟩⟩⟩
        · exact ⟨43, by norm_num, by decide, ⟨7, by decide, by decide⟩, .refl⟩
        · exact ⟨1753, by norm_num, by decide, ⟨73, by decide, by decide⟩,
            (.single ⟨by norm_num, by decide, by decide⟩ : Relation.ReflTransGen _ 1753 877).tail
              ⟨by norm_num, by decide, by decide⟩⟩
      · refine ⟨1, Or.inr ⟨7, 41, by decide, by decide, ?_, by decide,
            Or.inr ⟨13, ?_, by decide, by decide⟩⟩⟩
        · exact ⟨27961, by norm_num, by decide, ⟨233, by decide, by decide⟩,
            .single ⟨by decide, by decide, by decide⟩⟩
        · exact ⟨467, by norm_num, by decide, ⟨233, by decide, by decide⟩,
            .single ⟨by decide, by decide, by decide⟩⟩
      · refine ⟨1, Or.inr ⟨5, 79, by decide, by decide, ?_, by decide,
            Or.inr ⟨1579, ?_, by decide, by decide⟩⟩⟩
        · exact ⟨1579, by norm_num, by decide, ⟨263, by decide, by decide +kernel⟩,
            .single ⟨by decide, by decide, by decide⟩⟩
        · exact ⟨1579, by norm_num, by decide, ⟨263, by decide, by decide +kernel⟩, .refl⟩
    · by_cases initial : obstructed p
      · exact ⟨1, by simpa using initial⟩
      · obtain ⟨j, _, hj⟩ := powers p pr hp initial
        exact ⟨j, hj⟩
  obtain ⟨T, hT⟩ := bounded_sieve obstructed large hpowers
  refine ⟨T, ?_⟩
  intro t ht _ _
  dsimp only
  let e := 2^t-1
  let seed := 2^e+1
  let step := fun S : Finset ℕ => S ∪ S.biUnion (fun a =>
    (a+1).primeFactors.filter (fun b => 3 < b ∧ b < a))
  let roots := seed.primeFactors.filter (fun p => 3 < p)
  let C := step^[e] roots
  change 23 ∉ C → 137 ∉ C → 547 ∉ C →
    seed*256*(∏ q ∈ C, (q+1)) = 2^(e+1)*243*(∏ q ∈ C, q) → t ≤ T
  intro no23 no137 no547 bal
  have good (k : ℕ) : ∀ q ∈ step^[k] roots, q.Prime ∧ 3 < q := by
    induction k with
    | zero => exact fun q h => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro q h
      rcases mem_union.mp h with h | h
      · exact ih q h
      · obtain ⟨a, _, hq⟩ := mem_biUnion.mp h
        exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1, (mem_filter.mp hq).2.1⟩
  obtain ⟨closed, seeded, unique, seed_unique, _⟩ := facts
    (fun q (hq : q ∈ C) => ⟨(good e q hq).1, by have := (good e q hq).2; omega⟩)
    (prime_dvd_prime_pow (e := 5) Nat.prime_three) bal
  have off {q : ℕ} (h : 3 < q) : q ∉ ({3} : Finset ℕ) := by simp; omega
  apply hT t (by omega)
  intro d hd obstruction
  have seedDiv {q : ℕ} (h : ∃ m : ℕ, m ∣ 2^d-1 ∧ q ∣ 2^m+1) : q ∣ seed := by
    obtain ⟨m, hm, hq⟩ := h
    exact hq.trans (odd_exponent_dvd (by omega) (hm.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)))
  have enters {x : ℕ}
      (reach : ∃ r : ℕ, r.Prime ∧ 3 < r ∧ (∃ m : ℕ, m ∣ 2^d-1 ∧ r ∣ 2^m+1) ∧
        Relation.ReflTransGen (fun a b : ℕ => b.Prime ∧ 3 < b ∧ b ∣ a+1) r x) : x ∈ C := by
    obtain ⟨r, hr, h3, hdiv, path⟩ := reach
    induction path with
    | refl => exact seeded r hr (by omega) (off h3) (seedDiv hdiv)
    | tail _ edge ih => exact closed _ edge.1 (by have := edge.2.1; omega) (off edge.2.1) _ ih edge.2.2
  rcases obstruction with (h | h | h) | ⟨q, x, pr, h3, hx, hqx, h | ⟨y, hy, hne, hqy⟩⟩
  · exact no23 (enters h)
  · exact no137 (enters h)
  · exact no547 (enters h)
  · exact seed_unique q pr (by omega) (off h3) (seedDiv h) x (enters hx) hqx
  · exact hne (unique q pr (by omega) (off h3) x (enters hx) y (enters hy) hqx hqy)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H1_R1
