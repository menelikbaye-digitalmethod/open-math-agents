import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2

/-!
A squarefree completion of an integer seed uses a finite set S of primes above
three. Each q in S contributes q+1 on the left and a single q on the right.
Thus a repeated prime above three or a 765th factor of three in the forced
successors obstructs such a completion. The power of two is unrestricted.

An obstruction for d propagates to every odd multiple of d. Factoring the
odd multiplier reduces uniform boundedness to three families: binary levels,
large odd primes at each level, and one obstructed power per fixed odd prime.
The subproblems involve only explicit seeds and divisibility of integers.
The product formula for unitary divisors is due to Subbarao and Warren and
was formalized in the root reduction by @adammcarter.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1

open Erdos1052
open OMA.R_Erdos1052_erdos_1052_R1

private lemma squarefree_completion {n a d : ℕ} (hn : IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (hthree : n.factorization 3 = 764) (htwo : n.factorization 2 = a)
    (ha : 0 < a) (hda : ∃ u : ℕ, Odd u ∧ a = d * u) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
      ∃ k : ℕ, ((2 ^ d + 1) * (3 ^ 764 + 1) * ∏ q ∈ S, (q + 1)) ∣
        2 ^ k * 3 ^ 764 * ∏ q ∈ S, q := by
  classical
  have h0 := hn.2.ne'
  have m2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), h0⟩
  have m3 : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr
      ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), h0⟩⟩
  let S := (n.primeFactors.erase 2).erase 3
  have hS {q : ℕ} (hq : q ∈ S) : q.Prime ∧ 3 < q ∧ n.factorization q = 1 := by
    obtain ⟨h3, hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨h2, hq⟩ := Finset.mem_erase.mp hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have hge := hp.two_le
    have hpos := hp.factorization_pos_of_dvd h0 hd
    have hn2 : ¬ 2 ≤ n.factorization q := fun h =>
      h3 ((hs q).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization h0).mpr h⟩)
    exact ⟨hp, by omega, by omega⟩
  have split (f : ℕ → ℕ) :
      (∏ p ∈ n.primeFactors, f p) = f 2 * f 3 * ∏ p ∈ S, f p := by
    rw [← Finset.mul_prod_erase _ _ m2, ← Finset.mul_prod_erase _ _ m3, ← mul_assoc]
  have hprod := (split (fun p => p ^ n.factorization p)).symm.trans
    (prod_primeFactors_pow_self h0)
  have hratio := (split (fun p => 1 + p ^ n.factorization p)).symm.trans
    (prod_eq_two_mul hn)
  have prod1 : (∏ p ∈ S, p ^ n.factorization p) = ∏ p ∈ S, p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(hS hp).2.2, pow_one]
  have prod2 : (∏ p ∈ S, (1 + p ^ n.factorization p)) = ∏ p ∈ S, (p + 1) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(hS hp).2.2, pow_one, Nat.add_comm]
  rw [htwo, hthree, prod1] at hprod
  rw [htwo, hthree, prod2, Nat.add_comm 1 (2^a), Nat.add_comm 1 (3^764)] at hratio
  obtain ⟨u, hu, he⟩ := hda
  have hdiv : 2^d + 1 ∣ 2^a + 1 := by
    rw [he, pow_mul]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^d) 1 hu
  refine ⟨S, fun p hp => ⟨(hS hp).1, (hS hp).2.1⟩, a+1, ?_⟩
  have heq : 2^(a+1) * 3^764 * (∏ p ∈ S, p) = 2*n := by
    rw [← hprod, pow_succ]
    ring
  rw [heq, ← hratio]
  exact mul_dvd_mul (mul_dvd_mul hdiv dvd_rfl) dvd_rfl

/-- The finite product permits forward propagation and forbids two ordinary sources
from sending the same prime to the right side. -/
private lemma completion_rules {D k : ℕ} {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ 3 < q)
    (hd : D * (∏ q ∈ S, (q+1)) ∣ 2^k * 3^764 * ∏ q ∈ S, q) :
    (∀ p : ℕ, p.Prime → 3 < p → p ∣ D → p ∈ S) ∧
    (∀ p q : ℕ, p.Prime → 3 < p → q ∈ S → p ∣ q+1 → p ∈ S) ∧
    (∀ p q r : ℕ, r.Prime → 3 < r → p ∈ S → q ∈ S → p ≠ q →
      r ∣ p+1 → r ∣ q+1 → False) := by
  classical
  have cop {r : ℕ} (hr : r.Prime) (h3 : 3 < r) : r.Coprime (2^k * 3^764) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).pow_right k |>.mul_right
      (((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)).pow_right 764)
  have support {r : ℕ} (hr : r.Prime) (h3 : 3 < r)
      (h : r ∣ D * ∏ q ∈ S, (q+1)) : r ∈ S := by
    have hprod := (cop hr h3).dvd_of_dvd_mul_left (h.trans hd)
    obtain ⟨q,hq,hdiv⟩ := (hr.prime.dvd_finsetProd_iff id).mp hprod
    exact ((Nat.prime_dvd_prime_iff_eq hr (hS q hq).1).mp hdiv) ▸ hq
  have sq : Squarefree (∏ q ∈ S, q) :=
    Finset.squarefree_prod_of_pairwise_isCoprime (by
      intro i hi j hj hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS i hi).1 (hS j hj).1).mpr hne))
      (fun i hi => (hS i hi).1.prime.squarefree)
  refine ⟨fun r hr h3 hp => support hr h3 (hp.mul_right _), ?_, ?_⟩
  · intro p q hp h3 hq hdiv
    exact support hp h3 ((hdiv.trans (Finset.dvd_prod_of_mem (fun z => z+1) hq)).mul_left _)
  · intro p q r hr h3 hp hq hne h1 h2
    have htwice : r*r ∣ ∏ z ∈ S, (z+1) := by
      rw [← Finset.mul_prod_erase _ _ hp,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hq⟩), ← mul_assoc]
      exact (mul_dvd_mul h1 h2).mul_right _
    have hpow := ((cop hr h3).pow_left 2).dvd_of_dvd_mul_left
      (show r^2 ∣ 2^k * 3^764 * ∏ z ∈ S, z by
        simpa only [pow_two] using (htwice.mul_left D).trans hd)
    exact Nat.squarefree_iff_prime_squarefree.mp sq r hr (by simpa [pow_two] using hpow)

/-- At binary level eight, multipliers divisible by 25 or 529 are excluded. -/
private lemma concrete_powers (p : ℕ) (hp : p ∈ ({5,23} : Finset ℕ))
    (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime ∧ 3 < q) (k : ℕ) :
    ¬ ((2 ^ (8 * 2 ^ 0 * p ^ 2) + 1) * (3 ^ 764 + 1) * ∏ q ∈ S, (q+1)) ∣
        2 ^ k * 3 ^ 764 * ∏ q ∈ S, q := by
  intro hd
  obtain ⟨seed, next, clash⟩ := completion_rules hS hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · have x := seed 25601 (by norm_num1) (by decide)
        ((show 25601 ∣ 2 ^ (8 * 2 ^ 0 * 5 ^ 2) + 1 by decide).mul_right _)
    have y := next 251 25601 (by norm_num1) (by decide) x (by decide)
    have z := seed 41 (by decide) (by decide)
        ((show 41 ∣ 3^764+1 by decide +kernel).mul_left _)
    exact clash 251 41 7 (by decide) (by decide) y z (by decide) (by decide) (by decide)
  · have x := seed 33857 (by norm_num1) (by decide)
        ((show 33857 ∣ 2 ^ (8 * 2 ^ 0 * 23 ^ 2) + 1 by decide +kernel).mul_right _)
    have y := seed 257 (by norm_num1) (by decide)
        ((show 257 ∣ 2 ^ (8 * 2 ^ 0 * 23 ^ 2) + 1 by decide +kernel).mul_right _)
    have z := next 43 257 (by decide) (by decide) y (by decide)
    exact clash 33857 43 11 (by decide) (by decide) x z (by decide) (by decide) (by decide)

/-- Large Fermat levels have an obstruction from the binary and ternary seeds. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T < t →
    ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k : ℕ,
      ¬ ((2 ^ (8 * 2 ^ t) + 1) * (3 ^ 764 + 1) * ∏ q ∈ S, (q + 1)) ∣
        2 ^ k * 3 ^ 764 * ∏ q ∈ S, q

/-- For a fixed binary level all sufficiently large odd prime multipliers are obstructed. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → P < p →
    ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k : ℕ,
      ¬ ((2 ^ (8 * 2 ^ t * p) + 1) * (3 ^ 764 + 1) * ∏ q ∈ S, (q + 1)) ∣
        2 ^ k * 3 ^ 764 * ∏ q ∈ S, q

/-- Each fixed odd prime has an obstructed power at each fixed binary level. -/
def H3 : Prop :=
  ∀ t p : ℕ, p.Prime → p ≠ 2 → (t ≠ 0 ∨ p ∉ ({5,23} : Finset ℕ)) →
    ∃ j : ℕ, 0 < j ∧
    ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k : ℕ,
      ¬ ((2 ^ (8 * 2 ^ t * p ^ j) + 1) * (3 ^ 764 + 1) * ∏ q ∈ S, (q + 1)) ∣
        2 ^ k * 3 ^ 764 * ∏ q ∈ S, q

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.H3 := by
  classical
  rintro ⟨T, hT⟩ hprime hremaining
  have hpower (t p : ℕ) (hp : p.Prime) (hne : p ≠ 2) : ∃ j : ℕ, 0 < j ∧
      ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ 3 < q) → ∀ k : ℕ,
        ¬ ((2 ^ (8 * 2 ^ t * p ^ j) + 1) * (3 ^ 764 + 1) * ∏ q ∈ S, (q+1)) ∣
          2 ^ k * 3 ^ 764 * ∏ q ∈ S, q := by
    by_cases h : t ≠ 0 ∨ p ∉ ({5,23} : Finset ℕ)
    · exact hremaining t p hp hne h
    · push Not at h
      obtain ⟨rfl, hm⟩ := h
      exact ⟨2, by decide, concrete_powers p hm⟩
  choose P hP using hprime
  let J (t p : ℕ) : ℕ := if h : p.Prime ∧ p ≠ 2 then (hpower t p h.1 h.2).choose else 0
  let bound (t : ℕ) := 8 * 2 ^ t * ∏ p ∈ Finset.range (P t + 1), p ^ J t p
  refine ⟨∑ t ∈ Finset.range (T+1), bound t, ?_⟩
  intro n hn hs hthree _ a ha ha0 h8 _ _
  obtain ⟨b, hb⟩ := h8
  have hb0 : b ≠ 0 := by omega
  obtain ⟨t, m, hm, hbm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb0 2 (by decide)
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have ham : a = 8 * 2 ^ t * m := by rw [hb, hbm, mul_assoc]
  have hm0 : m ≠ 0 := by intro hz; simp [hz] at ham; omega
  have feasible (x : ℕ) (hx : x ∣ m) :
      ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3 < q) ∧
      ∃ k : ℕ, ((2^(8 * 2^t * x) + 1) * (3^764+1) * ∏ q ∈ S, (q+1)) ∣
        2^k * 3^764 * ∏ q ∈ S, q := by
    obtain ⟨u, hu⟩ := hx
    apply squarefree_completion hn hs hthree
      ((Nat.factorization_def n Nat.prime_two).trans ha.symm) ha0
    refine ⟨u, ?_, ?_⟩
    · rw [hu, Nat.odd_mul] at hmOdd
      exact hmOdd.2
    · simp only [ham, hu, Nat.mul_assoc]
  obtain ⟨S, hS, k, hk⟩ := feasible 1 (one_dvd m)
  have ht : t ≤ T := by
    by_contra! hc
    exact hT t hc S hS k (by simpa only [mul_one] using hk)
  have primes {p : ℕ} (hp : p ∈ m.primeFactors) :
      p ≤ P t ∧ m.factorization p ≤ J t p := by
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hne : p ≠ 2 := by rintro rfl; exact hm hd
    have hsmall : p ≤ P t := by
      by_contra! hc
      obtain ⟨U, hU, l, hl⟩ := feasible p hd
      exact hP t p hpr hne hc U hU l hl
    have hj := (hpower t p hpr hne).choose_spec
    have hJ : J t p = (hpower t p hpr hne).choose := by simp [J, hpr, hne]
    refine ⟨hsmall, ?_⟩
    by_contra! hc
    have hdj : p ^ (hpower t p hpr hne).choose ∣ m :=
      (hpr.pow_dvd_iff_le_factorization hm0).mpr (by omega)
    obtain ⟨U, hU, l, hl⟩ := feasible _ hdj
    exact hj.2 U hU l hl
  have hsubset : m.primeFactors ⊆ Finset.range (P t + 1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (primes hp).1)
  have hmdiv : m ∣ ∏ p ∈ Finset.range (P t + 1), p ^ J t p := by
    rw [← prod_primeFactors_pow_self hm0] at ⊢
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp =>
      pow_dvd_pow p (primes hp).2)).trans (Finset.prod_dvd_prod_of_subset _ _ _ hsubset)
  have hpos : 0 < ∏ p ∈ Finset.range (P t + 1), p ^ J t p := by
    apply Finset.prod_pos
    intro p hp
    by_cases hz : p = 0
    · subst p
      simp [J]
    · exact pow_pos (Nat.pos_of_ne_zero hz) _
  rw [← ha, ham]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hmdiv)).trans
    (Finset.single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1
