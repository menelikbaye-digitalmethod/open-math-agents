import FormalConjectures.ErdosProblems.«287»
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
A fifth-root sieve reduction of the prime conjecture for Erdős 287.
Credit: @0thomas

For m=(p+1)/2 the cutoff ensures that at most four prime factors remain,
with multiplicity. The exact identity removes the three-factor companions
from the odd part of the count. The first hypothesis is a dimension-one
linear-sieve lower bound. The other two require control over triples and a
one-sided signed sum on the same sifted set.
-/

open ArithmeticFunction
open scoped BigOperators

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3

private lemma pow_length_le_prod {d : ℕ} (l : List ℕ) (h : ∀ x ∈ l, d ≤ x) :
    d ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- The fifth-root cutoff excludes every positive integer with five or more prime factors. -/
lemma cardFactors_le_four {m N : ℕ} (hm : 1 < m) (hmN : m ≤ N)
    (hrough : N < m.minFac ^ 5) : cardFactors m ≤ 4 := by
  have hmin := (Nat.minFac_prime (show m ≠ 1 by omega)).pos
  have hprod := pow_length_le_prod (d := m.minFac) m.primeFactorsList
    (fun _ hr => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hr).two_le
      (Nat.dvd_of_mem_primeFactorsList hr))
  rw [Nat.prod_primeFactorsList (show m ≠ 0 by omega)] at hprod
  by_contra! hf
  have h := Nat.pow_le_pow_right hmin (show 5 ≤ m.primeFactorsList.length from hf)
  omega

private lemma sum_indicator {s : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (∑ p ∈ s, if P p then (1 : ℤ) else 0) = ((s.filter P).card : ℤ) := by
  rw [← Finset.sum_filter]
  simp

/-- The exact signed identity, including the possible prime powers. -/
lemma rough_parity_identity (N : ℕ) (hN : 4 ≤ N) :
    let P := (Finset.Icc N (2 * N)).filter Nat.Prime
    let m := fun p : ℕ => (p + 1) / 2
    let S := P.filter fun p => N < (m p).minFac ^ 5
    (2 : ℤ) * ((P.filter fun p => (m p).Prime).card : ℤ) =
      (S.card : ℤ) - (∑ p ∈ S, liouville (m p)) -
        2 * ((S.filter fun p => cardFactors (m p) = 3).card : ℤ) := by
  intro P m S
  have hm_bounds (p : ℕ) (hp : p ∈ P) : 1 < m p ∧ m p ≤ N ∧ p ≤ 2 * m p := by
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    dsimp [m]
    omega
  have hfilters : P.filter (fun p => (m p).Prime) = S.filter (fun p => (m p).Prime) := by
    ext p
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hprime⟩
      refine ⟨⟨hp, ?_⟩, hprime⟩
      have hpN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hm := (hm_bounds p hp).2.2
      rw [hprime.minFac_eq]
      have htwo := hprime.two_le
      have hcube : 2 * m p < (m p) ^ 3 := calc
        2 * m p < 4 * m p := Nat.mul_lt_mul_of_pos_right (by decide) hprime.pos
        _ ≤ (m p) ^ 3 := by
          simpa [pow_succ] using Nat.mul_le_mul_right (m p) (Nat.mul_le_mul htwo htwo)
      exact (hpN.trans hm).trans_lt (hcube.trans_le (Nat.pow_le_pow_right hprime.pos (by decide : 3 ≤ 5)))
    · exact fun h => ⟨h.1.1, h.2⟩
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (2 : ℤ) * (if (m p).Prime then 1 else 0) =
        1 - liouville (m p) - 2 * (if cardFactors (m p) = 3 then 1 else 0) := by
    obtain ⟨hpP, hr⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpos, hle, _⟩ := hm_bounds p hpP
    have hlo := cardFactors_pos_iff_one_lt.mpr hpos
    have hhi := cardFactors_le_four hpos hle hr
    simp only [liouville_apply (show m p ≠ 0 by omega), ← cardFactors_eq_one_iff_prime]
    have hcases : cardFactors (m p) = 1 ∨ cardFactors (m p) = 2 ∨
        cardFactors (m p) = 3 ∨ cardFactors (m p) = 4 := by omega
    rcases hcases with h | h | h | h <;> norm_num [h]
  rw [hfilters, ← sum_indicator (s := S) (fun p => (m p).Prime),
    ← sum_indicator (s := S) (fun p => cardFactors (m p) = 3), Finset.mul_sum]
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  simp

/-- The lower-bound linear sieve at the fifth root, in the orientation of the target. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    let P := (Finset.Icc N (2 * N)).filter Nat.Prime
    let S := P.filter fun p => N < ((p + 1) / 2).minFac ^ 5
    (N : ℝ) / (Real.log N) ^ 2 ≤ S.card

/-- Upper bound for the sifted companions having exactly three prime factors. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    let P := (Finset.Icc N (2 * N)).filter Nat.Prime
    let S := P.filter fun p => N < ((p + 1) / 2).minFac ^ 5
    (((S.filter fun p => cardFactors ((p + 1) / 2) = 3).card : ℕ) : ℝ) ≤
      (2 / 5 : ℝ) * ((N : ℝ) / (Real.log N) ^ 2)

/-- A one-sided Liouville correlation over the same sifted companions. -/
def H3 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    let P := (Finset.Icc N (2 * N)).filter Nat.Prime
    let S := P.filter fun p => N < ((p + 1) / 2).minFac ^ 5
    ((∑ p ∈ S, liouville ((p + 1) / 2) : ℤ) : ℝ) <
      (1 / 5 : ℝ) * ((N : ℝ) / (Real.log N) ^ 2)

theorem main : H1 → H2 → H3 → type_of% @Erdos287.erdos_287.variants.prime_conjecture := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  apply Filter.eventually_atTop.1
  filter_upwards [h1, h2, h3, Filter.eventually_ge_atTop (4 : ℕ)] with N hS hT hL hN
  let P := (Finset.Icc N (2 * N)).filter Nat.Prime
  let m := fun p : ℕ => (p + 1) / 2
  let S := P.filter fun p => N < (m p).minFac ^ 5
  let T := S.filter fun p => cardFactors (m p) = 3
  let G := P.filter fun p => (m p).Prime
  let Y := (N : ℝ) / (Real.log N) ^ 2
  change Y ≤ (S.card : ℝ) at hS
  change (T.card : ℝ) ≤ (2 / 5 : ℝ) * Y at hT
  change ((∑ p ∈ S, liouville (m p) : ℤ) : ℝ) < (1 / 5 : ℝ) * Y at hL
  have hi := rough_parity_identity N hN
  change (2 : ℤ) * G.card = S.card - (∑ p ∈ S, liouville (m p)) - 2 * T.card at hi
  have hr : (2 : ℝ) * G.card = S.card - ((∑ p ∈ S, liouville (m p) : ℤ) : ℝ) -
      2 * T.card := by exact_mod_cast hi
  have hG : 0 < (G.card : ℝ) := by linarith only [hS, hT, hL, hr]
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < G.card by exact_mod_cast hG)
  obtain ⟨hpP, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hpP
  exact ⟨p, hpprime, (Finset.mem_Icc.mp hpI).1, (Finset.mem_Icc.mp hpI).2, hprime⟩

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3
